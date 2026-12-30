import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
import measure
import workloads


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def machine(cpu):
    info = dict(os=platform.system(), kernel=platform.release(), machine=platform.machine(),
                python=sys.version, affinity=sorted(cpu), load=os.getloadavg())
    if build.LINUX and len(cpu) == 1:
        number = next(iter(cpu))
        for entry in Path("/proc/cpuinfo").read_text().split("\n\n"):
            fields = dict(line.split(":", 1) for line in entry.splitlines() if ":" in line)
            fields = {k.strip(): v.strip() for k, v in fields.items()}
            if fields.get("processor") == str(number):
                info["processor"] = fields
        info["cpu_stat"] = next(line for line in Path("/proc/stat").read_text().splitlines()
                                if line.startswith(f"cpu{number} "))
    return info


def inventory(data):
    return {str(path.relative_to(data)): build.digest(path) for path in data.rglob("*") if path.is_file()}


def describe(case, data):
    args = [str(arg.relative_to(data)) if isinstance(arg, Path) else arg for arg in case.args]
    return dict(program=case.program, name=case.name, args=args, count=case.count, unit=case.unit,
                status=case.status, stderr=case.stderr.decode(), stdout_sha256=sha256(case.expected).hexdigest())


def runner(out, mode="default"):
    stdout, stderr = out / "stdout", out / "stderr"
    env = dict(LC_ALL="C", PATH=os.environ["PATH"])

    def run(case, variant, timed=False, memory=False):
        exe = out / "build" / case.program / variant / "run"
        args = [exe, *case.args]
        if memory:
            args = ["/usr/bin/time", "-f", "%M", "-o", out / "rss", *args]
        result = measure.invoke(args, stdout, stderr, env, timed)
        actual = stdout.read_bytes()
        error = stderr.read_bytes()
        result.update(case=case.name, program=case.program, variant=variant, pel_mode=mode,
                      stdout_sha256=sha256(actual).hexdigest(), stderr=error.decode(errors="replace"))
        if (result["status"], error, actual) != (case.status, case.stderr, case.expected):
            raise ValueError(f"{case.program} {case.name} {variant} returned {result['status']} "
                             f"with stderr {error[:160]!r} and {len(actual)} output bytes\n"
                             f"expected status {case.status}, stderr {case.stderr!r} and "
                             f"{len(case.expected)} output bytes, see {stdout}")
        return result

    return run


def compare(args):
    if sys.byteorder != "little" or platform.machine() not in ("aarch64", "arm64"):
        raise ValueError("use a little-endian AArch64 host")
    cpu = os.sched_getaffinity(0) if build.LINUX else set()
    if not args.quick:
        if len(cpu) != 1:
            raise ValueError("pin to one Linux CPU with taskset or use --quick for a correctness check")
        if not Path("/usr/bin/time").is_file():
            raise ValueError("install GNU time for the peak RSS checks")
    elif sys.platform not in ("darwin", "linux"):
        raise ValueError("use Linux or macOS")

    frozen = json.loads(args.expect.read_bytes()) if args.expect else None
    for directory in args.inputs:
        if not directory.is_dir():
            raise ValueError(f"input directory missing at {directory}")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("use a new or empty output directory")
    data = out / "data"
    controls = data / "controls"
    controls.mkdir(parents=True)
    os.environ.update(LC_ALL="C", PEL_CACHE="0", PEL_WORKERS="1", CCACHE_DISABLE="1")
    mode = "keep-calls" if args.keep_calls else "default"
    print(f"Pel mode = {mode}", flush=True)
    paths = build.tools()
    source = build.snapshot()
    save(out / "host.json", dict(host=machine(cpu), tools=paths, sources=source, quick=args.quick, pel_mode=mode))
    builds = build.compile_all(out, paths, not args.quick, args.keep_calls)
    save(out / "builds.json", builds)
    calls = build.inspect_calls(out, builds) if args.keep_calls else None
    objects = build.program_objects(out, args.keep_calls)

    print("Preparing inputs and independent answers", flush=True)
    files, cases = workloads.prepare(build.ROOT, data, objects, args.inputs)
    checks = list(workloads.controls(controls))
    groups = {c.name: list(build.variants(c.program, c.args[0] == "--index")) for c in cases}
    for case in cases:
        (data / (case.name + ".expected")).write_bytes(case.expected)
    programs = {path: value for path, value in source.items()
                if path.startswith(("examples/", "lib/", "core/benchmarks/programs/"))}
    inputs = dict(files=inventory(data), corpus=files, cases=[describe(c, data) for c in cases + checks],
                  variants=groups, sources=programs)
    save(out / "inputs.json", inputs)
    if args.expect and frozen != inputs:
        raise ValueError(f"inputs, answers or variants changed, compare {args.expect} with {out / 'inputs.json'}")

    def validate():
        if (inventory(data) != inputs["files"] or build.snapshot() != source or build.tools() != paths or
                json.loads((out / "inputs.json").read_bytes()) != inputs or workloads.corpus(build.ROOT)[0] != files):
            raise ValueError("a tool, source, input or expected result changed during the run")
        for program, variants in builds.items():
            for variant, row in variants.items():
                folder = out / "build" / program / variant
                if build.digest(folder / "run") != row["sha256"]:
                    raise ValueError(f"{program} {variant} executable changed")
                if variant == "pel" and build.digest(folder / "objects/pel.program.o") != row["object"]:
                    raise ValueError(f"{program} object changed")
        if build.LINUX and os.sched_getaffinity(0) != cpu:
            raise ValueError("CPU affinity changed")

    run = runner(out, mode)
    validation = [run(c, variant) for c in checks + cases for variant in build.variants(c.program)]
    save(out / "validation.json", validation)
    print(f"Passed {len(validation)} checks of exit status, stderr and stdout", flush=True)
    validate()
    summary = dict(pel_mode=mode, quick=args.quick, checks=len(validation), inputs_sha256=build.digest(out / "inputs.json"))
    if calls is not None:
        summary["calls"] = calls
    if not args.quick:
        print("Measuring complete commands on CPU", next(iter(cpu)), flush=True)
        summary["before"] = machine(cpu)
        summary["runtime"] = measure.measure(out, cases, groups, cpu, run)
        summary["runtime"]["pel_mode"] = mode
        summary["after"] = machine(cpu)
        validate()
        save(out / "runtime.json", summary["runtime"])
        summary["proofs"] = build.check_functions(out, builds, True, calls)
        validate()
    save(out / "summary.json", summary)
    print(f"Results in {out}")


def main():
    parser = argparse.ArgumentParser(description="Compare the Pel examples with optimized C and Rust commands.",
                                     allow_abbrev=False)
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--quick", action="store_true", help="check all commands without timing or proofs")
    parser.add_argument("--keep-calls", action="store_true",
                        help="run a separate comparison keeping calls to after, delimiter and difference")
    parser.add_argument("--inputs", type=Path, action="append", default=[], metavar="DIR",
                        help="append input pairs from DIR, repeat for multiple sets")
    parser.add_argument("--expect", type=Path, metavar="FILE", help="require a previous inputs.json before running")
    try:
        compare(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from None


if __name__ == "__main__":
    main()
