import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
NATIVE = ROOT / "benchmarks/native"
suite = runpy.run_path(str(NATIVE / "suite.py"))
machine = runpy.run_path(str(NATIVE / "machine.py"))
measure = runpy.run_path(str(HERE / "measure.py"))["measure"]
check_replay = runpy.run_path(str(HERE / "loopbudget.py"))["check_replay"]
STAGED_APPROVALS = runpy.run_path(str(HERE / "library.py"))["STAGED_APPROVALS"]
LANES = suite["LANES"]
CFLAGS, RFLAGS = suite["CFLAGS"], suite["RFLAGS"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, allow_nan=False, indent=2) + "\n")


def command(*args, cwd=None):
    result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=180)
    require(result.returncode == 0, f"{args[0]} failed with status {result.returncode}\n" + result.stderr[-2400:])
    return result.stdout.strip()


def idle_arg(cli):
    cli.add_argument("--wait-idle", type=int, default=0, metavar="SECONDS",
                     help="pause before groups while the process CPU estimate exceeds 25%% of capacity")


@contextmanager
def partial_result(path, data, idle):
    try:
        yield
    except BaseException as error:
        data.update(passed=False, error=str(error))
        idle.record(data)
        try:
            with path.open("x") as output:
                json.dump(data, output, indent=2, allow_nan=False)
                output.write("\n")
        except FileExistsError:
            pass
        raise


def cpu_share():
    raw = subprocess.check_output(["ps", "-A", "-o", "%cpu="], text=True, env=dict(os.environ, LC_ALL="C"))
    values = [float(line) for line in raw.split()]
    require(values and all(0 <= v < float("inf") for v in values), "missing CPU samples")
    return sum(values) / (100 * os.cpu_count())


class Idle:
    def __init__(self, seconds, probe=cpu_share, pause=time.sleep):
        require(type(seconds) is int and seconds >= 0, "invalid idle wait")
        self.seconds = seconds
        self.probe = probe
        self.pause = pause
        self.waited = 0
        self.groups = {}

    def before(self, name):
        if not self.seconds:
            return
        require(name not in self.groups, "duplicate load check")
        readings = self.groups[name] = []
        while True:
            readings.append(self.probe())
            if readings[-1] <= 0.25:
                return
            require(self.waited < self.seconds, f"CPU still busy before {name}, idle wait exhausted")
            if len(readings) == 1:
                print(f"Waiting for lower CPU activity before {name}", flush=True)
            self.pause(1)
            self.waited += 1

    def record(self, result):
        if self.seconds:
            result["idle"] = dict(limit=self.seconds, paused=self.waited, groups=self.groups)
        return result


def identity(tools, cc, rustc, objdump):
    return dict(system=platform.system(), release=platform.mac_ver()[0], machine=platform.machine(),
                cpu=command("sysctl", "-n", "machdep.cpu.brand_string"),
                ram_bytes=int(command("sysctl", "-n", "hw.memsize")), cpus=os.cpu_count(),
                cc=command(cc, "--version").splitlines()[0], rustc=command(rustc, "-vV").splitlines(),
                objdump=command(objdump, "--version").splitlines()[0], sdk=command("xcrun", "--show-sdk-version"),
                python=platform.python_version(), cflags=CFLAGS, rustflags=RFLAGS,
                checkers={key: sha(HERE / key) for key in ("check.py", "checkall.py", "guard.py")},
                tools={path.name: sha(path) for path in [cc, rustc, objdump,
                       *(tools / t for t in ("pel", "pel-prover", "pel-check", "pel-verify"))]})


def inputs():
    files = [NATIVE / name for name in ("driver.c", "floor.c", "kernels.c", "kernels.rs", "bench.h", "suite.py",
                                        "machine.py", "hand.policy", "pel.policy")]
    sources = {lane: {name: hashlib.sha256(raw).hexdigest() for name, raw in suite["sources"](lane).items()}
               for lane in ("pel", "hand")}
    return dict(files={p.name: sha(p) for p in files}, sources=sources)


def contracts():
    policies = {lane: json.loads((NATIVE / f"{lane}.policy").read_bytes()) for lane in ("pel", "hand")}
    for lane, policy in policies.items():
        expected = {"bench_" + name for name in suite["names"](lane)}
        require(policy["name"] == "bench" and policy["abi"] == "arm64-registers-1"
                and policy["exports"].keys() == expected, "unexpected retained benchmark policy " + lane)
    require(all(policies["pel"]["exports"][sym] == spec for sym, spec in policies["hand"]["exports"].items()),
            "hand-written and compiled functions have different policies")
    return {sym: spec["contract_sha256"] for sym, spec in policies["pel"]["exports"].items()}


def project_reports(stage, lane, receipt, *, library="bench", names=None):
    results, roots = {}, []
    for name in (suite["names"](lane) if names is None else names):
        export = library + "_" + name
        policy = receipt["exports"][export]
        build, = stage.glob(f"build/library-1/*/{name}/build")
        roots.append(build)
        report = json.loads((build / "report.json").read_bytes())
        code = build / name
        require(report["shape"] == "function" and report["exact"] and report["main_fixed"]
                and not report["assumptions"] and not report["open"] and not report["free"]
                and report["given"] == (["main"] if lane == "hand" else [])
                and policy["verified"] and report["contract_theorem"] == "program_machine_code"
                and {"program_sized", "program_machine_code", "pel_main_unique"} <= set(policy["checked_theorems"])
                and report["stack_bytes"] == policy["stack_bytes"] and report["linked_bytes"] == code.stat().st_size
                and receipt["body_sha256"][export] == sha(code) == policy["function_sha256"]
                and report["targets"] == [dict(target="arm64-function", file=name, sha256=sha(code),
                                              entry_theorem="program_machine_code")], "wrong benchmark origin " + export)
        results[name] = dict(given=report["given"], bytes=report["linked_bytes"], stack=report["stack_bytes"],
                             proof_bytes=receipt["proof_work"][export]["bytes"], code=sha(code))
    return results, roots


class Build:
    lanes = LANES
    proved_lanes = ("pel", "hand")
    library = "bench"
    kernels = NATIVE / "kernels"
    drivers = ("driver", "floor")

    def policy(self, lane):
        return NATIVE / (lane + ".policy")

    def sources(self, lane, app):
        return suite["prepare"](app, lane)

    def options(self, lane):
        return {}

    def reports(self, lane, app, kit, receipt):
        if lane == "pel":
            require(sha(kit / "bench.h") == sha(NATIVE / "bench.h"), "ABI drift")
        return project_reports(app, lane, receipt)

    def __init__(self, args, result, scratch=None):
        self.out = args.output
        self.work = self.out if scratch is None else scratch
        self.tools = args.bin
        self.logs = self.out / "logs"
        self.logs.mkdir()
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("PEL_", "RUSTFLAGS", "CFLAGS"))}
        self.env.update(LC_ALL="C", PEL_JOBS="2")
        self.cc = Path(command("xcrun", "--find", "clang"))
        self.sdk = ("-isysroot", command("xcrun", "--show-sdk-path"))
        self.rustc = Path(command("rustc", "--print", "sysroot")) / "bin/rustc"
        self.objdump = Path(command("xcrun", "--find", "llvm-objdump"))
        result["host"] = identity(self.tools, self.cc, self.rustc, self.objdump)
        self.records = result["builds"] = {k: {} for k in self.lanes}
        self.images = result["images"] = {}
        self.origins = result["origins"] = {}
        self.receipts = result["receipts"] = {}
        self.root_proofs = []
        self.result = result

    def cost(self, key, *cmd, env=None):
        log = self.logs / (key + ".log")
        require(not log.exists(), "duplicate build " + key)
        row = measure(cmd, log=log, cwd=self.out, env=self.env | (env or {}), interval=0.02)
        require(row["status"] == 0, f"{key} failed, see {log}\n" + log.read_text()[-2100:])
        return row

    def prepare(self):
        missing = self.out / "missing.c"
        missing.write_text(suite["missing_sources"]())
        for name in ("driver", "floor", "missing"):
            src = NATIVE / (name + ".c") if name != "missing" else missing
            command(self.cc, *self.sdk, *CFLAGS, "-I", NATIVE, *(("-Wno-unused-parameter",) if name == "missing" else ()),
                    "-c", src, "-o", self.out / (name + ".o"))
        self.result["harness"] = {n: sha(self.out / (n + ".o")) for n in ("driver", "floor", "missing")}

    def native(self, lane, dest, label):
        obj = dest / (lane + ".o")
        if lane == "c":
            row = self.cost(label, self.cc, *self.sdk, *CFLAGS, "-c", self.kernels.with_suffix(".c"), "-o", obj)
        else:
            row = self.cost(label, self.rustc, *RFLAGS, self.kernels.with_suffix(".rs"), "-o", obj)
        row["object_sha256"] = sha(obj)
        row["object_bytes"] = obj.stat().st_size
        return row

    def proved(self, lane, dest, label, warm):
        cache = self.work / (lane + "-cache")
        app = (self.work if dest == self.out else dest) / lane
        if not warm:
            require(self.sources(lane, app) == self.result["inputs"]["sources"][lane], "Pel inputs changed")
        kit = dest / (lane + (".warm" if warm else ".kit"))
        policy = self.policy(lane)
        row = self.cost(label, self.tools / "pel", "build", "--lib", app, "--policy", policy, "-o", kit,
                        "--jobs", "2", "--json", env={"PEL_CACHE": str(cache), **self.options(lane)})
        receipt = json.loads((self.logs / (label + ".log")).read_bytes())
        require(receipt["verified"] and receipt["policy_sha256"] == sha(policy), "library not verified")
        reports, roots = self.reports(lane, app, kit, receipt)
        if lane not in self.origins:
            self.origins[lane] = reports
            self.root_proofs.extend(roots)
        require(self.origins[lane] == reports, "different proofs or code in " + label)
        if STAGED_APPROVALS:
            required = dict.fromkeys(receipt["proof_work"], "retained" if warm else "new")
            require(receipt["staged_approvals"] == required, "unexpected approval reuse in " + label)
            row["staged_approvals"] = receipt["staged_approvals"]
        work = receipt["proof_work"].values()
        row["project_proofs"] = {k: sum(len(w[k]) for w in work) for k in ("regenerated", "reused")}
        require((row["project_proofs"]["regenerated"] == 0) == warm, "unexpected proof reuse in " + label)
        archive = kit / "macos-arm64" / ("lib" + self.library + ".a")
        row["object_sha256"] = sha(archive)
        row["object_bytes"] = archive.stat().st_size
        row["exports_s"] = receipt["build_seconds"]
        return row

    def link(self, lane, destination, label, cold):
        obj = destination / (lane + ".o")
        if lane in self.proved_lanes:
            obj = destination / (lane + ".kit") / "macos-arm64" / ("lib" + self.library + ".a")
        extra = [self.out / "missing.o"] if lane == "hand" else []
        image = destination / ("bin-" + lane)
        linkmap = destination / (lane + ".map")
        row = self.cost(label, self.cc, *self.sdk, "-O3", *(self.out / (n + ".o") for n in self.drivers), obj, *extra,
                        "-Xlinker", "-map", "-Xlinker", linkmap, "-o", image)
        if cold:
            self.records[lane]["first_link"] = row
        else:
            self.records[lane]["link"].append(row)
        return image, linkmap

    def replay(self, lane, image):
        kit = self.out / (lane + ".kit")
        policy = self.policy(lane)
        label = lane + "-replay"
        self.records[lane]["replay"] = self.cost(
            label, self.tools / "pel-verify", "--library", kit, "--policy", policy, "--linked", image, "--json",
            env={"PATH": "/no-tools"})
        receipt = json.loads((self.logs / (label + ".log")).read_bytes())
        require(receipt["verified"] and receipt["policy_sha256"] == sha(policy)
                and receipt["linked"] == [dict(path=str(image), platform="macos-arm64", sha256=sha(image))],
                "receiver did not check " + lane)
        receipt["linked"][0]["path"] = image.name
        self.receipts[lane] = receipt
        return receipt

    def build(self, lane, destination, index):
        state = self.records[lane]
        first = index == 0
        label = lane + ("-first" if first else f"-clean-{index}")
        if first:
            state.update(clean=[], link=[])
        if lane in self.proved_lanes:
            entries = self.work / (lane + "-cache") / "proofs-v1"
            if not first:
                entries.rename(destination / (lane + "-previous"))
            cost = self.proved(lane, destination, label, False)
            if not first:
                repeated = self.proved(lane, destination, lane + f"-unchanged-{index}", True)
                require(repeated["object_sha256"] == cost["object_sha256"], "rebuild changed the archive")
                state.setdefault("unchanged", []).append(repeated)
        else:
            cost = self.native(lane, destination, label)
        if first:
            state["first"] = cost
        else:
            require(state["first"]["object_sha256"] == cost["object_sha256"], "nondeterministic output " + lane)
            state["clean"].append(cost)
        image, linkmap = self.link(lane, destination, label + "-link", first)
        if first:
            receipt = self.replay(lane, image) if lane in self.proved_lanes else None
            self.inspect(lane, image, linkmap, receipt)
        print(f"{label:18} wall {cost['wall_s']:8.3f} s  CPU {cost['cpu_s']:8.3f} s  "
              f"RSS {cost['peak_mib']:8.1f} MiB", flush=True)

    def inspect(self, lane, image, linkmap, receipt):
        self.images[lane] = machine["inspect"](self.objdump, image, linkmap, suite["names"](lane), receipt)
        status = json.loads(command(image, "check-hand" if lane == "hand" else "check", str(suite["SEED"])))
        require(status == dict(kernels=len(suite["names"](lane)), scalars=65536, lengths=514),
                "incomplete boundary checks")
        self.images[lane]["checks"] = status

    def check_supplied(self):
        app = self.work / "supplied-driver"
        kit = self.work / "supplied-driver.kit"
        policy = NATIVE / "hand.policy"
        suite["prepare"](app, "hand")
        (app / "pel.toml").write_text('path = "driver"\n')
        cost = self.cost("supplied", self.tools / "pel", "build", "--lib", app, "--policy", policy, "-o", kit,
                         "--jobs", "2", "--json", env={"PEL_CACHE": str(self.work / "hand-cache")})
        built = json.loads((self.logs / "supplied.log").read_bytes())
        reports, _ = project_reports(app, "hand", built)
        original = self.origins["hand"]
        for name in suite["HAND"]:
            require(reports[name]["stack"] == original[name]["stack"] == 0
                    and reports[name]["code"] == original[name]["code"], "supplied leaf acquired a compiler frame")
        verify = [self.tools / "pel-verify", "--library", kit, "--linked", self.out / "bin-hand", "--json", "--policy"]
        replay = self.cost("supplied-verify", *verify, policy, env={"PATH": "/no-tools"})
        response = json.loads((self.logs / "supplied-verify.log").read_bytes())
        require(response["verified"] and response["body_sha256"] == self.receipts["hand"]["body_sha256"]
                and response["policy_sha256"] == sha(policy) and response["linked"][0]["sha256"] == sha(self.out / "bin-hand"),
                "different linked bytes under forced leaf driver")
        wrong = self.out / "wrong-stack.policy"
        contents = json.loads(policy.read_bytes())
        for claim in contents["exports"].values():
            claim["stack_bytes"] = 96
        write(wrong, contents)
        refused = subprocess.run([*verify, wrong], cwd=self.out, capture_output=True, text=True, timeout=180,
                                 env=self.env | {"PATH": "/no-tools"})
        (self.logs / "wrong-stack.log").write_text(refused.stdout + refused.stderr)
        require(refused.returncode > 0 and "stack requirement differs from policy" in refused.stdout + refused.stderr,
                "wrong stack policy was not explicitly rejected")
        native = [self.tools / "pel-verify", "--library", kit, "--linked", self.out / "bin-c", "--json", "--policy", policy]
        replaced = subprocess.run(native, cwd=self.out, capture_output=True, text=True, timeout=180,
                                  env=self.env | {"PATH": "/no-tools"})
        (self.logs / "wrong-body.log").write_text(replaced.stdout + replaced.stderr)
        require(replaced.returncode > 0 and "linked" in (replaced.stdout + replaced.stderr).lower(),
                "different linked implementation was not rejected")
        self.result["supplied"] = dict(reports=reports, cost=cost, replay=replay,
                                       wrong_stack_refused=True, wrong_body_refused=True)

    def run(self, builds, quick, idle):
        self.prepare()
        idle.before("build-0")
        for lane in self.lanes:
            self.build(lane, self.out, 0)
        require(len({self.images[k]["dispatcher_bytes"] for k in self.lanes}) == 1,
                "different measurement loops")
        for i in range(1, builds + 1):
            idle.before(f"build-{i}")
            with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                pivot = i % len(self.lanes)
                for lane in self.lanes[pivot:] + self.lanes[:pivot]:
                    self.build(lane, Path(tmp), i)
        if not quick:
            idle.before("replay")
            cost = self.cost("checkall", sys.executable, "-I", "-B", HERE / "checkall.py",
                             "--go", self.tools / "pel-check", "--py", "all", "--jobs", "2",
                             "--log", self.out / "crosscheck", *self.root_proofs)
            summary = (self.logs / "checkall.log").read_text().strip().splitlines()[-1]
            check_replay("runtime benchmarks", summary, "all")
            self.result["crosscheck"] = dict(replay=summary, cost=cost)
            print(summary, flush=True)


def run_samples(result, out, idle):
    config = result["config"]
    rounds = config["rounds"]
    target = config["target_ms"] * 1000000
    samples = result["samples"] = []
    loads = result["round_load"] = []
    previous = None
    with (out / "samples.jsonl").open("x") as log:
        for index, job, seed, order in suite["schedule"](rounds, config["quick"]):
            name, size, pattern = job
            if previous != index:
                idle.before(f"round-{index+1}")
                print(f"Timing round {index + 1}/{rounds}", flush=True)
                loads.append(list(os.getloadavg()))
                previous = index
            rows = {}
            for lane in order:
                image = out / ("bin-" + lane)
                row = json.loads(command(image, name, str(size), pattern, str(seed), str(target)))
                for k, expected in (("name", name), ("pattern", pattern), ("size", size), ("seed", seed)):
                    require(row.pop(k) == expected, "unexpected sample " + k)
                rows[lane] = row
            require(len({r["fingerprint"] for r in rows.values()}) == 1, "implementations disagree on " + name)
            record = dict(index=index, job=suite["identifier"](job), seed=seed, order=order, rows=rows)
            samples.append(record)
            log.write(json.dumps(record, separators=(",", ":")) + "\n")
            log.flush()
    require(all(sha(out / ("bin-" + lane)) == image["sha256"] for lane, image in result["images"].items()),
            "linked image changed during measurement")


def main():
    cli = argparse.ArgumentParser(description="Measure verified ARM64 Pel and native C and Rust libraries on Apple silicon.")
    cli.add_argument("output", type=Path)
    default = ROOT / "target/release" if (ROOT / "Cargo.toml").is_file() else ROOT.parents[1] / "bin"
    cli.add_argument("--bin", type=Path, default=default)
    cli.add_argument("--quick", action="store_true", help="smoke test without bulk data or Python replay")
    cli.add_argument("--budget", type=Path, nargs="?", const=HERE / "runbench.json")
    cli.add_argument("--compact", action="store_true", help="keep replayable kits and linked programs without build caches")
    idle_arg(cli)
    args = cli.parse_args()
    idle = Idle(args.wait_idle)
    require(platform.system() == "Darwin" and platform.machine() == "arm64", "native Apple silicon runner required")
    require(not (args.quick and args.budget), "quick measurements do not meet release coverage")
    args.bin = args.bin.resolve(strict=True)
    args.output = args.output.resolve()
    args.output.mkdir(parents=True)
    started = time.monotonic()
    config = dict(quick=args.quick, rounds=3 if args.quick else suite["ROUNDS"], seed=suite["SEED"],
                  builds=1 if args.quick else suite["BUILDS"], target_ms=4 if args.quick else suite["CLOCK_MS"],
                  proof_jobs=2, library_jobs=2)
    result = dict(schema="pel-native-1", passed=False, config=config, inputs=inputs(), contracts=contracts())
    path = args.output / "result.json"
    try:
        workspace = runpy.run_path(str(HERE / "benchwork.py"))["workspace"]
        with workspace(args.output, result, args.compact) as scratch:
            build = Build(args, result, scratch)
            build.run(config["builds"], args.quick, idle)
            write(path, result)
            run_samples(result, args.output, idle)
            idle.record(result)
            if not args.quick:
                build.check_supplied()
        require(result["inputs"] == inputs(), "benchmark inputs changed during the run")
        budget = runpy.run_path(str(HERE / "runbudget.py"))
        result["summary"] = budget["summarize"](result)
        budget["check_live"](result, args.output, args.bin)
        if args.budget:
            limits = json.loads(args.budget.read_bytes())
            verdict = budget["evaluate"](result, limits)
            result["budget"] = dict(verdict, sha256=sha(args.budget))
            require(verdict["passed"], "runtime regression: " + ", ".join(verdict["failures"]))
        result["passed"] = True
    except (OSError, ValueError) as error:
        result["error"] = str(error)
        raise
    finally:
        idle.record(result)
        result["elapsed_s"] = round(time.monotonic() - started, 3)
        write(path, result)
    print("Passed native benchmarks in", args.output)


if __name__ == "__main__":
    main()
