import argparse
import contextlib
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
from threading import Timer


HERE = Path(__file__).resolve().parent
common = runpy.run_path(str(HERE / "library.py"))
require, parse, encode, digest = (common[k] for k in ("require", "parse", "json_bytes", "digest"))
SCHEMA = "pel-unit-1"
AXIOMS = ["eta", "infinity", "select"]
SUFFIXES = (".lib", ".holproof", ".thy")
EXTENSIONS = frozenset((
    "written", "repeat_byte", "ranges", "integerops", "integersteps", "maskops", "masksteps", "narrowops", "narrowsteps", "narrowguard", "signedreads", "branchops", "branchsteps",
    "choices", "choicesteps", "packed", "packedsteps", "stores", "bulk", "bulk_suffix"
))


def identifier(name):
    return isinstance(name, str) and re.fullmatch("[A-Za-z_][A-Za-z_0-9]{0,199}", name) is not None


def plain(path):
    require(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return path.read_bytes()


def interfaces(root):
    require(root.is_dir(), f"expected interface directory {root}")
    files = {}
    for path in sorted(root.iterdir()):
        if path.suffix == ".peli":
            require(identifier(path.stem), f"bad interface name {path.name}")
            files[path.name] = plain(path)
        elif path.suffix in common["SOURCE"] or path.name in ("approved.lock", "approved.text"):
            raise ValueError(f"supply only interfaces in {root}, found {path.name}")
    require(files, f"no interfaces in {root}")
    return files


def snapshot(root, shared):
    files = interfaces(shared) if shared else {}
    for path in sorted(root.iterdir()):
        key = path.name
        if key in ("approved.lock", "approved.text"):
            raise ValueError("a unit cannot use a project approval")
        if path.suffix in common["SOURCE"] or key == "pel.toml":
            require(path.suffix in (".pel", ".peli", ".hints") or key == "pel.toml", f"unexpected unit file {key}")
            require(key == "pel.toml" or identifier(path.stem), f"bad unit file name {key}")
            require(key not in files, f"duplicate interface {key}")
            files[key] = plain(path)
    require("pel.toml" in files, "a unit requires pel.toml with a function target")
    return files


def materialize(root, files):
    root.mkdir()
    for key, content in files.items():
        (root / key).write_bytes(content)


def owned(name, key, calls):
    if key.endswith("_result"):
        return key.removesuffix("_result") in calls
    return key in EXTENSIONS or key in (name + "_body", name + "_code", name + "_ranges", name + "_rules")


def collect(build, out, record, files):
    name = record["name"]
    nodes = {}
    dependencies = {}

    def walk(path):
        key = path.stem
        if key in nodes or path.parent.name.startswith("model-"):
            return
        require(path.suffix == ".lib" and identifier(key), "invalid library in unit closure")
        if not owned(name, key, record["calls"]):
            require(path.parent == build and (key.startswith("vocab_") or key.endswith(("_shape", "_face"))),
                    f"unsupported private proof {key}")
            dependencies[key] = digest(plain(path.with_suffix(".thy")))
            return
        uses = [Path(line) for line in plain(path.with_suffix(".uses")).decode().splitlines() if line]
        for dep in uses:
            walk(dep)
        hashes = {}
        for ext in SUFFIXES:
            data = plain(path.with_suffix(ext))
            hashes[ext] = digest(data)
            (out / (key + ext)).write_bytes(data)
        nodes[key] = dict(uses=[p.stem for p in uses], hashes=hashes)

    walk(build / (name + "_body.lib"))
    required = record.pop("imports")
    record.update(proofs=nodes, declarations=dependencies,
                  interfaces={key: digest(files[key]) for key in required if key in files})
    (out / "unit.json").write_bytes(encode(record))
    return record


def check_metadata(unit, public):
    name = unit["name"]
    require(identifier(name) and unit["schema"] == SCHEMA and unit["conditional"] is True and unit["linked"] is False,
            "invalid separate compilation record")
    require(set(unit) == {"schema", "name", "conditional", "inputs", "calls", "linked", "layout", "checker",
                          "proofs", "declarations", "interfaces"}
            and re.fullmatch("[0-9a-f]{64}", unit["inputs"]), "invalid unit fields")
    calls = unit["calls"]
    require(type(calls) is list and all(map(identifier, calls)) and calls == sorted(set(calls)) and name not in calls,
            f"bad calls from {name}")
    imports = unit["interfaces"]
    require(type(imports) is dict and imports and all(k in public and digest(public[k]) == h for k, h in imports.items()),
            f"public interface or layout changed for {name}")
    for key in [name, *calls]:
        require(key.split("__pel_")[0] + ".peli" in imports, f"missing public interface for {key}")
    nodes = unit["proofs"]
    declarations = unit["declarations"]
    require(type(nodes) is dict and type(declarations) is dict and all(identifier(k) for k in declarations)
            and all(k + "_face" in declarations for k in [name, *calls]), f"missing declaration for {name}")
    for suffix in ("_body", "_code"):
        item = nodes.get(name + suffix, {})
        require(type(item) is dict and type(item.get("uses")) is list
                and all(identifier(d) and (not d.endswith("_result") or d in nodes) for d in item["uses"]),
                f"missing component proof in {name}")
    for key, node in nodes.items():
        require(identifier(key) and owned(name, key, calls) and set(node) == {"uses", "hashes"}
                and set(node["hashes"]) == set(SUFFIXES) and type(node["uses"]) is list
                and all(map(identifier, node["uses"])) and len(set(node["uses"])) == len(node["uses"]),
                f"bad proof in {name}")
        if key.endswith("_result"):
            supplier = key.removesuffix("_result")
            require([d for d in node["uses"] if d.endswith("_face")] == [supplier + "_face"]
                    and all(not dep.endswith(("_body", "_rules", "_code", "_result", "_ranges", "_shape"))
                            for dep in node["uses"])
                    and all(key in nodes[name + suffix]["uses"] for suffix in ("_body", "_code")),
                    f"unbound result proof in {name}")
    checker = unit["checker"]
    require(set(checker) == {"OK", "Name", "Proof", "Face", "Machine", "Calls", "Evidence", "LocalStack", "Contract",
                             "Code", "Bytes", "Files", "Hits", "Steps", "Replayed", "Obligations", "ObligationHits",
                             "SavedSteps", "Axioms"} and checker["Name"] == name and checker["Calls"] == calls and checker["OK"] is True
            and checker["Axioms"] == AXIOMS and type(checker["LocalStack"]) is int
            and checker["Proof"] == nodes[name + "_body"]["hashes"][".holproof"]
            and checker["Machine"] == nodes[name + "_code"]["hashes"][".holproof"],
            f"bad checked component {name}")


def graph(records):
    sequence, seen = [], set()
    active = set()

    def visit(name):
        require(name in records, f"missing implementation for {name}")
        require(name not in active, f"recursive unit dependency at {name}")
        if name not in seen:
            active.add(name)
            for child in records[name]["calls"]:
                visit(child)
            active.remove(name)
            seen.add(name)
            sequence.append(name)

    visit("main")
    require(len(sequence) == len(records), "unit outside the main dependency graph")
    return sequence


def prepare(root, public, folders):
    records, locations = {}, {}
    for folder in folders:
        unit = parse(plain(folder / "unit.json"))
        check_metadata(unit, public)
        name = unit["name"]
        require(name not in records, f"duplicate unit {name}")
        records[name], locations[name] = unit, folder
    order = graph(records)
    directory = root / "objects"
    directory.mkdir()
    seen = {}
    rows, proofs = [], []
    for name in order:
        unit = records[name]
        rows.append(" ".join([name, str(unit["checker"]["LocalStack"]), *unit["calls"]]))
        nodes = unit["proofs"]
        for key, node in nodes.items():
            require(key not in seen or ((key in EXTENSIONS or key.endswith("_result")) and node == seen[key]), f"conflicting proof {key}")
            for suffix in SUFFIXES:
                path = locations[name] / (key + suffix)
                data = plain(path)
                require(digest(data) == node["hashes"][suffix], f"unit file changed: {path.name}")
                if key not in seen:
                    (directory / path.name).write_bytes(data)
            if key not in seen:
                seen[key] = node
                proofs.append(" ".join([key, *node["uses"]]))
    (directory / "units").write_text("\n".join(rows) + "\n")
    (directory / "proofs").write_text("\n".join(proofs) + "\n")
    return records


def recheck(build, records, checker, env, timeout):
    catalog = parse(plain(build / "layout.json"))
    layouts = {v["name"]: v for v in catalog["layouts"]}
    measured = {}
    for name, unit in records.items():
        for key, expected in unit["declarations"].items():
            require(digest(plain(build / (key + ".thy"))) == expected, f"changed declaration {key}")
        require(unit["layout"]["schema"] == catalog["schema"] and
                all(layouts.get(v["name"]) == v for v in unit["layout"]["layouts"]), f"layout changed for {name}")
        for key, proof in unit["proofs"].items():
            require(digest(plain(build / (key + ".holproof"))) == proof["hashes"][".holproof"],
                    f"changed proof for {key}")
    with subprocess.Popen([checker, "--edit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL, env=env) as child:
        stop = Timer(timeout, child.kill)
        stop.start()
        try:
            for name in graph(records):
                unit = records[name]
                command = json.dumps([str(build / (name + "_body.holproof")), name])
                at = time.monotonic()
                child.stdin.write((command + "\n").encode())
                child.stdin.flush()
                raw = child.stdout.readline()
                elapsed = time.monotonic() - at
                require(raw, f"incomplete unit replay for {name}")
                reply = parse(raw)
                require(reply.get("OK") is True, f"independent unit replay failed for {name}: {reply.get('Error')}")
                for key in ("Name", "Proof", "Machine", "Calls", "LocalStack", "Contract", "Code", "Bytes", "Axioms"):
                    require(reply[key] == unit["checker"][key], f"{name}: independent {key} mismatch")
                measured[name] = dict(seconds=round(elapsed, 6), files=reply["Files"], hits=reply["Hits"],
                                      steps=reply["Steps"], replayed=reply["Replayed"],
                                      obligations=reply["Obligations"], obligation_hits=reply["ObligationHits"])
            child.stdin.close()
            require(not child.stdout.read(1) and child.wait() == 0, "unexpected unit replay result")
        finally:
            stop.cancel()
            if child.poll() is None:
                child.kill()
    return catalog, measured


def dual(call, root, work, checker):
    build = root / "build"
    output = call(sys.executable, "-I", "-B", HERE / "checkall.py", "--jobs", "1", "--py", "all",
                  "--go", checker, "--image", build / "program.holproof", "program_machine", build / "program.bin",
                  "--log", work / "replay", build)
    found = re.search(rb"checked: (\d+) traces, (\d+) inferences, (\d+) bytes by check.go; (\d+) traces, (\d+) inferences, (\d+) bytes by check.py; unchecked: 0\n", output)
    require(found and found.groups()[:3] == found.groups()[3:] and int(found[1]) > 0, "incomplete independent unit link replay")
    return dict(traces=int(found[1]), steps=int(found[2]), bytes=int(found[3]), unchecked=0)


def execute(args, work):
    pel = args.pel.resolve(strict=True)
    env = common["build_environment"](os.environ, True)
    env["PEL_JOBS"] = str(args.jobs)
    checker, verifier = pel.with_name("pel-check"), pel.with_name("pel-verify")
    out = args.output.absolute()
    require(not os.path.lexists(out), f"expected a new output at {out}")
    source = args.directory.resolve(strict=True)

    def call(*cmd, approved=False):
        proc = subprocess.run(cmd, cwd=work, env=dict(env, PEL_APPROVED="1") if approved else env,
                              capture_output=True, timeout=args.timeout)
        if proc.returncode:
            raise ValueError((proc.stdout + proc.stderr).decode(errors="replace")[-2300:])
        return proc.stdout

    root = work / "project"
    if args.action == "unit":
        require(len(args.parts) == 1 and identifier(args.parts[0]), "expected one unit name")
        name = args.parts[0]
        files = snapshot(source, args.interfaces)
        materialize(root, files)
        raw, obj = work / "raw", work / "unit"
        call(pel, "__unit", root, name, "-o", raw)
        record = parse(plain(raw / "unit.json"))
        require(record["name"] == name, "different checked unit")
        obj.mkdir()
        collect(raw / "build", obj, record, files)
        check_metadata(record, files)
        require(files == snapshot(source, args.interfaces), "unit inputs changed during compilation")
        publish(obj, out)
        return record
    env["PEL_PROOF_CACHE_MB"] = "0"
    public = interfaces(source)
    materialize(root, dict(public, **{"pel.toml": b'path = "driver"\ntarget = "function"\nexact = true\n'}))
    records = prepare(root, public, [Path(p).resolve(strict=True) for p in args.parts])
    policy = plain(args.policy) if args.policy else None
    cmd = (pel, "__unit-link", root)
    call(*cmd)
    proposal = parse(call(*cmd, "review"))
    require(not proposal["assumptions"] and not proposal["missing_facts"], "incomplete unit proof proposal")
    call(*cmd, "pin", proposal["proposed_lock_sha256"])
    shutil.rmtree(root / "build")
    call(*cmd, approved=True)
    build = root / "build"
    report = parse(plain(build / "report.json"))
    require(report["approval"] == "all" and report["shape"] == "function" and report["exact"]
            and report["main_fixed"] and not report["assumptions"] and not report["free"] and not report["open"]
            and not report["updated_facts"], "expected a closed function with exact result and outputs")
    catalog, measured = recheck(build, records, checker, env, args.timeout)
    candidate = work / "function.policy"
    if policy is None:
        call(verifier, "--write-policy", root, "-o", candidate)
    else:
        candidate.write_bytes(policy)
    delivery = work / "linked"
    delivery.mkdir()
    package = delivery / "program.pelproof"
    image = plain(build / "program.bin")
    with ThreadPoolExecutor(max_workers=2) as pool:
        replay = pool.submit(dual, call, root, work, checker)
        call(verifier, "--pack", root, "-o", package)
        verified = call(verifier, "--policy", candidate, package)
        require(("Function SHA256 " + digest(image)).encode() in verified, "wrong linked function bytes")
        checks = replay.result()
    require(interfaces(source) == public and (not args.policy or plain(args.policy) == policy), "link inputs changed")
    receipt = dict(schema="pel-linked-units-1", linked=True, assumptions=[], layout=catalog,
                   units={name: dict(calls=v["calls"], producer_inputs=v["inputs"], unit=digest(encode(v)),
                                     proof=v["checker"]["Proof"],
                                     code=v["checker"]["Code"]) for name, v in records.items()},
                   policy=digest(plain(candidate)), image=digest(image), bytes=len(image), independent=checks)
    if args.action == "policy":
        os.link(candidate, out)
    else:
        (delivery / "program.bin").write_bytes(image)
        (delivery / "link.json").write_bytes(encode(receipt))
        publish(delivery, out)
    return receipt | dict(replay_metrics=measured)


def publish(stage, out):
    out.mkdir()
    added = []
    try:
        for item in sorted(stage.iterdir(), key=lambda p: p.suffix == ".json"):
            dest = out / item.name
            os.link(item, dest)
            added.append((item, dest))
    except BaseException:
        for item, dest in reversed(added):
            with contextlib.suppress(OSError):
                if not dest.is_symlink() and item.samefile(dest):
                    dest.unlink()
        with contextlib.suppress(OSError):
            out.rmdir()
        raise


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("pel", type=Path)
    parser.add_argument("action", choices=("unit", "build", "policy"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("parts", nargs="+")
    parser.add_argument("-o", dest="output", type=Path, required=True)
    parser.add_argument("--policy", type=Path)
    parser.add_argument("--interfaces", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args()
    require(1 <= args.jobs <= 32 and args.timeout >= 1, "invalid unit build limits")
    require(bool(args.policy) == (args.action == "build"), "use --policy with build --units")
    require(not args.interfaces or args.action == "unit", "use --interfaces with unit")
    require("PEL_ADMIT" not in os.environ, "PEL_ADMIT is incompatible with separate compilation")
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=".pel-units-", dir=args.output.absolute().parent) as temp:
        record = execute(args, Path(temp).resolve(strict=True))
    print(json.dumps(record | dict(elapsed_seconds=round(time.monotonic() - started, 3)), separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"pel: {error}")
