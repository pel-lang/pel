import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
session = runpy.run_path(str(HERE / "session.py"))
snap = runpy.run_path(str(HERE / "snapshot.py"))
scratch = runpy.run_path(str(ROOT / "hol/benchwork.py"))
fixture, require, sha, distribution = (session[k] for k in ("fixture", "require", "sha", "distribution"))
CASES = ("read", "write", "contract", "call", "hilbert", "shared-1025", "shared-16383", "mixed")


def workload(case):
    if case == "hilbert":
        root = ROOT / "examples/hilbert"
        return {p.name: p.read_bytes() for p in sorted(root.iterdir())
                if p.suffix in {".pel", ".peli"} or p.name == "pel.toml"}, "kind"
    if case.startswith(("shared-", "tree-")):
        return fixture["sources"](case)
    files, name = fixture["sources"]("checker")
    return files, {"mixed": name, "read": name, "write": "put", "contract": name, "call": "tm_kind"}[case]


def edits(case, name, files, count):
    unit = name + ".pel"
    current = files[unit]
    if case == "read" or case.startswith(("shared-", "tree-")):
        yield from fixture["variants"]("checker" if case == "read" else case, current, count)
        return
    data = current.decode()
    yield "warm", current
    for k in range(1, count + 1):
        if case == "write":
            text = data.replace("h[i] = v as u64;", f"let w = (v as u64) + {k};\n        h[i] = w - {k};")
        elif case == "contract":
            text = data.replace("ensures\n", f"ensures\n        i == {k} && h.len() <= {k} ==> r == 0,\n")
        elif case == "call":
            text = data.replace("return x % 8;", f"let y = (x as usize) + {k};\n    return ((y - {k}) % 8) as u32;")
        elif case == "hilbert":
            text = data.replace("return r;", f"if r < {k} {{ return r; }}\n    return h[p];")
        else:
            raise ValueError(case)
        require(data != text, "unchanged edit")
        yield f"edit-{k - 1}", text.encode()
    old, new = {
        "write": ("h[i] = v as u64;", "h[i] = 0;"),
        "contract": ("i >= h.len() ==> r == 0", "i >= h.len() ==> r == 1"),
        "call": ("return x % 8;", "return 0;"),
        "hilbert": ("return r;", "return 0;"),
    }[case]
    require(data.count(old) == 1, "no invalid case")
    yield "invalid", data.replace(old, new).encode()
    yield "restore", current


def scenarios(case, name, files, count):
    yield "initial", {}
    for label, data in edits(case, name, files, count):
        yield label, {} if label == "warm" else {name + ".pel": data}
        if label.startswith("edit-"):
            yield "repeat-" + label[5:], {}


MIXED = ("read", "write", "call", "contract", "callee")


def schedule(case, files, target, count):
    if case != "mixed":
        for label, changes in scenarios(case, target, files, count):
            yield label, case, target, changes
        return
    targets = dict(read=target, write="put", call="tm_kind", contract=target, callee="tm_kind")
    versions = {key: dict(edits(key, name, files, count)) for key, name in targets.items() if key != "callee"}
    versions["callee"] = dict(edits("contract", target, files, 2 * count))
    yield "initial", "read", target, {}
    yield "warm", "read", target, {}
    for key in ("write", "call"):
        yield "prime-" + key, key, targets[key], {}
    for i in range(count):
        for key in MIXED:
            name = targets[key]
            unit = target if key == "callee" else name
            index = count + i if key == "callee" else i
            data = versions[key][f"edit-{index}"]
            yield f"edit-{i}-{key}", key, name, {unit + ".pel": data}
            yield f"repeat-{i}-{key}", key, name, {}
    yield "invalid", "read", target, {target + ".pel": versions["read"]["invalid"]}
    yield "restore", "read", target, {k + ".pel": files[k + ".pel"] for k in sorted(set(targets.values()))}


def summarize(rows):
    groups = {}
    for kind in ("edit-", "repeat-"):
        records = [row for name, row in rows.items() if name.startswith(kind)]
        metrics = {k: distribution([r["process"][k] for r in records])
                   for k in ("confirmed_s", "wall_s", "cpu_s", "client_cpu_s", "peak_mib", "prepare_s")}
        values = [x["process"]["confirmed_s"] for x in records]
        metrics["within_ms"] = {str(ms): sum(x * 1000 <= ms for x in values) for ms in (20, 100, 250, 500)}
        metrics["memoized"] = sum("reused_from" in r for r in records)
        metrics["distinct_code"] = len({r["checker"]["Code"] for r in records})
        metrics["distinct_proofs"] = len({r["checker"]["Proof"] for r in records})
        active = [r for r in records if "reused_from" not in r]
        metrics["proof"] = {k: sum(r["profile"]["proof"][k] for r in active) for k in ("hits", "count")} if active and all("profile" in row for row in active) else None
        metrics["checker"] = {k: sum(r["checker"][k] for r in active) for k in ("Hits", "Files", "Steps", "Replayed")}
        groups[kind[:-1]] = metrics
    return groups


def identity(tools):
    return {n: sha(tools / n) for n in ("pel", "pel-prover", "pel-check")}


def stream(out, folder, tools, jobs, count, case, mode, idle=None, cache=None, prefix="", profile_enabled=True, preparation=None):
    files, target = workload(case)
    path = folder / "project"
    path.mkdir(parents=True)
    for key, data in files.items():
        (path / key).write_bytes(data)
    profile = folder / "timing.tsv"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(cache or folder / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1",
               PEL_NO_DIAGNOSE="1", PEL_PROFILE=str(profile))
    if preparation is not None:
        require(mode == "snapshot" and preparation in (0, 1, 2), "invalid import preparation")
        env["PEL_EDIT_PREPARE"] = str(preparation)
    if profile_enabled == "compiler":
        env["PEL_EDIT_PROFILE"] = env.pop("PEL_PROFILE")
    elif not profile_enabled:
        del env["PEL_PROFILE"]
    out.update(profile_enabled=profile_enabled, preparation=preparation, mode=mode, target=target, case=case, jobs=jobs, count=count,
               shared=cache is not None, tools=identity(tools),
               files={key: hashlib.sha256(data).hexdigest() for key, data in files.items()},
               lines=sum(len(data.splitlines()) for data in files.values()))
    rows = out["phases"] = {}
    resident = mode == "snapshot"
    command = (tools / "pel", "edit", path) + (("--snapshot",) if resident else ())
    tree = None
    pos = 0
    if idle is not None:
        idle.before(prefix + "initial")
    with session["Session"](command, env, folder / "editor.log") as editor:
        out["session"] = editor.summary
        for number, (label, kind, target, changes) in enumerate(schedule(case, files, target, count), 1):
            if idle is not None and label != "initial":
                idle.before(prefix + label)
            client_cpu = 0

            def prepare():
                nonlocal tree, client_cpu
                start = time.thread_time()
                if resident:
                    if tree is None:
                        tree = snap["root"](files)
                    tree, payload = snap["request"](tree, target, changes)
                else:
                    for key, data in changes.items():
                        (path / key).write_bytes(data)
                    payload = target.encode() + b"\n"
                client_cpu = time.thread_time() - start
                return payload

            def confirm(events):
                nonlocal client_cpu
                start = time.thread_time()
                if resident:
                    require(all(e.get("snapshot") == snap["SCHEMA"] and e.get("applied") is True
                                and e["inputs"] == snap["identity"](tree)
                                for e in events.values()), "wrong input identity at " + label)
                client_cpu += time.thread_time() - start

            events, metrics = editor.request(target, prepare=prepare, confirm=confirm)
            metrics["client_cpu_s"] = round(client_cpu, 6)
            row = rows[label] = dict(process=metrics, kind=kind, target=target, updates={k: hashlib.sha256(v).hexdigest() for k, v in changes.items()})
            result = events.get("checked", {})
            if resident and (label == "warm" or label.startswith("repeat-")):
                prior = list(rows.values())[-2]
                require(list(events) == ["checked"] and result["reused_from"] == number - 1
                        and result["checker"] == prior["checker"] and result["inputs"] == prior["inputs"]
                        and result["calls"] == prior["calls"], "wrong immutable result reuse")
                row.update(stages=["checked"], checker=result["checker"], inputs=result["inputs"],
                           reused_from=result["reused_from"], calls=result["calls"], linked=False)
            else:
                row.update(session["check"](events, label, target))
            if label == "invalid":
                row["inputs"] = events["rejected"].get("inputs")
            if profile_enabled:
                with profile.open("rb") as stream:
                    stream.seek(pos)
                    part = stream.read()
                    pos = stream.tell()
                if "reused_from" not in row:
                    log = folder / (label + ".tsv")
                    log.write_bytes(part)
                    row["profile"] = session["base"]["profile"](log, target)
                else:
                    require(b"\nrun\t" not in part and b"\nprover\t" not in part, "unexpected proof work on reuse")
            require(not (path / "build").exists(), "editor changed project artifacts")
            print(case, mode, label, f"{1000 * metrics['confirmed_s']:.2f} ms", flush=True)
            yield label
    out["cpu_s"] = session["cpu_account"](rows, out["session"])
    out["summary"] = summarize(rows)
    if case == "mixed":
        out["by_kind"] = {kind: summarize({k: v for k, v in rows.items() if v["kind"] == kind}) for kind in MIXED}


def trial(*args, **kwargs):
    for _ in stream(*args, **kwargs):
        pass


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--case", choices=CASES, action="append")
    ap.add_argument("--mode", choices=("disk", "snapshot"), required=True)
    ap.add_argument("--count", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--prepare", type=int, choices=(0, 1, 2))
    profile = ap.add_mutually_exclusive_group()
    profile.add_argument("--plain", action="store_true")
    profile.add_argument("--counters", action="store_true")
    args, idle = scratch["options"](ap)
    cases = args.case or list(CASES)
    require(1 <= args.count <= 512 and 1 <= args.jobs <= 32 and len(set(cases)) == len(cases), "bad arguments")
    folder = args.output.resolve()
    folder.mkdir(parents=True)
    data = dict(schema="pel-edit-scenarios-1", passed=False, cases={}, mode=args.mode,
                cpu=platform.machine(), os=platform.platform(), python=platform.python_version())
    try:
        with scratch["workspace"](folder, data, True) as work:
            for name in cases:
                case = data["cases"][name] = {}
                trial(case, work / name, args.bin.resolve(), args.jobs, args.count, name, args.mode, idle,
                      args.cache.resolve() if args.cache else None, name + "/", "compiler" if args.counters else not args.plain, args.prepare)
            data["passed"] = True
    finally:
        idle.record(data)
        (folder / "result.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
