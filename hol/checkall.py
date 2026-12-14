import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def deps_of(path):
    stem = path[: -len(".holproof")]
    uses = stem + ".uses"
    folder, base = os.path.split(stem)
    if not os.path.exists(uses) and "." in base:
        uses = os.path.join(folder, base.split(".")[0] + "_body.uses")
    if not os.path.exists(uses):
        return []
    out = []
    with open(uses) as listing:
        for raw in listing:
            line = raw.rstrip("\n")
            if not line.strip() or line.strip() == "--use":
                continue
            if line.startswith("--use "):
                words = line[6:].split(" --use ")
            elif line.endswith(".lib") and ".lib " not in line:
                words = [line]
            else:
                words = [line] if os.path.isfile(line) else line.split()
            for word in words:
                if not word.endswith(".lib"):
                    raise SystemExit(f"checkall: {uses}: {word} is not a library")
                out.append(os.path.abspath(word[:-4] + ".holproof"))
    return out


def facts(path):
    lib = path[: -len(".holproof")] + ".lib"
    if not os.path.exists(lib):
        return None
    names = set()
    with open(lib, "rb") as f:
        for line in f:
            if line.startswith(b"fact "):
                names.add(line.split()[1].decode())
    return names


def groups_of(targets, closure, size, jobs):
    if jobs < 1:
        raise ValueError("need at least one verifier")
    roots = set(targets)
    for t in targets:
        roots.difference_update(closure[t])
    groups = [{"targets": [], "files": set(), "cost": 0} for _ in range(min(jobs, len(roots)))]
    cost = lambda files: sum(size[p] for p in files)
    weight = {p: size[p] + cost(closure[p]) for p in roots}
    peak = 0
    for t in sorted(roots, key=lambda p: (-weight[p], p)):
        need = closure[t] | {t}

        def score(group):
            extra = cost(need - group["files"])
            end = group["cost"] + extra
            return max(peak, end) * len(groups) + extra, extra, end

        best = min(groups, key=score)
        best["targets"].append(t)
        best["cost"] += cost(need - best["files"])
        best["files"].update(need)
        peak = max(peak, best["cost"])
    if not set(targets).issubset(set().union(*(g["files"] for g in groups))):
        raise ValueError("proof dependency cycle or incomplete closure")
    return [g for g in groups if g["targets"]]


def launch(name, command, group, deps, log):
    listing = os.path.join(log, f"{name}.list")
    with open(listing, "w") as f:
        for p in sorted(group["files"]):
            files = [p] + deps[p]
            row = " ".join(files)
            if row.split() != files:
                row = json.dumps(files)
            f.write(row + "\n")
    guard = [sys.executable, "-I", os.path.join(HERE, "guard.py")]
    with open(os.path.join(log, f"{name}.log"), "w") as out:
        return subprocess.Popen(guard + command + ["--graph", listing], stdout=out, stderr=subprocess.STDOUT)


FILE = re.compile(r"file (.+): (\d+) steps, (\d+) lemmas, (\d+) theorems, (\d+) bytes, "
                  r"\d+ sealed kept at most, [0-9.]+ s, sha256 ([0-9a-f]{64})")


def collect(path):
    done, names, rejected, peak = {}, {}, [], 0
    with open(path) as f:
        for line in f:
            if line.startswith("file "):
                m = FILE.fullmatch(line.rstrip("\n"))
                if not m or m[1] in done:
                    rejected.append(f"incomplete or duplicate report in {path}")
                    continue
                done[m[1]] = (int(m[2]), int(m[5]), int(m[3]), int(m[4]), m[6])
            elif line.startswith("names "):
                head, sep, rest = line[6:].rpartition(": ")
                if not sep or head in names:
                    rejected.append(f"incomplete or duplicate name list in {path}")
                    continue
                names[head] = frozenset(rest.split())
            elif line.startswith("rejected: ") or line.startswith("guard: stopped") or line.startswith("skipped "):
                rejected.append(line.strip())
            elif line.startswith("guard: peak "):
                peak = int(line.split()[2])
    if names.keys() != done.keys():
        rejected.append(f"missing report or proof names in {path}")
    return {p: (*v, names[p]) for p, v in done.items() if p in names}, rejected, peak


def disagreements(first, second):
    return [f"replays disagree for {p}" for p in sorted(first.keys() & second.keys()) if first[p] != second[p]]


def run(label, command, targets, closure, deps, size, jobs, log):
    start = time.monotonic()
    groups = groups_of(targets, closure, size, jobs)
    procs = [launch(f"{label}{i}", command, g, deps, log) for i, g in enumerate(groups)]
    codes = [p.wait() for p in procs]
    done, problems, peak, work = {}, [], 0, 0
    for i, code in enumerate(codes):
        got, rejected, top = collect(os.path.join(log, f"{label}{i}.log"))
        peak = max(peak, top)
        work += sum(v[1] for v in got.values())
        problems += [f"{label}: {r}" for r in rejected]
        if code != 0 and not rejected:
            problems.append(f"{label}: exit {code} (log {log}/{label}{i}.log)")
        if set(got) != groups[i]["files"]:
            problems.append(f"{label}: incomplete graph or unexpected files in {log}/{label}{i}.log")
        problems.extend(disagreements(done, got))
        done.update(got)
    for p in list(done):
        got = done[p][-1]
        wanted = facts(p)
        missing = sorted(wanted - got) if wanted is not None else []
        if missing:
            problems.append(f"{label}: {p}: the library has facts the trace does not prove: {' '.join(missing[:5])}")
            done.pop(p, None)
    print(f"checkall: {label}: {len(groups)} processes, {time.monotonic() - start:.1f} s, peak {peak} MB, {work} bytes read in all")
    return done, problems


def proof_graph(dirs, since, picks):
    folders, found, selected = {}, set(), set()

    def key(path):
        folder, name = os.path.split(path)
        if folder not in folders:
            folders[folder] = os.path.realpath(folder)
        return os.path.join(folders[folder], name)

    for directory in dirs:
        for root, _, files in os.walk(directory):
            for name in files:
                if not name.endswith(".holproof"):
                    continue
                path = os.path.join(root, name)
                entry = key(path)
                found.add(entry)
                if "all" in picks or any(p.endswith(f"/{s}.holproof") or f"/{s}/" in p
                                         for s in picks for p in (entry, os.path.abspath(path))):
                    selected.add(entry)
    targets = sorted(p for p in found if os.path.getmtime(p) >= since)
    deps, todo = {}, list(targets)
    while todo:
        p = todo.pop()
        if p not in deps:
            deps[p] = [key(d) for d in deps_of(p)]
            todo += deps[p]
    return targets, len(found) - len(targets), deps, selected


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dirs", nargs="+")
    ap.add_argument("--go", required=True)
    ap.add_argument("--py", default="")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--pyjobs", type=int, default=1)
    ap.add_argument("--since")
    ap.add_argument("--log", default="build/checkall")
    a = ap.parse_args()
    if a.jobs < 1 or a.pyjobs < 1:
        ap.error("parallelism must be positive")
    os.makedirs(a.log, exist_ok=True)
    since = os.path.getmtime(a.since) if a.since else 0
    picks = [s for s in a.py.split(",") if s]
    targets, old, deps, selected = proof_graph(a.dirs, since, picks)
    missing = sorted(p for p in deps if not os.path.exists(p))
    for p in missing:
        users = [q for q in deps if p in deps[q]]
        print(f"checkall: {users[0]} uses a library without a proof file: {p}")
    closure = {}

    visiting = set()

    def close(p):
        if p in visiting:
            raise SystemExit(f"checkall: proof dependency cycle at {p}")
        if p not in closure:
            visiting.add(p)
            closure[p] = set()
            for d in deps[p]:
                closure[p] |= {d} | close(d)
            visiting.remove(p)
        return closure[p]

    good = [p for p in targets if not (close(p) | {p}) & set(missing)]
    size = {p: os.path.getsize(p) for p in deps if os.path.exists(p)}
    command = [os.path.abspath(a.go)]
    pytargets = [p for p in good if p in selected]
    pydone, pywanted, more = {}, set(), []
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        gofut = ex.submit(run, "go", command, good, closure, deps, size, a.jobs, a.log)
        if pytargets:
            pywanted = set().union(*[closure[p] | {p} for p in pytargets])
            pydone, more = run("py", [sys.executable, "-I", os.path.join(HERE, "check.py")], pytargets, closure, deps, size, a.pyjobs, a.log)
        done, problems = gofut.result()
    problems += more
    problems.extend(disagreements(done, pydone))
    unchecked = sorted((set(deps) - set(done)) | (pywanted - set(pydone)))
    for p in problems:
        print(f"checkall: {p}")
    for p in unchecked:
        print(f"checkall: unchecked: {p}")
    if old:
        print(f"checkall: {old} older traces in {' '.join(a.dirs)} are not from this run and were not swept")
    go_steps, go_bytes = sum(v[0] for v in done.values()), sum(v[1] for v in done.values())
    py_steps, py_bytes = sum(v[0] for v in pydone.values()), sum(v[1] for v in pydone.values())
    print(f"checked: {len(done)} traces, {go_steps} inferences, {go_bytes} bytes by check.go; {len(pydone)} traces, {py_steps} inferences, {py_bytes} bytes by check.py; unchecked: {len(unchecked)}")
    sys.exit(1 if problems or unchecked or missing else 0)


if __name__ == "__main__":
    main()
