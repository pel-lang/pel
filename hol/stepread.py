import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys
import threading


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def statement(kernel, term):
    item = kernel["terms"].items[term]
    if item[0] == "b":
        return item[1]
    if item[0] == "l":
        return ("lambda", statement(kernel, item[2]))
    if item[0] == "c":
        return item[1]
    value = kernel["numeral"](term)
    if value is not None:
        return ("number", value)
    args = []
    while item[0] == "a":
        args.append(statement(kernel, item[2]))
        item = kernel["terms"].items[item[1]]
    require(item[0] == "c", "unexpected term in step bound")
    return (item[1], *reversed(args))


def expected(symbol, bound):
    base = "pel_" + symbol
    installed = ("installed", base + "_code", 2, 1)
    inside = ("<", ("+", 1, base + "_size"), "WORD")
    goal = ("meets_in", ("lambda", ("number", bound)), 2, 1, 0, base + "_writes", base + "_spec")
    body = ("==>", ("/\\", installed, inside), goal)
    for _ in range(3):
        body = ("!", ("lambda", body))
    return body


def inspect(requests, hol):
    kernel = runpy.run_path(str(hol / "check.py"))
    deps_of = runpy.run_path(str(hol / "checkall.py"))["deps_of"]
    stream = kernel["Stream"]
    seen, active, axioms = {}, set(), set()
    total = 0

    def visit(path):
        nonlocal total
        if path in seen:
            return seen[path]
        require(path not in active, "cyclic proof dependency")
        active.add(path)
        needed = {}
        for dep in deps_of(str(path)):
            sub = Path(dep)
            child = visit(sub)
            needed.update(child[0])
            needed[sub] = child[1]
        kernel["enter"](list(needed.values()))
        stream.cur = kernel["Delta"]()
        info = {}
        count, _ = kernel["read"](str(path), [], axioms, info)
        require(info["closed"], "truncated proof")
        total += count
        stream.cur.named.update(info["fresh"])
        kernel["clear_terms"]()
        if any(name in kernel["defs"] for name, _ in kernel["standard_logic"]()):
            kernel["check_logic"]()
        seen[path] = needed, stream.cur, info["digest"]
        stream.cur = None
        active.remove(path)
        return seen[path]

    def context(path):
        deps, delta, digest = visit(path)
        kernel["enter"]([*deps.values(), delta])
        kernel["clear_terms"]()
        kernel["check_logic"]()
        return deps, delta, digest

    results = {}
    for project, request in requests.items():
        build = Path(request["build"])
        program = build / "program.holproof"
        linked, _, program_sha = context(program)
        image = kernel["byte_list"]("program_machine")
        require(program_sha == request["proof"] and sha(image) == request["image"]
                and (build / "program.bin").read_bytes() == image, "linked program differs from proof")
        functions = {}
        for name in request["bounds"]:
            require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name), "unexpected function name")
            functions[name] = kernel["byte_list"]("pel_" + name + "_machine")
        rows = results[project] = {}
        for name, bound in request["bounds"].items():
            target = build / (name + "_steps.holproof")
            deps, delta, digest = context(target)
            code = build / (name + "_code.holproof")
            require(code in linked and code in deps, "step and program proof use different code")
            label = "pel_" + name + "_steps"
            require(label in delta.named, "missing step theorem")
            term, = kernel["thaw"](delta.named[label])
            require(statement(kernel, term) == expected(name, bound), "wrong checked step theorem")
            machine = kernel["byte_list"]("pel_" + name + "_machine")
            require(machine and machine == functions[name] and len(machine) % 4 == 0
                    and any(image.startswith(machine, k) for k in range(0, len(image), 4)),
                    "counted bytes differ from linked program")
            rows[name] = dict(theorem=label, bound=bound, proof_sha256=digest, code_proof_sha256=seen[code][2],
                              machine_sha256=sha(machine), bytes=len(machine))
    require(results and total > 0 and axioms <= {"eta", "infinity", "select"}, "missing step evidence")
    require(all(sha(p.read_bytes()) == data[2] for p, data in seen.items()), "proof changed during replay")
    return dict(projects=results, inferences=total, traces=len(seen), axioms=sorted(axioms))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("request", type=Path)
    parser.add_argument("--hol", type=Path, required=True)
    args = parser.parse_args()
    job = json.loads(args.request.read_bytes())
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    rows = []
    worker = threading.Thread(target=lambda: rows.append(inspect(job, args.hol)))
    worker.start()
    worker.join()
    if not rows:
        sys.exit("could not verify the proposed step bound")
    print(json.dumps(rows[0], sort_keys=True))


if __name__ == "__main__":
    main()
