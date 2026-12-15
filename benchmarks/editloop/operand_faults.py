import argparse
import json
import os
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
trials = runpy.run_path(str(HERE / "transactions.py"))
different = runpy.run_path(str(HERE / "varied.py"))
require, Run, base, scratch, change = (trials[k] for k in ("require", "Run", "base", "scratch", "changed"))
CASES = ("lib", "holproof", "key", "own", "seal", "uses", "thy")


def damage(path, remove):
    if remove:
        path.unlink()
    else:
        info = path.stat()
        data = bytearray(path.read_bytes())
        data[len(data) // 2] ^= 1
        path.write_bytes(data)
        os.utime(path, ns=(info.st_atime_ns, info.st_mtime_ns))


def loading(test, mode):
    name = "args"
    key = name + ".pel"
    source = test.files[key]
    first = test.check("initial", name)
    folder = test.proof.parent
    lib = folder / (name + "_loading.lib")
    body = folder / (name + "_body.uses")
    code = folder / (name + "_code.uses")
    seen = {first["Code"]}

    def step(label, index, enabled=True, shift=False):
        raw = different["change"](name, source.decode(), index).encode()
        if shift:
            raw = change(raw, b"put(o, 10, kind)", b"put(o, 27, kind)")
        report = test.check(label, name, {key: raw})
        require(report["Code"] not in seen and report["Machine"] != first["Machine"], "old machine " + label)
        seen.add(report["Code"])
        active = mode != "off" and enabled
        for path in (body, code):
            require((str(lib) in path.read_text().splitlines()) == active, "loading import " + label)
        if active:
            imports = lib.with_suffix(".uses").read_text().splitlines()
            require(str(code.with_suffix(".lib")) not in imports, "generalization uses concrete machine")
            test.rows[label]["general"] = base["sha"](lib.with_suffix(".holproof"))
        return test.rows[label].get("general")

    step("structure", 33, False)
    proof = step("generalize", 34)
    test.check("unchanged", name, reuse=True)
    for i, extension in enumerate(CASES):
        for remove in (False, True):
            label = ("remove_" if remove else "modify_") + extension
            if mode == "damaged":
                damage(lib.with_suffix("." + extension), remove)
            require(step(label, 35 + i * 2 + int(remove)) == proof, "different loading proof " + label)
    supplied = lib.with_suffix(".given")
    supplied.write_bytes(b"external")
    step("supplied", 51, False)
    require(supplied.read_bytes() == b"external", "changed external proof")
    supplied.unlink()
    require(step("resume", 52) == proof, "did not recover loading")
    moved = step("two_words", 53, shift=True)
    if mode != "off":
        require(moved != proof, "did not bind both changed words")
    other = step("new_position", 54, shift=True)
    if mode != "off":
        require(other != proof and other != moved, "reused original fixed words")
    bad = change(source, b"    let p =", b"    assert 1 == 0;\n    let p =")
    test.check("invalid", name, {key: bad}, reject="no proof")
    restored = test.check("restore", name, {key: source})
    require(all(restored[k] == first[k] for k in ("Code", "Contract", "Face", "Machine", "Calls", "Axioms")),
            "different claims after restoration")
    test.check("repeat", name, reuse=True)


def edits(test, mode):
    target = "arg1"
    key = target + ".pel"
    raw = test.files[key]
    get = test.files["get.pel"]
    first = test.check("initial", target)
    root = test.proof.parent
    body = root / (target + "_body.uses")
    proof = root / (target + "_operand.holproof")
    code = root / (target + "_code.lib")
    seen = {first["Code"]}

    def imported():
        return proof.with_suffix(".lib") in [Path(k) for k in body.read_text().splitlines()]

    def apply(label, index, changes=None, variant=None, expected=True):
        source = different["change"](target, raw.decode(), index).encode() if variant is None else variant
        result = test.check(label, target, {key: source} | (changes or {}))
        require(result["Code"] not in seen, "unexpected machine reuse " + label)
        seen.add(result["Code"])
        require(result["Machine"] != first["Machine"] and result["Proof"] != first["Proof"], "stale binding")
        require(imported() == (mode != "off" and expected), "wrong specialization " + label)
        if imported():
            require(code not in [Path(k) for k in proof.with_suffix(".uses").read_text().splitlines()],
                    "abstract proof reads the concrete code")
            require(str(code) in body.read_text().splitlines(), "specialization missing code")
            test.rows[label]["general"] = base["sha"](proof)
        return result

    apply("generalize", 1)
    test.check("unchanged", target, reuse=True)
    digest = test.rows["generalize"].get("general")
    for i, extension in enumerate(CASES):
        for remove in (False, True):
            label = ("remove_" if remove else "modify_") + extension
            if mode == "damaged":
                damage(proof.with_suffix("." + extension), remove)
            apply(label, 2 + i * 2 + int(remove))
            require(test.rows[label].get("general") == digest, "wrong restoration " + label)
    modified = change(get, b"i >= h.len() ==> r == 0", b"i >= h.len() ==> r <= 1")
    apply("dependency", 21, {"get.pel": modified})
    apply("restore_dependency", 22, {"get.pel": get})
    if mode != "off":
        require(test.rows["restore_dependency"]["general"] == digest, "changed original theorem")
    both = change(raw, b"get(o, 10)", b"get(o, 19)")
    apply("new_position", 0, variant=change(both, b"get(o, 9)", b"get(o, 20)"))
    apply("two_operands", 0, variant=change(change(both, b"get(o, 19)", b"get(o, 20)"), b"get(o, 9)", b"get(o, 19)"))
    if mode != "off":
        require(test.rows["new_position"]["general"] != digest and
                test.rows["two_operands"]["general"] == test.rows["new_position"]["general"],
                "operand positions not bound")
    simple = change(raw, b"    free r, o", b"    ensures r < 100\n    free r, o")
    simple = change(simple, b"return nm_intern(tok, o);", b"return 5;")
    simple = change(simple, b"return num(tok, 0, tok.len());", b"return 6;")
    apply("new_contract", 0, variant=simple, expected=False)
    candidate = change(simple, b"return 6;", b"return 9;")
    apply("bounded", 0, variant=candidate, expected=False)
    apply("bounded_again", 0, variant=change(simple, b"return 6;", b"return 12;"), expected=False)
    test.check("invalid", target, {key: change(simple, b"return 6;", b"return 100;")}, reject="no proof")
    restored = test.check("restore", target, {key: raw})
    require(all(restored[k] == first[k] for k in ("Code", "Contract", "Face", "Machine", "Calls", "Axioms")),
            "original claims lost after failed proof")
    test.check("repeat", target, reuse=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--loading", action="store_true")
    args = parser.parse_args()
    require(1 <= args.jobs <= 32, "bad job count")
    output = args.output.resolve()
    output.mkdir(parents=True)
    tools = args.bin.resolve()
    family = "loading" if args.loading else "operand"
    exercise = loading if args.loading else edits
    result = dict(schema=f"pel-edit-{family}-faults-1", tools=base["identity"](tools), passed=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_JOBS=str(args.jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1", PEL_PROOF_CACHE_MB="0")
    try:
        with scratch["workspace"](output, result, True) as root:
            env["PEL_CACHE"] = str(root / "cache")
            for mode in ("clean", "damaged", "off"):
                if args.loading:
                    env.update(PEL_EDIT_OPERANDS="1", PEL_EDIT_IMAGE="1", PEL_EDIT_LOADING="0" if mode == "off" else "1")
                else:
                    env["PEL_EDIT_OPERANDS"] = "0" if mode == "off" else "1"
                trial = Run(root / mode, tools, env, different["caller"]["project"]("top")[0])
                result[mode] = dict(rows=trial.rows)
                result[mode] = trial.run(lambda active: exercise(active, mode))
            original = result["clean"]["rows"]
            for mode in ("damaged", "off"):
                other = result[mode]["rows"]
                require(original.keys() == other.keys(), "different requests")
                for name, a in original.items():
                    b = other[name]
                    require(all(a.get(k) == b.get(k) for k in ("inputs", "stages", "rejected", "reused_from")),
                            "different verdict " + name)
                    if "report" in a:
                        same = ("Code", "Contract", "Face", "Calls", "Axioms", "Bytes", "LocalStack")
                        require(all(a["report"][k] == b["report"][k] for k in same), "different claims " + name)
                        replaced = args.loading and mode == "off" and "general" in a
                        if "reused_from" not in a:
                            require((a["report"]["Machine"] != b["report"]["Machine"]) == replaced,
                                    "unexpected installation proof " + name)
                    if mode == "damaged":
                        require(a.get("report") == b.get("report") and a.get("general") == b.get("general"),
                                "different evidence " + name)
        require(result["tools"] == base["identity"](tools), "tools changed")
        result["passed"] = True
        print("verified", 3 * len(original), "requests including", 2 * len(CASES), "faults")
    finally:
        (output / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
