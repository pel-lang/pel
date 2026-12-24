import json
from pathlib import Path
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "core/examples"


def source(path):
    return (EXAMPLES / f"{path}.pel").read_bytes()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(tree, count, output):
    sys.path.insert(0, str(tree / "core"))
    from verify import OUTPUT, Rejected, Session, declare, digest

    rows = []
    denied = 0
    started = perf_counter_ns()
    with Session(tree / "target/release", tree / "prover/theories") as session:
        startup = (perf_counter_ns() - started) / 1e6

        def check(label, text=None, rule=None, **options):
            start = perf_counter_ns()
            if rule is not None:
                (text,) = session.compiler.render(("scan.pel",), "scan", rule, OUTPUT)
                options["prefix"] = rule
            receipt = session.check(text, **options)
            ms = (perf_counter_ns() - start) / 1e6
            require(receipt["OK"] and receipt["Input"] == digest(text), "wrong input")
            if rule is not None:
                require(receipt["Relation"] == digest(rule), "wrong rule")
            rows.append(dict(case=label, wall_ms=ms, receipt=receipt))
            return receipt

        def edit(label, images, *args, **options):
            after = check(label, *args, **options)
            require(after["Image"] not in images, "unchanged machine code")
            require(after["Replayed"] > 0, "missing replay for changed code")
            images.add(after["Image"])
            again = check(label + "-same", *args, **options)
            require(again["Hits"] == again["Files"], "miss on repeated input")
            require(not again["Replayed"], "replayed repeated input")
            for key in ("Input", "Model", "Image", "Reference", "Steps", "Candidate"):
                require(again[key] == after[key], "unstable " + key)
            return after

        prefix = source("prefix")
        cold = check("cold", prefix)
        require(cold["Steps"] == cold["Replayed"] and not cold["Hits"], "warm start")
        images = {cold["Image"]}
        for i in range(count):
            text = prefix.replace(b"return 2;", f"return {i + 3};".encode(), 1)
            old = edit("body", images, text)
            spec = text.replace(b"<= 513", f"<= {600 + i}".encode())
            new = check("contract", spec)
            require(old["Image"] == new["Image"], "extra image change")
            require(old["Demands"] != new["Demands"], "unchanged obligations")
            require(new["Replayed"] and 8 in new["Reused"], "lost machine proof")

        search = source("find_block")
        for i in range(count):
            edit("search", images, search.replace(b"begin", f"b{i:04}".encode()))

        law = source("journal/entry")
        (original,) = session.compiler.render(("scan.pel",), "scan", law, OUTPUT)
        for i in range(count):
            rule = law.replace(b"DATA", f"V{i:03}".encode())
            edited = edit("format", images, rule=rule)
            renamed = rule.replace(b"start", f"point{i}".encode())
            same = check("rename", rule=renamed)
            require(edited["Image"] == same["Image"], "renaming changed the image")
            require(not same["Replayed"], "renaming lost proof reuse")
            if i % 8 == 0:
                try:
                    session.check(original, prefix=rule)
                except Rejected as e:
                    require("cannot prove" in str(e), str(e))
                    denied += 1
                else:
                    raise ValueError("accepted a scanner for a different tag")

        record = source("try_encode")
        for i in range(count):
            size = str(4096 + i).encode()
            edit("guard", images, record.replace(b"4294967296", size))

        common = source("common")
        api = (EXAMPLES / "common/interface.peli").read_bytes()
        equal = source("equal/main")
        field = source("field_is/main")
        for i in range(count):
            changed = field.replace(b"text.find(delimiter)", f"text.find({i})".encode())
            report = edit(
                "field", images, common, interface=api, callers=[equal, changed]
            )
            if i:
                require(report["Reused"] == list(range(15)), "lost comparison proofs")

        numeral = [source("parse_index/numeral")]
        index = declare(numeral, source("parse_index/main"))
        law = declare(numeral, (EXAMPLES / "parse_index/interface.peli").read_bytes())
        first = declare(numeral, source("field_index/main"))
        for i in range(count):
            changed = first.replace(b"line.find(delimiter)", f"line.find({i})".encode())
            report = edit("result", images, index, interface=law, callers=[changed])
            if i:
                require(report["Reused"] == list(range(12)), "lost decimal proofs")

        leaf = source("copy_bytes")
        declaration = (EXAMPLES / "copy_bytes/interface.peli").read_bytes()
        child = source("copy_if_fits/main")
        parent = source("copy_value/main")
        for i in range(count):
            changed = parent.replace(b"255", str(254 - i).encode())
            report = edit(
                "caller", images, leaf, interface=declaration, callers=[child, changed]
            )
            if i:
                require(report["Reused"] == list(range(15)), "lost callee proofs")

    output.write_text(
        json.dumps(dict(startup_ms=startup, rejected=denied, rows=rows), indent=2)
        + "\n"
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3]))
