import hashlib
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CHECKER = ROOT / "examples/checker"


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def label(index):
    return "main" if index == 0 else "node_" + str(index)


def branch(name, left, right):
    start = f"""pub fn {name}(a: usize, b: usize) -> (r: usize)
    requires a + b < 4294967296
    ensures r == a + b
{{
"""
    if not left:
        return start + "    return a + b;\n}\n"
    return start + f"""    let total = {left}(a, b);
    return {right}(total, 0);
}}
"""


def sources(fixture):
    if fixture == "checker":
        files = {p.name: p.read_bytes() for p in sorted(CHECKER.iterdir())
                 if p.suffix in {".pel", ".peli"} or p.name == "pel.toml"}
        return files, "get"
    if fixture == "slice":
        return {"main.pel": (CHECKER / "get.pel").read_bytes().replace(b"fn get(", b"fn main(").replace(b"u32", b"usize"),
                "pel.toml": b'target = "function"\npath = "new"\nexact = true\n'}, "main"
    style, count = fixture.split("-")
    count = int(count)
    require(style in {"tree", "shared"} and 1 <= count <= 16383 and count % 2 == 1,
            "expected checker, slice or a positive odd tree/shared size")
    files = {"pel.toml": b'target = "function"\npath = "new"\nexact = true\n'}
    for i in range(count):
        name = label(i)
        left = label(2*i + 1) if 2*i + 1 < count else None
        right = label(2*i + 2) if left else None
        if style == "shared" and not left and i > count // 2:
            left, right = label(count // 2), label(count // 2)
        files[name + ".pel"] = branch(name, left, right).encode()
    return files, label(count // 2 if style == "shared" else count - 1)


def variants(fixture, raw, count):
    require(1 <= count <= 1024, "expected 1 to 1024 fresh edits")
    original = raw.decode()
    prefix, original_body = original.split("{\n", 1)
    prefix += "{\n"
    fresh = []
    if fixture in {"checker", "slice"}:
        after = """    if i < h.len() {
        let x = h[i] % 4294967296;
        return x as u32;
    }
    return 0;
}
"""
        bad = original_body.replace("return 0;", "return 1;")
        for k in range(1, count):
            fresh.append(f"""    if i >= h.len() {{
        return 0;
    }}
    let value = h[i] % 4294967296;
    return (value + {k} - {k}) as u32;
}}
""")
    else:
        after = "    return b + a;\n}\n"
        bad = "    return a;\n}\n"
        for k in range(1, count):
            fresh.append(f"""    if a < {k} {{
        return a + b;
    }}
    return b + a;
}}
""")
    bodies = [after, *fresh]
    if fixture == "slice":
        bodies = [body.replace("u32", "usize") for body in bodies]
    require(len(set([*bodies, original_body, bad])) == count + 2, "non-unique edit")
    yield "warm", raw
    for i, text in enumerate(bodies):
        yield f"edit-{i}", (prefix + text).encode()
    yield "invalid", (prefix + bad).encode()
    yield "restore", raw


def prepare(root, fixture):
    files, name = sources(fixture)
    root.mkdir()
    for path, data in files.items():
        (root / path).write_bytes(data)
    return dict(files={p: digest(data) for p, data in files.items()}, target=name)


def trace_identity(data):
    names = {}

    def rename(match):
        key = match.group()
        return match[1] + str(names.setdefault(key, len(names))).encode()

    return digest(re.sub(rb"(?m)^(v [^ \r\n]+%)\d+(?= \d+\n)", rename, data))


def inspect(build, name):
    results, identities = {}, {}
    for kind in ("face", "shape", "code", "body", "steps"):
        proof = build / f"{name}_{kind}.holproof"
        if proof.exists():
            require(proof.stat().st_size > 0, "empty proof " + proof.name)
            data = proof.read_bytes()
            results[kind] = digest(data)
            identities[kind] = trace_identity(data)
    require({"face", "code", "body"} <= results.keys(), "missing machine-code proof")
    printed = build / (name + "_code.out")
    require(printed.is_file() and printed.stat().st_size > 0, "missing printed code")
    code = [line for line in printed.read_bytes().splitlines() if line.startswith(b"print pel_" + name.encode() + b"_code = ")]
    require(len(code) == 1, "ambiguous instruction sequence")
    return dict(proofs=results, inferences=identities, instructions=digest(code[0]))


def evidence(path):
    memo = {}

    def visit(proof):
        if proof in memo:
            require(memo[proof], "cyclic proof imports")
            return memo[proof]
        memo[proof] = None
        uses = proof.with_suffix(".uses")
        if uses.exists():
            children = [visit(Path(p).with_suffix(".holproof")) for p in uses.read_text().splitlines() if p]
        else:
            require(proof.name == "base.holproof", f"missing imports of {proof.name}")
            children = []
        memo[proof] = digest(b"pel-edit-deps-1" + sha(proof).encode() + "".join(children).encode())
        return memo[proof]

    return visit(path), len(memo)
