import itertools
import json
import runpy
import sys
import textwrap
import zipfile


def project(s, name, code, modules=None, *, dual=True, path="driver"):
    app = s.work / name
    app.mkdir()
    cfg = f'path = "{path}"\ntarget = "function"\n'
    if dual:
        cfg += "x86_64 = true\n"
    (app / "pel.toml").write_text(cfg)
    for filename, body in {"main.pel": code, **(modules or {})}.items():
        (app / filename).write_text(textwrap.dedent(body).strip() + "\n")
    return app


def build(s, app, *, reject=None, fast=True, profile=False, env=None):
    opts = {"PEL_FAST": "1", "PEL_OLD": "0"} if fast else {}
    opts.update(env or {})
    out = s.run(s.pel, "build", app, env={"PEL_NO_DIAGNOSE": "1", **opts}, reject=reject,
                name="build " + app.name, profile=profile)
    report = app / "build/report.json"
    require(report.is_file() == (reject is None), f"inconsistent build report for {app.name}")
    return out.decode()


def replay(s, app, mutable=(), env=None):
    policy = app.with_suffix(".policy")
    pack = app.with_suffix(".pack")
    s.run(s.pel, "approve", app, env=env)
    build(s, app, env=env)
    s.run(s.pel, "policy", app, "-o", policy, env=env)
    s.run(s.pel, "pack", app, "-o", pack, env=env)
    result = json.loads(s.run(s.verifier, pack, "--policy", policy, "--json", env={"PATH": "/no-tools"}))
    expected = {"program_machine_code", "program_sized", "xprogram_machine_code", "xprogram_sized", "pel_main_unique"}
    expected.update("pel_main_unique_" + x for x in mutable)
    require(result["verified"] and sha(policy) == result["policy_sha256"]
            and expected <= set(result["checked_theorems"]), f"incomplete replay for {app.name}")
    return result


def function(body, *, params="s: &mut [u8]", requires="s.len() >= 8", ensures="r == 7", free="s"):
    header = f"pub fn main({params}) -> (r: usize)\n"
    if requires:
        header += "    requires " + requires + "\n"
    header += "    ensures " + ensures + "\n"
    if free:
        header += "    free " + free + "\n"
    return header + "{\n" + textwrap.indent(textwrap.dedent(body).strip(), "    ") + "\n}\n"


def scoped_call(s, settings):
    entry = """pub fn main(x: usize) -> (r: usize)
    requires valid(x)
    ensures r == x
{
    return identity(x);
}
"""
    helper = """pub fn identity(x: usize) -> (r: usize)
    requires valid(x)
    ensures r == x
    using (zero_is_valid)
{
    zero_is_valid();
    assert valid(0);
    return x;
}
"""
    shared = """spec fn valid(x: nat) -> bool { x < 16 }
proof fn zero_is_valid()
    ensures valid(0)
{
    valid(0);
}
"""
    app = project(s, "scopedcall", entry, {"identity.pel": helper, "valid.peli": shared})
    path = app / "identity.pel"
    path.write_text(helper.replace("using (zero_is_valid)", "using ()"))
    build(s, app, env=settings, reject="zero_is_valid, which is missing from its using clause")
    path.write_text(helper)
    build(s, app, env=settings)
    for body in ("identity_body", "xprogram"):
        inputs = (app / f"build/{body}.lib").read_text()
        require("read f lemma_zero_is_valid " in inputs and "read d spec_valid " not in inputs
                and "read f spec_valid_def " not in inputs, f"incorrect proof inputs for {body}")
    replay(s, app, env=settings)


BUMP = """pub fn bump(i: usize) -> (r: usize)
    requires i < 18446744073709551615
    ensures r == i + 1
{
    return i + 1;
}
"""


def scoped_loop(s, settings):
    source = """pub fn main(data: &[u8]) -> (r: usize)
    ensures r == data.len()
    using (initial)
{
    let mut i: usize = 0;
    assert i == 0;
    assert initial(i);
    while i < data.len()
        invariant i <= data.len()
        decreases data.len() - i
    {
        let next = bump(i);
        i = next;
    }
    return i;
}
"""
    shared = "spec fn initial(i: nat) -> bool { i == 0 }"
    app = project(s, "scopedloop", source, {"bump.pel": BUMP, "initial.peli": shared}, dual=False)
    build(s, app, env=settings)
    labels = (app / "build/main_body.labels.tsv").read_text().split("\n")
    checked = {row[1] for line in labels if len(row := line.split("\t")) >= 8 and row[7] in ("proved", "replayed")}
    require({"6.assert", "7.assert"} <= checked, "missing loop entry assertions")
    (app / "initial.peli").write_text(shared.replace("== 0", "!= 0"))
    build(s, app, env=settings, reject="line 7: at q +")
    (app / "initial.peli").write_text(shared)
    (app / "main.pel").write_text(source.replace("assert i == 0", "assert i != 0"))
    build(s, app, env=settings, reject="line 6: at q +")


def branch_points(s):
    source = """pub fn main(data: &[u8], x: usize) -> (r: usize)
    ensures r == data.len()
{
    let mut i: usize = 0;
    if data.len() > 0 {
        if data.len() == 1 {
            assert data.len() == 1;
        }
        assert data.len() > 0;
    }
    assert i == 0;
    if x + 1 == 0 {
        assert x == 18446744073709551615;
        assert x + 1 > x;
    }
    if x - 1 == 18446744073709551615 {
        assert x == 0;
    }
    while i < data.len()
        invariant i <= data.len()
        decreases data.len() - i
    {
        let next = bump(i);
        i = next;
    }
    return i;
}
"""
    app = project(s, "branchpoints", source, {"bump.pel": BUMP}, dual=False)
    settings = dict(PEL_CHECK_READS="1", PEL_PROOF_CACHE_MB="0")
    build(s, app, env=settings)
    for old, new in [
        ("data.len() == 1", "data.len() != 1"),
        ("data.len() > 0", "data.len() == 1"),
        ("i == 0", "i != 0"),
        ("x == 18446744073709551615", "x == 0"),
        ("x + 1 > x", "x + 1 == 0"),
        ("x == 0", "x != 0"),
    ]:
        line = source[:source.index(f"assert {old};")].count("\n") + 1
        (app / "main.pel").write_text(source.replace(f"assert {old};", f"assert {new};"))
        build(s, app, env=settings, reject=f"line {line}: at q +")


def proof_scope(s):
    source = """pub fn main(x: usize) -> (r: usize)
    requires state(x)
    ensures r == x
    using (local)
{
    assert local(0);
    return x;
}
"""
    definitions = """spec fn state(x: nat) -> bool { x == 0 }
spec fn local(x: nat) -> bool { x == 0 }
"""
    app = project(s, "proofscope", source, {"state.peli": definitions}, dual=False)
    out = app / "build"
    proof = out / "main_body.holproof"
    body = app / "main.pel"
    state = app / "state.peli"
    settings = dict(PEL_CHECK_READS="1", PEL_PROOF_CACHE_MB="0")
    scoped_call(s, settings)
    scoped_loop(s, settings)
    build(s, app, env=settings)
    expected = sha(out / "program.bin")
    saved = sha(proof)
    require(b"spec_local" not in proof.read_bytes(), "the assertion must be absent from the exported proof")
    summary = (out / "main_body.lib").read_text().splitlines()
    reads = {tuple(row.split()[1:3]) for row in summary if row.startswith("read ")}
    require(("c", "spec_state") in reads and ("d", "spec_state") not in reads
            and ("f", "spec_state_def") not in reads and ("d", "spec_local") in reads,
            "incorrect proof scope")
    changed = definitions.replace("== 0", "== 17", 1)
    state.write_text(changed)
    profile = s.work / "private-edit.tsv"
    build(s, app, env=dict(settings, PEL_PROFILE=str(profile)))
    kept = [r.split("\t")[-1] for r in profile.read_text().splitlines() if r.startswith("run\tmain_body\t")]
    require(kept == ["kept"] and sha(proof) == saved, "a private change should retain the body proof")
    state.write_text(changed.replace("== 0", "== 17"))
    build(s, app, env=settings, reject="this is asserted here and does not follow")
    state.write_text(definitions)
    specialized = source.replace("local(0)", "x == 0")
    body.write_text(specialized)
    build(s, app, env=settings, reject="this is asserted here and does not follow")
    body.write_text(specialized.replace("using (local)", "using (state)"))
    build(s, app, env=settings)
    state.write_text(changed)
    build(s, app, env=settings, reject="this is asserted here and does not follow")
    body.write_text(source.replace("using (local)", "using ()"))
    build(s, app, env=settings, reject="this is asserted here and does not follow")
    body.write_text(source)
    state.write_text(definitions)
    build(s, app, env=dict(settings, PEL_FRESH="1"))
    require(sha(out / "program.bin") == expected, "proof inputs changed the executable")
    return app, expected


def guarded_assertions(s):
    text = """pub fn main(s: &mut [u64], x: usize) -> (r: usize)
    ensures
        zero(x) ==> r == 0,
        r == x, s == old(s)
{
    zero(x);
    if x == 0 { return 0; }
    assert x != 0;
    return x;
}
"""
    good = {"branch": text, "nested": text.replace("assert x != 0;", "if x > 1 { assert x != 0; return x; }"),
            "loop": text.replace("assert x != 0;", """let mut i: usize = 0;
    while i < x
        invariant i <= x
        decreases x - i
    {
        assert x != 0;
        i = i + 1;
    }""")}
    checked = {}
    for key, source in good.items():
        app = project(s, "guarded_" + key, source, {"gate.peli": "spec fn zero(x: nat) -> bool { x == 0 }"}, dual=False)
        settings = dict(PEL_OPT="guided", PEL_FACTS="auto")
        build(s, app, env=settings)
        binary = app / "build/program.bin"
        checked[key] = sha(binary)
        before = (app / "main.pel").read_text()
        (app / "main.pel").write_text(before.replace("assert x != 0;", "assert x == 0;"))
        build(s, app, env=settings, reject="this is asserted here and does not follow")
        if key == "branch":
            build(s, app, env=dict(settings, PEL_FAST="0"), fast=False, reject="this is asserted here and does not follow")
        (app / "main.pel").write_text(before)
        build(s, app, env=settings)
        require(sha(binary) == checked[key], "changing a local assertion changed the restored program")
    gate = """spec fn zero(x: nat) -> bool { x == 0 }
proof fn correct(x: nat)
    requires x == 0
    ensures zero(x)
{
    zero(x);
}
"""
    source = text.replace("zero(x) ==> r == 0", "valid: (zero(x) && x == 0) ==> r == x").replace(
        "if x == 0 { return 0; }", """if x == 0 {
        under valid { assert x == 0; correct(x); }
        return 0;
    }
    under valid { assert x == 0; correct(x); }""")
    app = project(s, "guarded_named", source, {"gate.peli": gate}, dual=False)
    forks = dict(settings, PEL_GIVEN="0")
    build(s, app, env=forks)
    binary = app / "build/program.bin"
    checked["named"] = sha(binary)
    require(checked["named"] == checked["branch"], "a proof block changed the code")
    bad = "this is asserted here and does not follow"
    changes = [
        ("assert x == 0;", "assert x != 0;", bad),
        ("correct(x);", "correct(1);", bad),
        ("zero(x) && x == 0", "zero(x) || x == 1", bad),
        ("assert x != 0;", "assert x == 0;", bad),
        ("valid: ", "", "under needs a named implication"),
        ("zero(x) && x == 0", "zero(r)", "needs a condition on entry values"),
        ("zero(x) && x == 0", "s == old(s)", "needs a condition on entry values"),
        ("assert x == 0;", "return 0;", "under accepts only assertions"),
    ]
    for old, new, rejection in changes:
        require(old in source, "missing guard mutation")
        (app / "main.pel").write_text(source.replace(old, new, 1))
        build(s, app, env=forks, reject=rejection)
    (app / "main.pel").write_text(source)
    build(s, app, env=settings)
    require(sha(binary) == checked["named"], "conditional assertion restore changed the program")
    folders = [s.work / ("guarded_" + key) / "build" for key in checked]
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", "2", "--log", s.work / "assertions-replay", *folders,
                name="independent assertion replay")
    result = log.decode().strip().splitlines()[-1]
    fields = result.removeprefix("checked: ").split("; ")
    require(len(fields) == 3 and fields[0].split(" by ")[0] == fields[1].split(" by ")[0]
            and result.endswith("unchecked: 0"), "guarded assertion checkers disagree")
    return dict(code=checked, independent=result)


def loans(s):
    swap = function("""
        let p = &mut s[i..i + 1];
        let prev = p[0];
        p[0] = v as u64;
        return prev as usize;
    """, params="s: &mut [u64], i: usize, v: usize", requires="i < s.len()", free="",
        ensures="r == old(s)[i], s[i] == v, forall j in 0..s.len(): j != i ==> s[j] == old(s)[j]")
    index = function("""
        let p = &s[a..b];
        return p[i] as usize;
    """, params="s: &[u8], a: usize, b: usize, i: usize", requires="a <= b, b <= s.len(), i < b - a",
        ensures="r == s[a + i]", free="")
    loop = function("""
        let p = &mut s[2..4];
        let mut i: usize = 0;
        while i < p.len()
            invariant i <= p.len()
            decreases p.len() - i
        {
            p[i] = 0;
            i = i + 1;
        }
        s[2] = 7;
        return 7;
    """)
    branch = function("""
        let p = &mut s[2..4];
        if n == 0 {
            s[2] = 5;
        } else {
            p[0] = 5;
        }
        s[2] = 7;
        return 7;
    """, params="s: &mut [u8], n: usize")
    write = function("let p = &mut s[2..4];\np[1] = 7;\nreturn 7;")
    put = {"put.pel": """
        pub fn put(s: &mut [u8]) -> (r: usize)
            requires s.len() == 2
            ensures r == 0, s[0] == 4, s[1] == old(s)[1]
        {
            s[0] = 4;
            return 0;
        }
    """}
    valid = {
        "swap": swap, "index": index, "loop": loop, "branch": branch,
        "reborrow": function("""
            let p = &mut s[2..4];
            let q = &mut p[0..1];
            q[0] = 7;
            p[0] = 1;
            s[2] = 5;
            return 7;
        """),
        "disjoint": function("""
            let p = &mut s[2..4];
            let q = &mut s[4..6];
            p[1] = q[0];
            q[1] = p[0];
            return 7;
        """, params="s: &mut [u64]"),
        "empty": function("""
            let p = &mut s[2..4];
            let q = &mut s[3..3];
            let n: usize = q.len();
            p[1] = 7;
            return 7;
        """),
        "shared": function("""
            let a = &s[1..5];
            let b = &s[3..6];
            return (a[2] as usize) + (b[1] as usize);
        """, params="s: &[u8]", ensures="r == s[3] + s[4]", free=""),
    }
    proofs = {}
    for name, code in valid.items():
        app = project(s, name, code)
        build(s, app)
        if name in ("swap", "index"):
            proofs[name] = replay(s, app, ["s"] if name == "swap" else [])
    bounds = "bounds of p"
    conflict = "non-overlap of s and the live borrow p"
    errors = {
        "write": (write.replace("p[1]", "p[2]"), "line 7: this assert needs a proof of the " + bounds),
        "index": (index.replace("b <= s.len(), i <", "b < s.len(), i <="), bounds),
        "nested": (valid["reborrow"].replace("p[0..1]", "p[0..3]"), bounds),
        "parent": (write.replace("p[1]", "s[2] = 1;\n    p[1]"), conflict),
        "child": (valid["reborrow"].replace("q[0]", "p[0] = 2;\n    q[0]"), "non-overlap of p and the live borrow q"),
        "sibling": (valid["disjoint"].replace("s[4..6]", "s[3..6]"), conflict),
        "loop": (loop.replace("i = i + 1;", "s[2] = 7;\n        i = i + 1;"), conflict),
        "branch": (branch.replace("s[2] = 7;", "p[0] = 7;"), conflict),
        "shared": (write.replace("&mut s[", "&s["), "cannot write through the read-only borrow p"),
        "escalate": (write.replace("&mut s[", "&s[").replace("p[1]", "let q = &mut p[0..1];\n    q[0]"),
                     "cannot borrow a writable part of read-only p"),
        "read": (write.replace("p[1] = 7;", "let x = s[2];\n    p[1] = x;"), conflict),
        "shared_parent": (function("let p = &s[1..5];\ns[4] = 2;\nreturn p[3] as usize;", ensures="r == s[4]"), conflict),
        "unstable": (write.replace("let p = &mut s[2", "let mut i: usize = 0;\n    let p = &mut s[i"),
                     "bounds of the part p use i, which can change"),
        "call": (function("let p = &s[2..4];\nlet x = put(p);\nreturn 7;"), "put needs a writable slice", put),
        "direct": (function("let x = put(&s[0..2]);\nreturn 7;"), "put needs a writable slice", put),
        "argument": (function("let p = &mut s[2..5];\nlet x = put(&mut p[2..4]);\nreturn 7;"), bounds, put),
        "overlap": (function("let p = &mut s[2..4];\nlet x = put(&mut s[1..3]);\np[0] = 4;\nreturn 7;"), conflict, put),
    }
    for name, (code, reason, *modules) in errors.items():
        build(s, project(s, "bad_" + name, code, *modules, dual=False), reject=reason)
    cache = {}
    read = function("let p = &s[2..5];\nlet x = p[2];\nreturn x as usize;", params="s: &[u8]", ensures="r == s[4]", free="")
    for path in ("driver", "old"):
        app = project(s, "cache_" + path, read, dual=False, path=path)
        build(s, app, fast=False)
        binary = app / "build/program.bin"
        cache[path] = sha(binary)
        (app / "main.pel").write_text(read.replace("2..5", "2..4"))
        build(s, app, fast=False, reject="line 6: this assert needs a proof of the " + bounds)
        (app / "main.pel").write_text(read)
        build(s, app, fast=False)
        require(sha(binary) == cache[path], f"changed code after restoring {path} bounds")
    return dict(valid=list(valid), rejected=list(errors), proofs=proofs, restored=cache, assertions=guarded_assertions(s))



def allocations(s):
    exports = ["copy_into", "fill", "mark_pair", "reuse"]
    app, _, _, result, _, _ = dual_kit(s, "scratch", "scratch", exports, exports, {"mark_pair": 0, "reuse": 0})
    result.update(c_triples=33 * 36 * 36, rust_cases=65536,
                  rejected_translations=dual_translations(s, app, len(exports)))
    byte_params = dict(params="s: &mut [u8], n: usize")
    guard = """
        with p = s.alloc(n) {
            if n == 0 { return 0; }
            p[0] = 1;
            return 1;
        } else {
            if s.len() > 0 { s[0] = 1; }
            return 0;
        }
    """
    valid = {
        "freeze": function("""
            let mut k = n;
            with p = s.alloc(k) {
                k = 0;
                if p.len() > 0 { p[k] = 7; }
                return p.len();
            } else { return 0; }
        """, **byte_params, requires="", free="",
            ensures="n <= s.len() ==> r == n, n > s.len() ==> r == 0, r > 0 ==> s[0] == 7, "
                    "forall j in 0..s.len(): r == 0 || j > 0 ==> s[j] == old(s)[j]"),
        "bump": function("""
            with p = s.alloc(n) {
                with q = s.alloc(m) {
                    with last = s.alloc(k) {
                        if k > 0 { last[0] = 8; }
                        return 1;
                    } else { return 0; }
                } else { return 0; }
            } else { return 0; }
        """, params="s: &mut [u8], n: usize, m: usize, k: usize", requires="", free="",
            ensures="n + m + k <= s.len() ==> r == 1, n + m + k > s.len() ==> r == 0, "
                    "r == 1 && k > 0 ==> s[n + m] == 8, "
                    "forall j in 0..s.len(): r == 0 || k == 0 || j != n + m ==> s[j] == old(s)[j]"),
        "subpool": function("""
            with p = s.alloc(n) {
                with q = p.alloc(m) {
                    if m > 0 { q[0] = 2; }
                    return m;
                } else { return 0; }
            } else { return 0; }
        """, params="s: &mut [u8], n: usize, m: usize", requires="", free="",
            ensures="n <= s.len() && m <= n ==> r == m, n > s.len() || m > n ==> r == 0, "
                    "r > 0 ==> s[0] == 2, forall j in 0..s.len(): j > 0 || r == 0 ==> s[j] == old(s)[j]"),
        "repeat": function("""
            let mut i: usize = 0;
            while i < s.len()
                invariant
                    i <= s.len(),
                    forall j in 0..i: s[j] == 7,
                    forall j in i..s.len(): s[j] == old(s)[j]
                decreases s.len() - i
            {
                with p = s.alloc(i + 1) {
                    p[i] = 7;
                } else { return 0; }
                i = i + 1;
            }
            return i;
        """, params="s: &mut [u8]", requires="", free="", ensures="r == s.len(), forall j in 0..r: s[j] == 7"),
    }
    for name, code in valid.items():
        build(s, project(s, name, code))
    errors = {
        "escape": ("with p = s.alloc(n) { p[0] = 1; } else { return 0; }\np[0] = 2;\nreturn 0;",
                   "borrowed part p is out of scope"),
        "failed": ("with p = s.alloc(n) { return 0; } else { p[0] = 2; return 0; }", "borrowed part p is out of scope"),
        "missing": ("with p = s.alloc(n) { return 0; }", "expected else with the allocation failure block"),
        "past": ("with p = s.alloc(n) { p[n] = 1; } else { return 0; }\nreturn 0;", "bounds of p"),
        "conflict": ("with p = s.alloc(n) { s[0] = 1; p[0] = 3; return 0; } else { return 0; }",
                     "non-overlap of s and the live borrow p"),
    }
    for name, (body, reason) in errors.items():
        code = function(body, **byte_params, requires="0 < n, n < s.len()", ensures="r == 0")
        build(s, project(s, name, code), reject=reason)
    shared = function("with p = s.alloc(n) { return 0; } else { return 0; }", params="s: &[u8], n: usize",
                      requires="", free="", ensures="r == 0")
    build(s, project(s, "readonly", shared), reject="cannot borrow a writable part of read-only s")
    corrupt = function(guard, **byte_params, requires="", free="",
                       ensures="n <= s.len() && n > 0 ==> r == 1 && s[0] == 1, n > s.len() || n == 0 ==> r == 0, "
                               "forall j in 0..s.len(): r == 0 || j > 0 ==> s[j] == old(s)[j]")
    build(s, project(s, "corrupt", corrupt), reject="postcondition does not follow at the return")
    result.update(valid=list(valid), rejected=[*errors, "readonly", "corrupt"])
    return result




def generics(s):
    lib = s.example("elements")
    result = {}
    for name, symbols in (("search", ["find_byte", "find_word", "read_byte", "read_word", "head_sum"]),
                          ("edit", ["replace_byte", "replace_word"])):
        changes = symbols if name == "edit" else []
        jumps = {symbol: int(symbol.startswith("find_")) for symbol in symbols}
        app, _, _, data, _, _ = dual_kit(s, name + "lib", name, symbols, changes, jumps, max_stack=288)
        require(set(data["dependencies"]) == {"elements"}, f"missing generic dependency for {name}")
        data.update(c_cases=129 * 131, rust_cases=65536, rejected_translations=dual_translations(s, app, len(symbols)))
        result[name] = data
        expected = set(symbols)
        for unit in app.glob("build/library-1/*/*/main.pel"):
            role = unit.parent.name
            expected.remove(role)
            needed = {"get__pel_u8", "get__pel_u64", "first__pel_u8", "first__pel_u64"}
            if role != "head_sum":
                ty = "u8" if role.endswith("_byte") else "u64"
                needed = {"get__pel_" + ty}
                if role in changes:
                    needed.add("put__pel_" + ty)
            out = unit.parent / "build"
            proved = {p.name.removesuffix("_body.holproof") for p in out.glob("*__pel_*_body.holproof") if p.stat().st_size}
            require(proved == needed, f"unreachable or missing type instances in {role}")
        require(not expected, f"missing generic clients {expected}")
    require(result["search"]["dependencies"] == result["edit"]["dependencies"], "different generic package inputs")
    scalar = project(s, "scalar", """
        pub fn main(v: usize) -> (r: usize)
            requires v < 256
            ensures r == v
        {
            let a = cast::<usize, u16>(v);
            let b = cast::<u16, u8>(a);
            return b as usize;
        }
    """, {"cast.pel": """
        pub fn cast<A, B>(x: A) -> (r: B)
            requires x < 256
            ensures r == x
        {
            let t: B = x as B;
            return t;
        }
    """})
    build(s, scalar)
    result["scalar"] = replay(s, scalar)
    get = (lib / "get.pel").read_text()
    face = (lib / "get.peli").read_text()
    source = function("let v = get::<u8>(s, i);\nreturn v;", params="s: &[u8], i: usize", requires="i < s.len()",
                      ensures="r == s[i]", free="")
    cases = {
        "bare": (source.replace("::<u8>", ""), {}, "get needs explicit type arguments"),
        "type": (source.replace("::<u8>", "::<B>"), {}, "unsupported executable type argument B"),
        "arity": (source.replace("::<u8>", "::<u8,u64>"), {}, "expects 1 type argument"),
        "values": (source.replace("s, i);", "s);"), {}, "takes 2 arguments"),
        "width": (source.replace("::<u8>", "::<u64>"), {}, "a slice whose elements are a different size"),
        "repeat": (source, {"get.pel": get.replace("<T>", "<T, T>")}, "given once"),
        "interface": (source, {"get.peli": face.replace("<T>", "<A, T>")}, "expects 2 type arguments"),
        "plain": (source, {"get.pel": get.replace("<T>", "").replace("[T]", "[u8]")}, "takes no type arguments"),
        "collision": (source, {"get__pel_u8.pel": get}, "conflicts with an existing module"),
        "direct": (source.replace("get::<u8>", "get__pel_u8"), {}, "names a generated instance"),
        "contract": (source, {"get.peli": face.replace("r == s[i]", "r == 0")}, "postcondition does not follow"),
        "body": (source, {"get.pel": get.replace("s[i] as usize", "0")}, "postcondition does not follow"),
        "requires": (source, {"get.pel": get.replace("i < s.len()", "i + 1 < s.len()")}, "requires does not follow"),
    }
    for label, (code, modules, reason) in cases.items():
        site = project(s, "bad_" + label, code, {"get.pel": get, **modules}, dual=False)
        build(s, site, reject=reason)
    result["rejected"] = list(cases)
    entry, = (s.work / "searchlib").glob("build/library-1/*/head_sum")
    out = entry / "build"
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", entry, out]
    for path, old, new, reason in [
        (out / "get__pel_u64_shape.thy", "(Wro ", "(Ro ", "slice layout differs from its concrete types"),
        (entry / "main.pel", "first::<u64>", "first::<u8>", "linked type instances differ from calls"),
        (entry / "get.pel", "r == s[i]", "r == 0", "differences"),
    ]:
        original = path.read_text()
        require(old in original, f"missing mutation point in {path}")
        path.write_text(original.replace(old, new))
        try:
            s.run(*checker, reject=reason, name="generic comparison " + path.name)
        finally:
            path.write_text(original)
    s.run(*checker, name="restored generic comparison")
    result["comparison_edits"] = 3
    return result



def owned_body(body, **options):
    return function("with p = s.alloc(3) {\n" + textwrap.indent(textwrap.dedent(body).strip(), "    ")
                    + "\n} else { return 7; }", **options)


def owner_errors(s):
    moved = "owner p was moved"
    freed = "owner p was freed"
    holding = "cannot consume p while it holds allocation q"
    common = "let q = &mut p[1..3];\nlet t = &mut q[0..1];\n"
    stale = "s.free(p);\nwith b = s.alloc(3) { p[0] = 7; } else { return 7; }"
    branch = "inconsistent ownership of p across branches"
    errors = {
        "double": ("s.free(p); s.free(p);", freed),
        "double_move": ("let q = move p; let z = move p;", moved),
        "late_free": ("let q = move p; s.free(p);", moved),
        "late_move": ("s.free(p); let q = move p;", freed),
        "old_write": ("let q = move p; p[0] = 7;", moved),
        "old_read": ("s.free(p); let x = p[1];", freed),
        "length": ("s.free(p); let x = p.len();", freed),
        "request": ("s.free(p); with a = s.alloc(p.len()) {} else {}", freed),
        "subpool": ("let q = move p; with b = p.alloc(1) {} else {}", moved),
        "call": ("s.free(p); let v = inspect(p);", freed),
        "condition": ("let q = move p; if p[0] == 7 { return 7; }", moved),
        "descendant": (common + "s.free(p); t[0] = 7;", "cannot use t after " + freed),
        "reborrow": (common + "let z = move p; let b = &t[0..1];", "cannot use t after " + moved),
        "borrow": (common + "s.free(q);", "q is not an allocation owner"),
        "copy": ("let q = p;", "cannot copy owner p"),
        "copy_return": ("return p;", "cannot copy owner p"),
        "copy_store": ("p[0] = p;", "cannot copy owner p"),
        "nested_length": ("with q = s.alloc(p.len()) { s.free(p); let bad = q[q.len()]; } else { return 7; }",
                          "bounds of q"),
        "assigned": ("let mut q: usize = 0; q = p;", "cannot copy owner p"),
        "wrong": ("p.free(p);", "belongs to s and cannot be freed by p"),
        "unowned": ("let q = move s;", "s is not an allocation owner"),
        "held": ("with q = p.alloc(1) { s.free(p); } else {}", holding),
        "indirect": ("let v = &mut p[0..2]; with q = v.alloc(1) { let z = move p; } else {}", holding),
        "stale": (stale, freed),
        "shadow": ("let p: usize = 1;", "cannot rebind p"),
        "source": ("let s: usize = 1;", "cannot rebind s"),
        "spent": ("s.free(p); let p: usize = 1;", "cannot rebind p"),
        "rename": ("let s = move p;", "allocation owner s needs a new name"),
        "branch": ("if s.len() > 8 { s.free(p); }", branch),
        "partial_move": ("with b = s.alloc(1) { let q = move p; } else {}", branch),
        "both": ("if s.len() == 8 { s.free(p); } else { let q = move p; } p[0] = 7;",
                 "owner p was consumed"),
        "parent": ("s[0] = 1;\ns.free(p);", "non-overlap of s and the live borrow p"),
    }
    for kind, tail in (("backedge", ""), ("continue", "continue;"), ("break", "break;")):
        loop = "let mut i: usize = 0;\nwhile i < 1 invariant i <= 1 decreases 1 - i { s.free(p); i = i + 1; " + tail + " }"
        errors[kind] = loop, "loop must preserve ownership of p"
    for name, (body, reason) in errors.items():
        build(s, project(s, "owner_" + name, owned_body(body + "\nreturn 7;"), dual=False), reject=reason)
    return list(errors)


def owner_restore(s):
    source = owned_body("""
        let a = &mut p[0..2];
        a[1] = 7;
        s.free(p);
        return 7;
    """)
    app = project(s, "retire", source)
    build(s, app)
    out = app / "build"
    def identity():
        return {n: sha(out / n) for n in ("program.bin", "xprogram.bin", "main_body.holproof", "xprogram.holproof")}
    original = identity()
    invalid = source.replace("a[1] = 7;\n        s.free(p);", "s.free(p);\n        a[1] = 7;")
    require(invalid != source, "unchanged stale access")
    src = app / "main.pel"
    opts = {"PEL_FAST": "1", "PEL_OLD": "0", "PEL_NO_SEARCH": "1", "PEL_NO_DIAGNOSE": "1"}
    src.write_text(invalid)
    s.run(s.pel, "build", app, env=opts, reject="cannot use a after owner p was freed", name="invalid retire")
    require(not (out / "report.json").exists(), "stale receipt after failed ownership check")
    src.write_text(source)
    s.run(s.pel, "build", app, env=opts, name="restored retire")
    require(identity() == original and (out / "report.json").is_file(), "changed code after restoring ownership")
    return original


def owner_proofs(s):
    both = owned_body("""
        if s.len() > 8 { s.free(p); } else { let q = move p; s.free(q); }
        with t = s.alloc(8) { t[7] = 7; return 7; } else { return 0; }
    """, ensures="r == 7, s[7] == 7, forall j in 0..s.len(): j != 7 ==> s[j] == old(s)[j]", free="")
    early = owned_body("""
        if s.len() == 8 { s.free(p); return 7; }
        let x = &mut p[0..2];
        x[1] = 4;
        let q = move p;
        let a = &mut q[1..2];
        a[0] = 7;
        let z = move q;
        let r1 = z[1];
        s.free(z);
        return r1 as usize;
    """)
    child = owned_body("""
        with q = p.alloc(2) {
            let z = move q;
            z[0] = 7;
            p.free(z);
            s.free(p);
            return 7;
        } else { return 7; }
    """)
    empty = function("""
        with p = s.alloc(0) {
            let a = move p;
            with q = s.alloc(s.len()) {
                s.free(a);
                let n = q.len();
                s.free(q);
                return n;
            } else { return 0; }
        } else { return 0; }
    """, requires="", ensures="r == s.len(), forall j in 0..r: s[j] == old(s)[j]", free="")
    predicate = function("""
        if a <= n && (b == 1 || !(b < a)) { return 3; } else { return 4; }
    """, params="a: usize, b: usize, n: usize", free="", requires="",
        ensures="a <= n && (b == 1 || !(b < a)) ==> r == 3, a > n || (b != 1 && b < a) ==> r == 4")
    wide = function("let mut i: usize = 0;\nwhile i < n invariant i <= n, n <= 3 decreases n - i {\n"
                    + "    let mut scratch: usize = 0;\n" + "    scratch = scratch + 1;\n" * 32
                    + "    i = i + 1;\n}\nreturn i;", params="n: usize", free="", requires="n <= 3", ensures="r == n")
    valid = dict(both=both, early=early, child=child, empty=empty, predicate=predicate, wide=wide)
    proofs = {}
    for name, code in valid.items():
        app = project(s, name, code)
        build(s, app)
        if name == "wide":
            machine = (app / "build/xprogram.bin").read_bytes()
            require(b"\x0f\x83" in machine and b"\xe9" in machine, "missing long loop branches")
        if name in ("predicate", "wide", "both"):
            proofs[name] = replay(s, app, ["s"] if name == "both" else [])
    return list(valid), proofs


def owner_joins(s):
    source = (s.share / "examples/owned/recycle.pel").read_text().replace("fn recycle(", "fn main(")
    app = project(s, "joined", source)
    out = app / "build"
    def artifacts():
        return [sha(out / name) for name in ("program.bin", "xprogram.bin", "main_body.holproof")]
    def script():
        return (out / "main_body.thy").read_text()
    trial = s.measurements("ownership")
    first = trial.build("paths", app)
    separate = artifacts()
    require('"join="' in script(), "merged a small return tree")
    require(trial.build("repeat", app, PEL_NO_SEARCH="1") == first, "inconsistent warm build")
    joins = {"PEL_JOIN": "all"}
    trial.build("joined", app, **joins)
    combined = artifacts()
    require('"join="' not in script() and '"join=' in script() and combined[:2] == separate[:2]
            and combined[2] != separate[2], "the alternate join plan did not exercise a distinct proof")
    proof = replay(s, app, ["s"], env=dict(joins, PEL_CACHE=trial.env["PEL_CACHE"]))
    require(artifacts() == combined, "delivery changed the selected proof")
    require(trial.build("restore", app, PEL_NO_SEARCH="1") == first and artifacts() == separate,
            "failed to restore separate paths from cache")
    for step in ("repeat", "restore"):
        row = trial.rows[step]
        require(row["prover_processes"] == 0 and row["proofs"]["rate"] == 1 and row["bodies"]["rate"] == 1,
                "unexpected search in " + step)
    require(trial.rows["joined"]["bodies"]["searched"] == ["main"], "incorrect join invalidation")
    return dict(separate=separate, combined=combined, replay=proof)


def owners(s):
    errors = owner_errors(s)
    restored = owner_restore(s)
    valid, proofs = owner_proofs(s)
    joins = owner_joins(s)
    exports = ["push", "enqueue", "recycle", "refill", "prefix"]
    app, kit, policy, result, _, _ = dual_kit(s, "owned", "owned", exports, exports,
                                             {"push": 0, "enqueue": 0, "recycle": 0, "refill": 0}, max_stack=192)
    changed_loop(s, kit, policy, "owned_recycle.pack", lambda data: data.index(b"\x0f\x83") + 2, "wide branch")
    result.update(c_cases=14 * 17 ** 3, refill_cases=14 * 17 ** 4, rust_cases=65536, valid=valid, proofs=proofs, rejected=errors,
                  restored=restored, joins=joins, rejected_translations=dual_translations(s, app, len(exports)))
    return result


def layout_errors(s):
    library = s.share / "examples/recordlib"
    def source(name):
        return (library / (name + ".pel")).read_text().replace("fn " + name + "(", "fn main(")
    defs = (library / "storage.peli").read_text()
    get = source("read_sample")
    put = source("write_sample")
    cases = {
        "align": (get.replace("at % Reading::align() == 0, ", ""), "alignment of Reading.samples"),
        "bounds": (get.replace("at + Reading::size()", "at + 22"), "record bounds of Reading.samples"),
        "index": (get.replace("index <", "index <="), "array bounds of Reading.samples"),
        "limit": (put.replace("value < 65536", "value <= 65536"), "value range of Reading.samples"),
        "field": (get.replace("samples", "other"), "no field Reading.other"),
        "missing_index": (get.replace("at, samples, index", "at, samples"), "needs an index"),
        "receiver": (get.replace("&[u8]", "&[u64]"), "layout needs a byte slice"),
        "immutable": (put.replace("&mut", "&"), "cannot write a layout through read-only"),
        "statement": (get.replace("return Reading::read", "Reading::read"), "layout expression has no effect"),
        "spec": (put.replace("Reading::write(bytes", "let b = Reading::updated(bytes"),
                 "updated is a specification expression"),
        "moving": (get.replace("bytes, at, samples", "bytes, bytes[0] as usize, samples"),
                   "the offset of a layout access must be a scalar"),
        "unstable": (get.replace("samples, index)", "samples, bytes[0] as usize)"),
                     "a field index must be a scalar"),
        "borrow": (get.replace("return Reading::read(bytes, at", "let part = &bytes[at..at+22]; return Reading::read(part, 0"),
                   "record bounds of Reading.samples"),
        "duplicate": ("layout Reading { x: u8 }\n" + get, "incompatible declarations of layout Reading"),
    }
    for label, (code, reason) in cases.items():
        app = project(s, "error_" + label, code, {"storage.peli": defs}, dual=False)
        build(s, app, reject=reason)
    return list(cases)


def layout_loop(s):
    library = s.share / "examples/recordlib"
    original = (library / "storage.peli").read_text()
    source = (library / "read_count.pel").read_text().replace("fn read_count(", "fn main(")
    app = project(s, "wire", source, {"storage.peli": original})
    defs = app / "storage.peli"
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", app, app / "build"]
    trial = s.measurements("layouts")
    stamp = (library / "read_stamp.pel").read_text().replace("fn read_stamp(", "fn main(")
    wide = project(s, "wide", stamp, {"storage.peli": original})
    trial.build("wide", wide)
    first = trial.build("record", app)
    s.run(*checker, name="read frame contract")
    require(trial.build("repeat", app, PEL_NO_SEARCH="1") == first, "repeated layout changed the output")
    defs.write_text(original.replace("sequence: u16le", "sequence: u16be"))
    require(trial.build("unread", app, PEL_NO_SEARCH="1") == first, "unread field order changed the proof")
    defs.write_text(original.replace("count: u32be", "count: u32le"))
    s.run(*checker, name="stale endian contract", reject="differences")
    changed = trial.build("endian", app)
    require(all(value != changed["code"][cpu] for cpu, value in first["code"].items())
            and trial.rows["endian"]["bodies"]["searched"] == ["main"], "endian change failed to invalidate the body")
    s.run(*checker, name="changed frame contract")
    defs.write_text(original.replace("sequence: u16le", "sequence: u64"))
    s.run(*checker, name="stale size contract", reject="differences")
    larger = trial.build("trailing", app)
    require(larger["code"] == first["code"] and larger["proof_sha256"]["main_body"] != first["proof_sha256"]["main_body"],
            "trailing field change should affect only the proof")
    s.run(*checker, name="changed record bounds")
    (app / "main.pel").write_text(source.replace("at + Frame::size()", "at + 7"))
    trial.build("invalid", app, reject="record bounds of Frame.count")
    require(not (app / "build/main_body.holproof").exists(), "stale record proof on error")
    defs.write_text(original)
    (app / "main.pel").write_text(source)
    require(trial.build("restore", app, PEL_NO_SEARCH="1") == first, "failed to restore the original record proof")
    for step in ("repeat", "unread", "restore"):
        row = trial.rows[step]
        require(row["prover_processes"] == 0 and row["proofs"]["rate"] == 1 and row["bodies"]["rate"] == 1,
                "unexpected search in " + step)
    s.run(*checker, name="restored frame contract")
    proof = replay(s, app, env={"PEL_CACHE": trial.env["PEL_CACHE"]})
    return dict(original=first["code"], changed=changed["code"], replay=proof)


def layout_manifest(s):
    source = s.share / "examples/recordlib/storage.peli"
    compare = runpy.run_path(str(s.share / "hol/roundtrip.py"))["layout_manifest"]

    def validate(path):
        got = json.loads(s.run(s.pel, "layout", path, "--json"))
        require(got == compare(path.read_text()) and got["layouts"], "layout metadata and independent offsets differ")
        return got["layouts"]

    records = validate(source)
    sizes = [(r["name"], r["size"], r["align"], [f["offset"] for f in r["fields"]]) for r in records]
    require(sizes == [("Frame", 7, 1, [0, 1, 5]), ("Reading", 32, 16, [0, 2, 4, 8, 16])], "layout changed")
    path = s.work / "layout.peli"
    variants = ["const N: usize = 2 + 1;"]
    for i, types in enumerate(itertools.permutations(["u16be", "u8", "usize", "u32le"])):
        a, b, c, d = types
        fields = f"{{ a: {a}, b: [{b}; N], c: {c}, d: {d} }}"
        for name in (f"Plain{i}", f"packed Packed{i}", f"Aligned{i} align(32)"):
            variants.append(f"layout {name} {fields}")
    variants.append("layout Derived { b: [u8; Plain0::size() + Aligned0::width(b)] }")
    variants.append("layout Limit { b: [u8; 18446744073709551615] }")
    path.write_text("\n".join(variants))
    tested = len(validate(path))
    invalid = {
        "layout A { x: u8, x: u16 }": "duplicate field",
        "layout A { x: u128 }": "unsupported field type",
        "layout A { x: [u64; 0] }": "positive constant",
        "layout A align(3) { x: u8 }": "power of two",
        "layout A align(4) { x: u64 }": "at least 8-byte alignment",
        "layout packed A align(8) { x: u64 }": "unpacked layout",
        "layout A { x: [u64; 2305843009213693952] }": "exceeds the address space",
        "layout A { x: [u8; 18446744073709551615], y: u8 }": "exceeds the address space",
        "layout A align(8) { x: [u8; 18446744073709551615] }": "including padding",
        "layout A { x: u8 } layout A { x: u8 }": "duplicate layout",
    }
    for bad, reason in invalid.items():
        path.write_text(bad)
        s.run(s.pel, "layout", path, "--json", reject=reason, name="invalid layout declaration")
    return dict(records=records, compared=tested, rejected=len(invalid))


def layout_programs(s):
    cases = {
        "order": """
            layout packed Word { hi: u16be, lo: u16le }
            pub fn main(b: &mut [u8]) -> (r: usize)
                requires Word::size() <= b.len()
                ensures r == 1, b == Word::updated(old(b), 0, lo, Word::read(old(b), 0, hi))
            {
                Word::write(b, 0, lo, Word::read(b, 0, hi));
                return 1;
            }
        """,
        "overlap": """
            layout packed BE { value: u16be }
            layout packed LE { value: u16le }
            
            pub fn main(b: &mut [u8]) -> (r: usize)
                requires BE::size() <= b.len()
                ensures r == 1, b == BE::updated(old(b), 0, value, LE::read(old(b), 0, value))
            {
                BE::write(b, 0, value, LE::read(b, 0, value));
                return 1;
            }
        """,
        "owner": """
            layout Row { x: u8, y: u16 }
            pub fn main(b: &mut [u8], v: usize) -> (r: usize)
                requires v < 65536
                ensures
                    Row::size() <= b.len() ==> r == 1 && b == Row::updated(old(b), 0, y, v),
                    b.len() < Row::size() ==> r == 0 && b == old(b)
            {
                with p = b.alloc(Row::size()) {
                    let q = move p;
                    Row::write(q, 0, y, v);
                    b.free(q);
                    return 1;
                } else { return 0; }
            }
        """,
        "two": """
            layout Pair { x: u8, y: u8 }
            pub fn main(b: &mut [u8], x: usize, y: usize) -> (r: usize)
                requires Pair::size() <= b.len(), x < 256, y < 256
                ensures
                    r == 1, b == Pair::updated(Pair::updated(old(b), 0, x, x), 0, y, y)
            {
                Pair::write(b, 0, x, x);
                Pair::write(b, 0, y, y);
                return 1;
            }
        """,
        "choice": """
            layout packed Word { high: u16be, low: u16le }
            pub fn main(b: &[u8], i: usize) -> (r: usize)
                requires i + Word::size() <= b.len()
                ensures
                    i == 0 ==> r == Word::read(b, i, high),
                    i > 0 ==> r == Word::read(b, i, low)
            {
                if i == 0 { return Word::read(b, i, high); }
                return Word::read(b, i, low);
            }
        """,
    }
    apps, proofs = [], {}
    for name, source in cases.items():
        app = project(s, "layout_" + name, source)
        apps.append(app)
        build(s, app)
        if name in ("overlap", "owner", "choice"):
            proofs[name] = replay(s, app, ["b"] if "mut " in source else [])
    return apps, proofs


def layouts(s):
    metadata = layout_manifest(s)
    invalid = layout_errors(s)
    apps, proofs = layout_programs(s)
    edits = layout_loop(s)
    exports = ["read_stamp", "write_stamp", "read_sample", "write_sample", "read_count", "write_count"]
    writes = [f for f in exports if f.startswith("write_")]
    app, kit, policy, result, _, _ = dual_kit(s, "recordlib", "records", exports, writes, dict.fromkeys(exports, 0))
    count = dual_translations(s, app, len(exports), *apps)
    interface = app / "storage.peli"
    interface.write_text(interface.read_text().replace("count: u32be", "count: u32le"))
    out = s.work / "incompatible"
    s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", out, "--jobs", "4", "--json",
          reject="contract differs from policy", name="invalid endian policy")
    require(not out.exists(), "incompatible layout was published")
    result.update(c_cases=65536, rust_cases=65536, metadata=metadata, rejected=invalid, edits=edits,
                  valid=len(apps), proofs=proofs, rejected_translations=count)
    return result


def read_cases(frame, stats, pair, tally, copy, cat, up, count, lines, head, pump, errio):
    cases = []

    def first(data):
        at = -1
        for _ in range(10):
            at = data.find(b"\n", at + 1)
            if at < 0:
                return data
        return data[:at + 1]

    for size in (0, 1, 2, 4095, 4096, 4097, 8192, 300001):
        data = bytes(10 if (5 * i + size) % 7 < 2 else 97 + (i + size) % 26 for i in range(size))
        cases.append((f"head-{size}", head, data, first(data), False))
    for step in (1, 409, 410, 1000, 4096, 30000):
        data = bytes(10 if i % step == step - 1 else 97 + i % 26 for i in range(300001))
        cases.append((f"head-step-{step}", head, data, first(data), False))
    cases.append(("head-text", head, b"one\ntwo\n\nlast", b"one\ntwo\n\nlast", False))
    cases.append(("head-ten", head, b"a\n" * 10, b"a\n" * 10, False))
    cases.append(("head-eleven", head, b"a\n" * 11 + b"b", b"a\n" * 10, False))
    cases.append(("head-output", head, b"a\n", b"", ("status", "write-error", 1)))
    for size in (0, 1, 2, 4095, 4096, 4097, 8192, 300001):
        data = bytes(10 if (5 * i + size) % 7 < 2 else 97 + (i + size) % 26 for i in range(size))
        cases.append((f"linecount-{size}", lines, data, b"%d\n" % data.count(b"\n"), False))
    cases.append(("linecount-text", lines, b"one\ntwo\n\nlast", b"3\n", False))
    for size in (0, 1, 9, 10, 4095, 4096, 4097, 300001):
        data = bytes((7 * i + size) % 256 for i in range(size))
        cases.append((f"wcio-{size}", count, data, b"%d\n" % size, False))
    for size in (0, 1, 4095, 4096, 4097, 300001):
        data = bytes((13 * i + size) % 256 for i in range(size))
        cases.append((f"upio-{size}", up, data, bytes(c - 32 if 97 <= c <= 122 else c for c in data), False))
    cases.append(("upio-text", up, b"Pel reads, maps and writes.\n", b"PEL READS, MAPS AND WRITES.\n", False))
    for size in (0, 1, 4095, 4096, 4097, 262144, 300001):
        data = bytes((11 * i + size) % 251 for i in range(size))
        cases.append((f"catio-{size}", cat, data, data, False))
    cases.append(("catio-open", cat, b"abc", b"abc", "would-block"))
    for size in (0, 1, 4095, 4096, 4097, 262144, 300001):
        data = bytes((17 * i + size) % 253 for i in range(size))
        cases.append((f"pump-{size}", pump, data, data, False))
    cases.append(("pump-open", pump, b"abc", b"abc", "would-block"))
    cases.append(("pump-fault", pump, b"", b"", "handled-error"))
    cases.append(("pump-output", pump, b"a", b"", ("status", "write-error", 1)))
    for size in (0, 1, 4096, 4097, 300001):
        data = bytes((19 * i + size) % 249 for i in range(size))
        cases.append((f"errio-{size}", errio, data, data, ("stderr", False, b"")))
    cases.append(("errio-open", errio, b"abc", b"abc", ("stderr", "would-block", b"")))
    cases.append(("errio-fault", errio, b"", b"", ("stderr", "handled-error", b"")))
    cases.append(("errio-output", errio, b"a", b"", ("stderr", ("status", "write-error", 1), b"e!\n")))
    cases.append(("catio-fault", cat, b"", b"", "handled-error"))
    for size in (0, 1, 2, 255, 256, 4095, 4096):
        data = bytes((7 * i + size) % 256 for i in range(size))
        cases.append((f"copyio-{size}", copy, data, data, False))
    cases.append(("copyio-open", copy, b"abc", b"abc", "would-block"))
    cases.append(("copyio-fault", copy, b"", b"", "handled-error"))
    for size in range(18):
        data = bytes((255 - i * 17) % 256 for i in range(size))
        cases.append((f"readframe-{size}", frame, data, bytes([min(8, size)]) + data[:8], False))
        cases.append((f"readstats-{size}", stats, data, bytes([2, min(2, size)]), False))
        cases.append((f"readpair-{size}", pair, data, bytes([2 if size >= 2 else 0]), False))
    for a, b in itertools.product((0, 10, 127, 128, 254, 255), repeat=2):
        cases.append((f"readpair-{a}-{b}", pair, bytes([a, b]), bytes([1 if a == b else 2]), False))
    for tag, source, mode, response, counters in [
            ("eof", b"", False, b"\0", b"\2\0"),
            ("short", b"abc", "would-block", b"\3abc", b"\2\2"),
            ("partial", b"\0", "would-block", b"\1\0", b"\1\1"),
            ("wait", b"", "would-block", b"\xff", b"\0\0"),
            ("fault", b"", "handled-error", b"\xff", b"\0\0"),
            ("output", b"a", "write-error", b"", b"")]:
        cases.append(("readframe-" + tag, frame, source, response, mode))
        cases.append(("readstats-" + tag, stats, source, counters, mode))
        outcome = {"wait": b"\xff", "fault": b"\xff", "output": b"", "short": b"\2"}.get(tag, b"\0")
        cases.append(("readpair-" + tag, pair, source, outcome, mode))
    for n in range(256):
        length = (37 * n + 5) % 256
        data = bytes([n]) + bytes(range(length))
        copied = min(n, length)
        cases.append((f"readtally-eof-{n}", tally, data, bytes([n, copied]), False))
        cases.append((f"readtally-open-{n}", tally, data, bytes([copied, copied]), "would-block"))
    for tag, data, expected, mode in [
            ("eof", b"", b"\0\0", False),
            ("short", b"\xff", b"\xff\0", False),
            ("partial", b"\x04xy", b"\2\2", "would-block"),
            ("wait", b"", b"\xff\0", "would-block"),
            ("fault", b"", b"\xff\0", "handled-error"),
            ("output", b"\1a", b"", "write-error"),
            ("full", b"\xff" + bytes(range(255)), b"\xff\xff", False)]:
        cases.append(("readtally-" + tag, tally, data, expected, mode))
    return cases


def translations(s, app):
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", app, app / "build"]
    same = s.run(*checker, name="contract " + app.name).decode()
    changes = s.run(*checker, "--attack", name="change contract " + app.name).decode()
    require("0 differences" in same and "0 not caught" in changes, "translation checks failed for " + app.name)
    return int(changes.strip().splitlines()[-1].split(": ")[1].split()[0])


def entry_checks(s, project, bundle, policy, model, *, region=False, atomic=False, command_target=False):
    build = project / "build"
    if atomic:
        shape, image, unit, stem = "atomic", "atomic.arm64", "atomicentry", "atomic"
        required, imported = "atomic_machine_code", "program_machine_code"
    elif region:
        shape, image, unit, stem = "region", "region.arm64", "regionentry", "region"
        required, imported = "region_machine_code", "program_machine_code"
    else:
        shape = "command" if command_target else "stream"
        image, unit, stem = shape + ".elf", "traces", "linux"
        required, imported = "program_traces", "program_contract"
    uses = [token for f in (build / f"{unit}.uses").read_text().splitlines() for token in ("--use", f)]
    src = s.work / "partial.thy"
    export = s.work / "partial.holproof"
    produced = s.work / "unproved.bin"
    prefix, sep, _ = (build / f"{unit}.thy").read_text().partition("theorem " + required + ":")
    require(sep and stem + "_made" in prefix, "entry check needs the actual linked bytes")
    src.write_text(prefix)
    command = [s.bin / "pel-prover", *uses, "--save", s.work / "partial.lib", src]
    extract = ["--bytes", stem + "_machine", produced, "--export", export]
    local = [required, imported]
    if command_target:
        local.append("program_status")
    for wanted in local:
        s.run(*command, "--require", wanted, *extract, name="missing entry " + wanted,
              reject="missing local theorem " + wanted)
        require(not produced.exists() and not export.exists(), "an absent local theorem produced bytes or a proof")
    original = (build / f"{unit}.holproof").read_bytes()
    rejected = []

    def variant(label, proof, at, target):
        altered = s.work / ("changed-" + label + ".pack")
        changed = 0
        with zipfile.ZipFile(bundle) as before, zipfile.ZipFile(altered, "w") as after:
            for entry in before.infolist():
                body = before.read(entry)
                if entry.filename == image:
                    if at is not None:
                        body = body[:at] + bytes([body[at] ^ 1]) + body[at + 1:]
                        changed += 1
                    if target:
                        entry.filename = target
                        changed += 1
                elif proof is not None and body == original:
                    body = proof
                    changed += 1
                after.writestr(entry, body, compresslevel=1)
        require(changed == 1, "incorrect delivery mutation " + label)
        return altered

    def refuse(label, reason, *, proof=None, at=None, target=None, approval=policy):
        require(sum((proof is not None, at is not None, target is not None, approval != policy)) == 1,
                "expected one delivery change for " + label)
        altered = bundle if approval != policy else variant(label, proof, at, target)
        out = s.work / ("rejected-" + label)
        flags = ["--symbol", "pel_probe", "--object", out] if region or atomic else ["--extract", out]
        s.run(s.verifier, altered, "--policy", approval, "--model", model, *flags,
              reject=reason, name=f"reject {shape} {label}", env={"PATH": "/no-tools"})
        require(not out.exists(), f"rejected {shape} produced an output")
        if altered != bundle:
            altered.unlink()
        rejected.append(label)

    s.run(*command, *extract)
    require(produced.read_bytes() == (build / f"{stem}.bin").read_bytes(), "changed partial image")
    refuse("missing", "missing checked theorem " + required, proof=export.read_bytes())
    bound = json.loads(policy.read_bytes())["stack_bytes"]
    src.write_text(prefix + f"theorem {required}: !R W r. stack R W r {bound} ==> stack R W r {bound}\n"
                   "proof intro; assumption qed\n")
    s.run(*command, "--require", required, *extract)
    refuse("unrelated", f"unexpected {shape} entry point", proof=export.read_bytes())
    if command_target:
        traces, sep, _ = (build / "traces.thy").read_text().partition("theorem program_status:")
        require(sep and "theorem program_traces:" in traces, "expected local trace and status theorems")
        src.write_text(traces)
        s.run(*command, "--require", required, *extract)
        refuse("status-absent", "missing checked theorem program_status", proof=export.read_bytes())
        src.write_text(traces + f"theorem program_status: !R W r. stack R W r {bound} ==> stack R W r {bound}\n"
                       "proof intro; assumption qed\n")
        s.run(*command, "--require", "program_status", *extract)
        refuse("status-unrelated", "unexpected command status theorem", proof=export.read_bytes())
    if region or atomic:
        offsets = [("load", 0), ("compare", 72), ("retry", 80), ("body", 92)] if atomic else [
            ("start", 0), ("allocator", 156), ("body", 276)]
        for label, offset in offsets:
            refuse(label, "differs from proved machine code", at=offset)
    else:
        refuse("header", "ELF header", at=162)
        if command_target:
            refuse("argv", "ELF code", at=256)
        start = 256 + (100 if command_target else 0)
        refuse("start", "ELF code", at=start)
        refuse("body", "ELF code", at=start + 140)
    refuse("target", "bundle target differs", target="program.elf")
    if shape == "stream":
        data = policy.read_text()
        label = '"format": "pel-linux-arm64-stream-2"'
        require(data.count(label) == 1, "expected a stream v2 policy")
        for key, target, reason in (("v1", "stream-1", "stream v1 policy"),
                                    ("command", "command-1", "bundle target differs")):
            other = s.work / ("unexpected-stream-" + key + ".policy")
            other.write_text(data.replace(label, f'"format": "pel-linux-arm64-{target}"'))
            refuse("stream-" + key, reason, approval=other)
    fields = [("model", "machine model"), ("contract", "contract"), (required, required)]
    if command_target:
        fields.append(("program_status", "program_status"))
    for field, message in fields:
        data = policy.read_text()
        spec = json.loads(data)
        key = spec["theorem_sha256"][field] if field in spec["theorem_sha256"] else spec[field + "_sha256"]
        alternate = s.work / ("unexpected-" + field + ".policy")
        alternate.write_text(data.replace(key, "0" * 64))
        refuse(field, message + " differs from policy", approval=alternate)
    return rejected


def stream_loop(s):
    trial = s.measurements("stream")
    frame = s.example("readframe", "measure-frame")
    stats = s.example("readstats", "measure-stats")
    source = frame / "main.pel"
    text = source.read_text()
    first = trial.build("frame", frame, shape="stream")
    if not s.reference:
        require(not list((trial.work / "cache").glob("model-*/reflect.lib")), "unused reflection theory for reader")
    require(trial.build("repeat", frame, shape="stream", PEL_NO_SEARCH="1") == first, "repeated stream changed")
    source.write_text(text.replace("let input = stdin();", "let owner = stdin();\n    let input = move owner;"))
    require(trial.build("move", frame, shape="stream", PEL_NO_SEARCH="1") == first, "reader move changed output")
    source.write_text(text.replace("r == read.len() + 1,", "r == read.len() + 1, r <= 9,"))
    contract = trial.build("contract", frame, shape="stream")
    require(contract["code"] == first["code"] and trial.rows["contract"]["bodies"]["searched"] == ["main"]
            and contract["proof_sha256"]["main_body"] != first["proof_sha256"]["main_body"]
            and contract["proof_sha256"]["stdin_read_body"] == first["proof_sha256"]["stdin_read_body"],
            "stream contract change did not invalidate just the affected body")
    source.write_text(text.replace("if read.count() == 0", "if read.len() == 0"))
    trial.build("observation", frame, shape="stream", reject="postcondition does not follow")
    require(not (frame / "build/main_body.holproof").exists(), "stale proof after changing the read observation")
    source.write_text(text.replace("out[0] = 255;", "out[0] = 0;"))
    trial.build("invalid", frame, shape="stream", reject="postcondition does not follow")
    require(not (frame / "build/main_body.holproof").exists(), "invalid read left a stale proof")
    source.write_text(text)
    require(trial.build("restore", frame, shape="stream", PEL_NO_SEARCH="1") == first, "read restoration changed output")
    source.write_text(text.replace("<= 8", "<= 7").replace("most 8 bytes", "most 7 bytes")
                      .replace("1..9", "1..8").replace("> 8", "> 7"))
    different = trial.build("request", frame, shape="stream")
    require(different["code"] != first["code"] and trial.rows["request"]["bodies"]["searched"] == ["main"]
            and different["proof_sha256"]["stdin_read_body"] == first["proof_sha256"]["stdin_read_body"],
            "read size edit did not reuse the checked operation")
    second = trial.build("stats", stats, shape="stream")
    require(second["proof_sha256"]["stdin_read_body"] == first["proof_sha256"]["stdin_read_body"]
            and trial.rows["stats"]["bodies"]["searched"] == ["main"], "second reader did not share the operation")
    trial.replay("replay", stats)
    return dict(original=first["code"], changed=different["code"], stats=second["code"],
                reader=first["proof_sha256"]["stdin_read_body"], replay=trial.rows["replay"]["replay"])


def reader_errors(s):
    source = (s.share / "examples/readstats/main.pel").read_text()
    wrong = {
        "moved": ("let reader = stdin();", "let reader = stdin(); let other = move reader;", "was moved"),
        "closed": ("let b =", "reader.close(); let b =", "was closed"),
        "twice": ("reader.close();", "reader.close(); reader.close();", "was closed"),
        "copy": ("let a =", "let r2 = reader; let a =", "can only be"),
        "alias": ("let a =", "let r2 = stdin(); let a =", "already open"),
        "branch": ("let a =", "if out.len() > 0 { reader.close(); } let a =", "inconsistent ownership"),
        "buffer": ("let b = reader.", "let b = out.", "not an open reader"),
        "eof": ("if a <= 1", "if a > 0 && a <= 1", "postcondition does not follow"),
    }
    for name, (old, new, why) in wrong.items():
        app = s.example("readstats", "invalid-" + name)
        require(source.count(old) == 1, "missing stream edit " + name)
        (app / "main.pel").write_text(source.replace(old, new))
        build(s, app, reject=why)
    app = s.example("readstats", "invalid-shadow")
    (app / "stdin_read.pel").write_text((s.share / "lib/stdin_read.pel").read_text())
    build(s, app, reject="cannot replace the standard reader")
    app = s.example("readframe", "invalid-signature")
    (app / "main.pel").write_text((app / "main.pel").read_text().replace("main(out:", "main(s: &[u8], out:"))
    build(s, app, reject="the stream target needs")
    loop_edits = {
        "attempts": ("reads at most limit times", "reads at most 0 times", "does not keep the invariants"),
        "bytes": ("at most limit bytes", "at most 0 bytes", "postcondition does not follow"),
        "counter": ("read.count() == successes", "read.count() == bytes", "postcondition does not follow"),
        "loop_close": ("let n = src.read", "src.close(); let n = src.read", "was closed"),
    }
    for name, (old, new, why) in loop_edits.items():
        app = s.example("readtally", "invalid-" + name)
        operation = app / "tally.pel"
        body = operation.read_text()
        require(body.count(old) == 1, "missing read loop edit " + name)
        operation.write_text(body.replace(old, new))
        build(s, app, reject=why)
        require(not (app / "build/tally_body.holproof").is_file(), "stale proof after " + name)
    app = s.example("pump", "invalid-discard-output")
    main = app / "main.pel"
    source = main.read_text()
    claim = "r == 0 ==> write == read"
    require(source.count(claim) == 1, "missing successful stream copy contract")
    main.write_text(source.replace(claim, "r == 0 ==> write == []"))
    build(s, app, reject="the postcondition does not follow at the return")
    require(not (app / "build/main_body.holproof").is_file(), "stale proof for discarded output")
    return [*wrong, "shadow", "signature", *loop_edits, "discard_output"]


def observation_changes(s, app):
    probe = s.work / "changed-observations"
    probe.mkdir()
    for src in (app / "build").glob("*.thy"):
        (probe / src.name).write_bytes(src.read_bytes())
    path = probe / "tally_face.thy"
    text = path.read_text()
    read = "rd_ok (v_limit) (v_limit) t t1;"
    edits = {
        "order": (" (s_read:seq) (n_read:num) =", " (n_read:num) (s_read:seq) =", "read observations differ"),
        "count": (" (n_read:num) =", " =", "read observations differ"),
        "events": (read, "rd_ok (255) (v_limit) t t1;", "times bound differs"),
        "size": (read, "rd_ok (v_limit) (0) t t1;", "bytes bound differs"),
        "direction": (read, "rd_ok (v_limit) (v_limit) t1 t;", "expected a bound on the added read events"),
    }
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", app, probe]
    s.run(*checker, name="original read observations")
    for name, (old, new, why) in edits.items():
        require(text.count(old) == 1, "missing read declaration for " + name)
        path.write_text(text.replace(old, new))
        s.run(*checker, reject=why, name="read observations " + name)
    return list(edits)


STREAMS = {
    "frame": ("readframe", "partial"),
    "stats": ("readstats", "partial"),
    "pair": ("readpair", "partial"),
    "tally": ("readtally", "partial"),
    "copy": ("copyio", "4096"),
    "cat": ("catio", "4096"),
    "up": ("upio", "4096"),
    "count": ("wcio", "4096"),
    "lines": ("linecount", "4096"),
    "head": ("head", "4096"),
    "pump": ("pump", "4096"),
    "errio": ("errio", "4096"),
}


def stream_cases(images):
    cases = read_cases(*(images[key] for key in STREAMS))
    labels = {label: image for label, image, *_ in cases}
    require(len(labels) == len(cases), "duplicate stream test")
    for key, (name, sample) in STREAMS.items():
        require(labels.get(f"{name}-{sample}") == images[key], "missing stream producer sample for " + name)
    return cases


def readers(s):
    model = None
    images, bundles, policies, receipts, projects = {}, {}, {}, {}, {}
    for key, (name, sample) in STREAMS.items():
        image, bundle, policy, shared, receipt = executable_delivery(
            s, name, False, stream=f"{name}-{sample}", shared=model)
        require(model is None or shared == model, "stream models differ")
        model = shared
        images[key], bundles[key], policies[key] = image, bundle, policy
        receipts[key], projects[key] = receipt, s.example(name)
    require(len({r["elf_sha256"] for r in receipts.values()}) == len(STREAMS), "expected distinct stream images")
    for src, dst in (("stats", "frame"), ("frame", "stats")):
        s.run(s.verifier, bundles[src], "--policy", policies[dst], "--model", model, reject="contract differs from policy")
    cases = stream_cases(images)
    s.guests.extend(cases)
    entries = entry_checks(s, projects["frame"], bundles["frame"], policies["frame"], model)
    checked = []
    for app in projects.values():
        checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", app, app / "build"]
        same = s.run(*checker, name="read contract " + app.name).decode()
        changes = s.run(*checker, "--attack", name="change read contract " + app.name).decode()
        require("0 differences" in same and "0 not caught" in changes, "stream translation checks failed")
        checked.append(int(changes.strip().splitlines()[-1].split(": ")[1].split()[0]))
    cross = s.work / "stream-replay"
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", "2", "--log", cross, *(app / "build" for app in projects.values()),
                name="independent stream replay")
    result = log.decode().strip().splitlines()[-1]
    fields = result.replace("checked: ", "").split("; ")
    require(len(fields) == 3 and fields[0].split(" by ")[0] == fields[1].split(" by ")[0]
            and result.endswith("unchecked: 0"), "stream checkers disagree")
    return dict(**receipts, executions=len(cases), independent=result, rejected=reader_errors(s), delivery=entries,
                observations=observation_changes(s, projects["tally"]),
                edits=stream_loop(s), translations=sum(checked))


FEATURES = {"ownership": owner_joins, "layouts": layout_loop, "stream": stream_loop}
PHASES = {"loans": loans, "allocations": allocations, "generics": generics, "owners": owners, "layouts": layouts, "readers": readers}
