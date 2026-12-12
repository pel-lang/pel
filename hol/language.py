import json
import sys
import textwrap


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


def build(s, app, *, reject=None, fast=True, profile=False):
    opts = {"PEL_FAST": "1", "PEL_OLD": "0"} if fast else {}
    out = s.run(s.pel, "build", app, env={"PEL_NO_DIAGNOSE": "1", **opts}, reject=reject,
                name="build " + app.name, profile=profile)
    report = app / "build/report.json"
    require(report.is_file() == (reject is None), f"inconsistent build report for {app.name}")
    return out.decode()


def replay(s, app, mutable=()):
    policy = app.with_suffix(".policy")
    pack = app.with_suffix(".pack")
    s.run(s.pel, "approve", app)
    build(s, app)
    s.run(s.pel, "policy", app, "-o", policy)
    s.run(s.pel, "pack", app, "-o", pack)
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
    return dict(valid=list(valid), rejected=list(errors), proofs=proofs, restored=cache)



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


PHASES = {"loans": loans, "allocations": allocations, "generics": generics}
