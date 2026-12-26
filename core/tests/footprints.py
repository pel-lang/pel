from pathlib import Path

from contract import functions
from unneeded import Source
from verify import Rejected


def caller(case):
    doc = Path(__file__).resolve().parents[2] / "docs/changes.md"
    text = doc.read_text().split("```pel")[1].split("```")[0]
    source = case.session.choose(text.encode(), "move_one")
    api = b"""fn move_one(src: &[u8], dst: &mut [u8], at: usize) -> usize
        requires at < src.len(), at < dst.len()
        ensures result == src[at], dst[at] == result
        changes dst[at];"""
    plain = b"at < dst.len(), forall i in 0..dst.len(): i != at ==> dst[i] == old(dst[i])"
    manual = api.replace(b"\n        changes dst[at]", b", " + plain)
    claims = Source(text)
    case.assertEqual([count["changes"] for _, count in claims.claims()], [1])
    case.assertEqual([claims.told(p) for p in claims.pieces if p.kind == "changes"],
                     ["window.target[at]", "z.window.target[z.range.first]"])
    page = functions(text)["move_one"]
    case.assertIn("changes dst[at]", page.page())
    case.assertEqual(", ".join(page.ensures[-2:]), plain.decode())
    out = case.work / "move"
    checked = case.session.check(source, output=out, interface=api, compact=True)
    for policy in (api, manual, page.page().encode()):
        received = case.session.receive(None, out, interface=policy)
        case.assertEqual(received["Image"], checked["Image"])
    image = (out / "body.bin").read_bytes()
    with case.assertRaisesRegex(Rejected, "differ from the proved image"):
        case.session.receive(None, out, interface=api, image=bytes([image[0] ^ 1]) + image[1:])
    for replacement in (b"0", b"at..at", b"0..dst.len()"):
        policy = api.replace(b"changes dst[at]", b"changes dst[" + replacement + b"]")
        with case.subTest(policy=policy), case.assertRaises(Rejected):
            case.session.receive(None, out, interface=policy)
    for before, after in (
        (b"changes z.window.target[z.range.first]", b""),
        (b"window.target[at] = ", b"window.target[0] = 1; window.target[at] = "),
    ):
        changed = source.replace(before, after)
        case.assertNotEqual(changed, source)
        with case.subTest(before=before), case.assertRaisesRegex(Rejected, "cannot prove postcondition .*old"):
            case.session.check(changed)


def regions(case):
    def source(need, area, body):
        return f"""fn patch(dst: &mut [u8], other: &mut [u32], i: usize, hi: usize) -> usize
            requires {need}
            changes {area}
            ensures result == 0
        {{ {body} return 0; }}""".encode()

    bounds = "i < hi, hi < dst.len(), other.len() > 0"
    valid = [
        (bounds, "dst[i]", "dst[i] = 7; other[0] = 1;"),
        (bounds, "dst[i], other[0]", "dst[i] = 7; other[0] = 1;"),
        (bounds, "dst[i], dst[hi]", "dst[i] = 7; dst[hi] = 1;"),
        (bounds, "dst[i..hi]", "dst[i] = 7;"),
        (bounds, "dst[i..i]", "let before = dst[i]; dst[i] = 7; dst[i] = before;"),
        ("i <= dst.len()", "dst[i..i]", ""),
        ("i + 4 <= dst.len()", "dst[i..i + 4]", "dst.write_u32_le(i, 7);"),
    ]
    for args in valid:
        with case.subTest(args=args):
            case.session.check(source(*args))
    out = case.work / "range"
    src = source(bounds, "dst[i..hi]", "dst[i] = 7;")
    api = src.split(b"{")[0].rstrip() + b";"
    manual = api.replace(b"changes dst[i..hi]", b"")[:-1] + b""",
        i <= hi, hi <= dst.len(),
        forall j in 0..i: dst[j] == old(dst[j]),
        forall j in hi..dst.len(): dst[j] == old(dst[j]);"""
    proved = case.session.check(src, output=out, interface=api, compact=True)
    case.assertEqual(case.session.receive(None, out, interface=manual)["Image"], proved["Image"])
    with case.assertRaises(Rejected):
        case.session.receive(None, out, interface=api.replace(b"i..hi", b"i..i"))
    invalid = [
        (bounds, "dst[i]", "dst[hi] = 7;"),
        (bounds, "dst[i]", "let i = hi; dst[i] = 7;"),
        (bounds, "dst[i..hi]", "dst[hi] = 7;"),
        (bounds, "dst[i..i]", "dst[i] = 7;"),
        (bounds, "dst[hi..i]", ""),
        (bounds, "dst[i], dst[i..hi]", ""),
        (bounds, "dst[dst.len()]", ""),
        (bounds, "dst[0..dst.len() + 1]", ""),
        (bounds, "dst[dst.len() + 1..dst.len() + 1]", ""),
        (bounds, "dst[i], other[0..0]", "other[0] = 1;"),
        ("i + 1 < hi, hi < dst.len()", "dst[i], dst[hi]", "dst[i + 1] = 1;"),
    ]
    for args in invalid:
        with case.subTest(args=args), case.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            case.session.check(source(*args))


def syntax(case):
    sample = """pub fn f(dst: &mut [u8], src: &[u8], flag: bool) -> usize
        changes AREA
    { return 0; }"""
    for name in ("src", "flag", "missing"):
        case.stopped(sample.replace("AREA", f"{name}[0]"), "needs a mutable slice")
    for index in ("result", "src[0]", "old(dst[0])", "flag", "missing", "0..result"):
        case.stopped(sample.replace("AREA", f"dst[{index}]"), "a 'changes' index")
    case.session.check(b"""fn f(changes: &mut [i32], i: usize) -> usize
        requires i < changes.len()
        ensures result == i, changes.len() > i
        changes changes[i]
    { changes[i] = -2; return i; }""")
    text = """pub fn mark(dst: &mut [u16], old: usize, old_20: usize) -> usize
        requires old < old_20, old_20 < dst.len()
        changes dst[old..old_20]
    { dst[old] = 1; return old; }"""
    mark = functions(text)["mark"]
    case.assertEqual(mark.passed[1], ("old", [["old", "u64"]]))
    case.assertEqual(mark.ensures, [
        "old <= old_20", "old_20 <= dst.len()",
        "forall i in 0..old: dst[i] == old(dst[i])",
        "forall i in old_20..dst.len(): dst[i] == old(dst[i])",
    ])
    for clause in mark.ensures:
        case.assertIn(clause, mark.told())
        case.assertIn(clause, mark.header())
    source = case.session.choose(text.encode(), "mark")
    case.session.check(source)
    with case.assertRaisesRegex(Rejected, "cannot prove postcondition .*old"):
        case.session.check(source.replace(b"dst[old] = 1", b"dst[old_20] = 1"))
    fixed = functions("""pub fn fixed(old: &mut [u16; 4]) -> usize
        changes old[1] { old[1] = 2; return 2; }""")["fixed"]
    case.assertEqual(fixed.counts, {"old": 4})
    case.assertEqual(fixed.written, ["old"])
    case.assertIn("old[i] == old(old[i])", fixed.header())
    member = functions("""struct Part { data: &mut [u8], at: usize }
        pub fn set(old: Part) -> usize requires old.at < old.data.len()
        changes old.data[old.at] { old.data[old.at] = 1; return 0; }""")["set"]
    case.assertEqual(member.written, ["old.data"])
    case.assertIn("i != old.at ==> old.data[i] == old(old.data[i])", member.told())
