from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import contract

EARLY = b"""pub fn early(s: &[u8; 2], n: u32) -> usize
    ensures result <= 2, (n as i32) < 2 ==> result == 0, (n as i32) >= 2 && s[0] == 13 && s[1] == 10 ==> result == 2, s[0] != 13 ==> result == 0, s[1] != 10 ==> result == 0
{
    if (n as i32) < 2 { return 0; }
    if s[0] == 13 && s[1] == 10 { return 2; }
    return 0;
}
"""
LESS = b"pub fn less(a: &[i32; 4]) -> bool ensures result == (a[1] < a[2]) { return a[1] < a[2]; }"
COPY = b"""pub fn copy(a: &mut [u32; 4], b: &[u32; 4]) -> usize
    ensures a[0] == b[0], a[1] == b[1], a[2] == b[2], a[3] == b[3]
{
    a[0] = b[0];
    a[1] = b[1];
    a[2] = b[2];
    a[3] = b[3];
    return 0;
}
"""
KEPT = b"pub fn kept(a: &[u64; 2]) -> u64 ensures result == a[0] ^ a[1] { return a[0] ^ a[1]; }"
HALVED = KEPT.replace(b"kept", b"halved").replace(b"u64", b"u32")
EITHER = b"""pub fn either(c: u8) -> bool
    ensures result == true ==> c == 3 || c == 7, result == false ==> c != 3 && c != 7
{
    if c == 3 || c == 7 { return true; }
    return false;
}
"""
SWAP = b"""pub fn swap(f: &mut [u32; 2], g: &mut [u32; 2], b: u32) -> usize
    requires b <= 1
    ensures b == 1 ==> f[0] == old(g[0]) && f[1] == old(g[1]) && g[0] == old(f[0]) && g[1] == old(f[1]),
        b == 0 ==> f[0] == old(f[0]) && f[1] == old(f[1]) && g[0] == old(g[0]) && g[1] == old(g[1])
{
    let a0 = f[0];
    let a1 = f[1];
    if b == 1 {
        f[0] = g[0];
        f[1] = g[1];
        g[0] = a0;
        g[1] = a1;
    }
    return 0;
}
"""
TAKE = b"""pub fn take(f: &mut [u32; 2], g: &[u32; 2], b: u32) -> usize
    requires b <= 1
    ensures b == 1 ==> f[0] == g[0] && f[1] == g[1], b == 0 ==> f[0] == old(f[0]) && f[1] == old(f[1])
{
    if b == 1 {
        f[0] = g[0];
        f[1] = g[1];
    }
    return 0;
}
"""
TRIM = b"""pub fn trim(s: &mut [u8; 32]) -> usize
    ensures s[0] == old(s[0]) - old(s[0]) % 8, s[31] == old(s[31]) % 64 + 64
{
    s[0] = s[0] - s[0] % 8;
    s[31] = s[31] % 64 + 64;
    return 0;
}
"""
SAME = b"pub fn same(a: u8, b: u8) -> bool ensures result == (a == b) { return a == b; }"

FORMS = (
    (EARLY, "7100083f 5400012b 39400008 7100351f 540000c1 39400408 7100291f 54000061 52800040 d65f03c0 d2800000 d65f03c0",
     ((0, 0x71000C3F), (1, 0x5400012A), (1, 0x54000123), (5, 0x39400008), (8, 0x52800060), (10, 0xD2800020))),
    (LESS, "6940a408 eb09011f 9a9fa7e0 d65f03c0",
     ((0, 0x2940A408), (0, 0x69412408), (0, 0x6940A009), (2, 0x9A9FB7E0), (2, 0x9A9F27E0))),
    (COPY, "a8c12428 a8812408 d2800000 d65f03c0",
     ((0, 0xA8C12028), (0, 0x28C12428), (1, 0xA8812009), (1, 0xA9812408), (1, 0xA8012408))),
    (COPY, "28c12428 29402c2a 29002408 29812c0a d2800000 d65f03c0",
     ((0, 0x28C1A428), (1, 0x29412C2A), (1, 0x29402829), (2, 0x29002409), (3, 0x29802C0A), (3, 0x2981280A))),
    (KEPT, "d10083ff f9400008 f9400409 f90007e8 f9000be9 f94007ea f9400beb ca0b0140 910083ff d65f03c0",
     ((0, 0xD10043FF), (3, 0xF9000BE8), (4, 0xF90007E9), (5, 0xF9400BEA), (5, 0xF9400FEA), (6, 0xF9401FEB), (4, 0xB9000FE9), (8, 0x910043FF), (8, 0xD503201F))),
    (HALVED, "d10043ff b9400008 b9400409 b9000be8 b9000fe9 b9400bea b9400feb 4a0b0140 910043ff d65f03c0",
     ((4, 0xB9000BE9), (4, 0xF9000BE9), (5, 0xB9400FEA), (6, 0xF94007EB), (6, 0xB94013EB), (8, 0x9100C3FF))),
    (SWAP, "b9400008 b9400029 4a080129 4b0203ea 0a0a0129 4a080128 b9000008 29402c28 4a090108 b9000028 b9400408 4a080169 0a0a0129 4a080128 b9000408 b9400428 4a090108 b9000428 d65f03c0",
     ((3, 0x4B0203EB), (3, 0x4B0103EA), (4, 0x0A080129), (7, 0x29412C28), (12, 0x0A0B0129), (12, 0x2A0A0129), (16, 0x4A080108), (17, 0xB9000028))),
    (TAKE, "51000448 29402809 0a080129 b940002b 4b0203ec 0a0c016b 2a090169 b9000009 0a080148 b9400429 0a0c0129 2a080128 b9000408 d65f03c0",
     ((0, 0x51000848), (0, 0xD1000448), (2, 0x0A080149), (4, 0x4B0103EC), (6, 0x2A080169), (10, 0x0A080129))),
    (TAKE, "b9400025 51000442 29400c04 4a0400a4 0a020084 4a050084 b9000004 b9400421 4a030023 0a020063 4a010063 b9000403 d65f03c0",
     ((1, 0x51000842), (5, 0x4A040084), (8, 0x4A050023), (9, 0x2A020063), (10, 0x4A050063))),
    (TRIM, "39400008 121d1108 39000008 39407c08 52800809 33001509 39007c09 d65f03c0",
     ((1, 0x121D0D08), (1, 0x121C1108), (4, 0x52801009), (5, 0x33001909), (5, 0x33001109), (6, 0x39007809))),
    (TRIM, "39400001 121d7021 39000001 39407c01 12001821 321a0021 39007c01 d65f03c0",
     ((1, 0x121C7021), (4, 0x12001C21), (5, 0x32190021), (5, 0x321A0421))),
)
NARROW = (
    (EITHER, "", "12001c00 71000c1f 7a471804 1a9f17e0 d65f03c0", ((0, 0x12002000), (0, 0x12001800), (2, 0x7A471800), (2, 0x7A470804))),
    (EITHER, "c: char", "71000c1f 7a471804 1a9f17e0 d65f03c0", ((0, 0xF1000C1F), (1, 0x7A471800), (1, 0xFA471804))),
    (SAME, "", "12001c08 6b21011f 1a9f17e0 d65f03c0", ((0, 0x12001808), (1, 0x6B21211F), (1, 0x6B01011F))),
    (SAME, "a: unsigned char, b: unsigned char", "6b01001f 1a9f17e0 d65f03c0", ((0, 0xEB01001F), (0, 0x6B00001F))),
)


def tool():
    import pel

    return pel


def image(words):
    return b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())


def changed(words, at, word):
    parts = words.split()
    parts[at] = f"{word:08x}"
    return " ".join(parts)


def adopted(session, work, source, words, said="", out=None, apple=False):
    pel, text = tool(), source.decode()
    row = next(iter(contract.functions(text).values()))
    page = None
    if said is not None:
        kinds = dict(part.split(": ") for part in said.split(", ")) if said else {}
        page = Path(work) / "given.peli"
        page.write_text(row.page(kinds))
    code = Path(work) / "given.o"
    code.write_bytes(pel.objects.MACHO if apple else pel.objects.ELF)
    args = SimpleNamespace(file=Path(work) / "given.pel", contract=page, code=code, pages={}, out=out)
    alone = mock.patch.object(pel.objects, "beside", return_value=(None, []))
    with alone, mock.patch.object(pel.objects, "macos", return_value=apple):
        return pel.adopted(args, session, session.choose(source, row.name, ()), row.name, row, image(words))
