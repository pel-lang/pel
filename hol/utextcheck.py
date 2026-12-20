from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
READ = H["READ"]
WRITE = H["WRITE"]
BYTE = "&[u8]"
SPECS = {
    "utext_step": ([BYTE, "usize"], "", 192),
    "utext_validated": ([BYTE, "usize", "usize"], "", 288),
    "utext_truncate": ([WRITE, READ, BYTE, "usize"], "v", 416),
    "utext_join": ([WRITE, WRITE, "&mut [u8]", BYTE], "v,tags,data", 880),
}
CALLS = {
    "utext_step": {"text_step", "width"},
    "utext_validated": {"text_validated", "valid", "width"},
}
for width in ("8", "64"):
    suffix = "__pel_u" + width
    SPECS["utext_append" + width] = ([WRITE, WRITE, f"&mut [u{width}]", f"&[u{width}]"], "v,tags,data", 736)
    CALLS["utext_append" + width] = H["CALLS"]["heap_resize" + width] | {
        "copy_from" + suffix, "vec_resize" + suffix, "vec_extend" + suffix,
    }
CALLS["utext_truncate"] = CALLS["utext_validated"] | {"text_truncate", "inspect"}
CALLS["utext_join"] = CALLS["utext_validated"] | CALLS["utext_append8"] | {"text_join"}
EDITS = {
    'ascii': ('step', 'width.pel', 'a <= 127', 'a <= 128', 'width'),
    'surrogate': ('validated', 'width.pel', 'b <= 159', 'b <= 160', 'width'),
    'loop': ('validated', 'valid.pel', 'i = i + n;', 'i = i + 1;', 'valid'),
    'wrongview': ('validated', 'text_validated.pel', 's[at..at + count]);', 's[0..count]);', 'text_validated'),
    'split': ('truncate', 'text_truncate.pel', 'v[3] = count;', 'v[3] = 0;', 'text_truncate'),
    'stale': ('truncate','text_truncate.pel','if live == 0 {', 'if live != 0 {','text_truncate'),
    'offset': ('append64','vec_extend.pel','data, p + n, src.len()', 'data, p, src.len()', 'vec_extend__pel_u64'),
    'length': ('append8','vec_extend.pel','let needed = n + src.len();','let needed = n;', 'vec_extend__pel_u8'),
    'skip': ('join','text_join.pel','if !ok {', 'if ok {', 'text_join'),
    'lemma': ('join','coding.peli','    ensures utf8(t)\n', '    ensures !utf8(t)\n', 'join_chars'),
}
PACKAGES = H["PACKAGES"] + "growth extend utf8 text".split()
VOCAB = H["VOCAB"] + "expand extension rfc3629 rfc3629_lemmas coding strings".split()


def utext(s):
    return H["exercise"](s, record_project, "utext", "textlib", PACKAGES, EDITS,
                         "ascii surrogate offset lemma".split())


def release_utext(root, system, logs):
    return H["validate"](root, system, logs, "utext", "textlib", PACKAGES, SPECS, CALLS, EDITS, VOCAB)
