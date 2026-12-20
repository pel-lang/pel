from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
H = runpy.run_path(str(ROOT / "hol/heapcheck.py"))
READ = "&[u8]"
WRITE = "&mut [u8]"
SPECS = {
    "tableview_nested": ([READ, "usize"], "", 0),
    "tableview_scratch": (["usize"], "", 128),
    "tableview_select": ([WRITE, "usize", "usize"], "s", 0),
}
CALLS = {k: set() for k in SPECS}
for op, (view, extra) in {"count": (READ, 2), "key": (READ, 1), "swap": (WRITE, 2), "byte": (WRITE, 3)}.items():
    for kind, layout in (("wire", "Wire"), ("item", "Item_Row")):
        symbol = "tableview_" + op + kind
        SPECS[symbol] = ([view] + ["usize"] * extra, "s" if view == WRITE else "", 96)
        CALLS[symbol] = {"record_" + op + "__pel_l" + layout.encode().hex()}
PACKAGES = ("recordspan",)
EDITS = {
    "align": ("nested", "main.pel", "at % 8 == 0, ", "", ("proof", "alignment of Item_Row view")),
    "partial": ("countwire", "record_count.pel", "(end - begin) % T::size() == 0", "end <= s.len()",
                ("proof", "whole records of Wire")),
    "end": ("byteitem", "record_byte.pel", "rows[i..i + 1]", "rows[i..i + 2]", ("proof", "bounds of rows")),
    "tag": ("select", "main.pel", "get(entries, i, number)", "get(entries, i, entry)",
            ("proof", "active tag of OptionWord.entry")),
    "offset": ("bytewire", "record_byte.pel", "offset < T::size()", "offset <= T::size()",
               ("proof", "bounds of bytes")),
    "index": ("keyitem", "record_key.pel", "get(rows, i, key)", "get(rows, i + 1, key)",
              ("proof", "record bounds of Item_Row.key")),
    "overlap": ("swapwire", "record_swap.pel", "let prev =", "s[0] = 0 as u8; let prev =",
                ("proof", "non-overlap of s and the live borrow rows")),
    "order": ("swapitem", "record_swap.pel", "set(rows, i, key, key)", "set(rows, i, key, prev)",
              ("proof", "postcondition")),
    "shared": ("byteitem", "record_byte.pel", "T::view(&mut s", "T::view(&s", ("build", "read-only rows")),
    "identity": ("nested", "main.pel", "Item_Row::get", "Wire::get", ("build", "not a view of Wire")),
    "write": ("swapwire", "record_swap.pel", "T::view(&mut s", "T::view(&s", ("build", "read-only rows")),
    "escape": ("byteitem", "record_byte.pel", "T::bytes(&mut rows[i..i + 1])", "&mut rows[0..1]",
               ("build", "use Item_Row::bytes")),
    "length": ("countitem", "record_count.pel", "return rows.len();", "return rows[0] as usize;",
               ("build", "use Item_Row::bytes")),
    "raw": ("keywire", "record_key.pel", "get(rows, i, key)", "get(s, i, key)", ("build", "not a view of Wire")),
    "padding": ("scratch", "main.pel", "return bytes[4]", "let unused = bytes[3]; return bytes[4]",
                ("build", "initialize all bytes read")),
    "missing": ("scratch", "main.pel", "set(entries, 1, key, x)", "set(entries, 0, key, x)",
                ("build", "initialize all bytes read")),
    "branch": ("scratch", "main.pel", "Item_Row::set(entries, 1, key, x);",
               "if x > 0 { Item_Row::set(entries, 1, key, x); }", ("build", "initialize all bytes read")),
}


def tableview(s):
    return H["exercise"](s, record_project, "tableview", "tableview", PACKAGES, EDITS, (), {"PEL_FAST": "0"})


def release_tableview(root, system, logs):
    return H["validate"](root, system, logs, "tableview", "tableview", PACKAGES, SPECS, CALLS, EDITS, ())
