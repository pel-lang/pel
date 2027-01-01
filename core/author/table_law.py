import re


def _cell(i, word):
    return f'have cell "load 8 h (p + {i * 8}) = {word}" {{ apply table_cell_{i}; assumption }}'


def _rows(low, high, words, name):
    if high - low == 1:
        word = words[low]
        offset = low * 8
        yield f"""have slot "i = {low}" {{ arith }}
    have offset "{low} * 8 = {offset}" {{ simp }}
    {_cell(low, word)}
    rewrite [slot, offset, cell]; simp [table_point_def, spec_{name}_def]"""
    else:
        mid = (low + high) // 2
        yield f'cases "i < {mid}"'
        for a, b in ((low, mid), (mid, high)):
            yield "{"
            yield from _rows(a, b, words, name)
            yield "}"


def laws(name: str, items: tuple[tuple[int, int], ...], default: int, data: bytes, factor: int, divisor: int) -> str:
    if not isinstance(name, str) or not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", name):
        raise ValueError("expected a specification name")
    if not isinstance(data, bytes) or not 8 <= len(data) <= 2048 or len(data) % 8:
        raise ValueError("expected 8 to 2048 bytes in complete 8-byte cells")
    if any(type(v) is not int or v < 0 for v in (default, factor, divisor)) or not divisor:
        raise ValueError("expected natural parameters and a positive divisor")
    words = [int.from_bytes(data[i:i + 8], "little") for i in range(0, len(data), 8)]
    count = len(words)
    values = {}
    for key, value in items:
        if type(key) is not int or not 0 <= key < 1 << 32 or type(value) is not int or value < 0:
            raise ValueError("expected unsigned 32-bit keys and natural results")
        values.setdefault(key, value)

    def slot(key):
        return key * factor // divisor % count

    tags = {word & 0xffffffff for word in words}
    for key in sorted(values.keys() | tags):
        word = words[slot(key)]
        answer = word >> 32 if (word & 0xffffffff) == key else default
        expected = values.get(key, default)
        if answer != expected:
            raw = key.to_bytes(4, "little")
            detail = f" ({raw!r})" if all(32 <= b < 127 for b in raw) else ""
            raise ValueError(f"table disagrees with specification at key {key}{detail}, expected {expected}, got {answer}")

    def index(key):
        return f"MOD (DIV ({key} * {factor}) {divisor}) {count}"

    load = f"load 8 h (p + ({index('k')} * 8))"
    hit = f"MOD ({load}) 4294967296 = k"
    result = f"DIV ({load}) 4294967296"
    rows = "\n".join(_rows(0, count, words, name))
    misses = []
    for key, value in values.items():
        i = slot(key)
        misses.append(f'cases "k = {key}"')
        if value == default:
            misses.append(f'{{ simp [spec_{name}_def] }}')
            continue
        misses.append(f"""{{
      have key "k = {key}" {{ assumption }}
      have offset "{index(key)} * 8 = {8 * i}" {{ simp }}
      {_cell(i, words[i])}
      unfold_at h2 [key, offset, cell]; simp_at h2
    }}""")
    absent = "\n  ".join(misses)
    return f"""
define table_point (i:num) (w:num) =
  {index("(MOD w 4294967296)")} = i ==> DIV w 4294967296 = spec_{name} (MOD w 4294967296);

theorem table_rows: !h p i. loaded table_payload h p ==> i < {count} ==>
  table_point i (load 8 h (p + i * 8))
proof
  intro
  {rows}
qed

theorem table_miss: !h p k. loaded table_payload h p ==> ~({hit}) ==> spec_{name} k = {default}
proof
  intro
  {absent}
  simp [spec_{name}_def]
qed

theorem table_meaning: !h p k v. loaded table_payload h p ==> k <= 4294967295 ==>
  ({hit} ==> v = {result}) ==> (~({hit}) ==> v = {default}) ==> v = spec_{name} k
proof
  intro
  cases "{hit}"
  {{ have tag "{hit}" {{ assumption }}
    have got "v = {result}" {{ apply h3; assumption }}
    have bound "{index('k')} < {count}" {{ note parts div_mod "DIV (k * {factor}) {divisor}" "{count}"; arith }}
    have point "table_point ({index('k')}) ({load})" {{ apply table_rows; assumption; assumption }}
    simp_at point [table_point_def, tag]
    rewrite [got]; assumption }}
  {{ have got "v = {default}" {{ apply h4; assumption }}
    have other "spec_{name} k = {default}" {{ apply table_miss "h" "p"; assumption; assumption }}
    rewrite [got, other] }}
qed
"""
