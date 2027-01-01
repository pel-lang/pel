_RULES = r"""
theorem table_payload_step: !a b c d e f g z xs h p k l v.
  loaded (Byte a (Byte b (Byte c (Byte d (Byte e (Byte f (Byte g (Byte z xs)))))))) h (p + k) ==>
  l = k + 8 ==> v = a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * z)))))) ==>
  load 8 h (p + k) = v /\ loaded xs h (p + l)
proof
  intro; unfold_at h1 [loaded_def, add_assoc]; split
  { rewrite [fan_load]; simp [fan_def, add_assoc] }
  { rewrite [h2]; assumption }
qed

primrec table_payload_valid:
  (table_payload_valid End <=> T) /\
  (!b xs. table_payload_valid (Byte b xs) <=> b < 256 /\ table_payload_valid xs);

theorem table_payload_every: !xs h p. table_payload_valid xs ==> loaded xs h p ==> every xs h p
proof
  apply bytes_induct
  { intro; simp [every_def] }
  { intro; unfold_at h2 [table_payload_valid_def]; unfold_at h3 [loaded_def]
    unfold [every_def]; conjs { assumption } { assumption } { apply h1 >> assumption } }
qed
"""


def _literal(data, tail="End"):
    return "".join(f"Byte {b} (" for b in data) + tail + ")" * len(data)


def _pieces(data):
    n = len(data)
    yield f"""
define table_payload = {_literal(data)};

theorem table_payload_size: extent table_payload = {n}
proof simp [table_payload_def, extent_def] qed

theorem table_payload_ordinary: !h p. loaded table_payload h p ==> p + {n} < WORD ==> ordinary p {n} h
proof
  intro
  have valid "table_payload_valid table_payload" {{ simp [table_payload_def, table_payload_valid_def] }}
  have all "every table_payload h p" {{ apply table_payload_every >> assumption }}
  unfold [ordinary_def]; split {{ assumption }}
  intro; have inside "i < extent table_payload" {{ rewrite [table_payload_size]; assumption }}
  use every_byte "table_payload" "h" "p" "h" "p" "i"; assumption
qed
"""
    count = n // 8
    parts = [f"table_payload_rest_{i}" for i in range(count)] + ["End"]
    for i in reversed(range(count)):
        part = _literal(data[8 * i : 8 * i + 8], parts[i + 1])
        yield f"define {parts[i]} = {part};\n"
    definitions = ", ".join(f"{part}_def" for part in parts[:-1])
    yield f"""
theorem table_payload_origin: table_payload = {parts[0]}
proof rewrite [table_payload_def, {definitions}] qed
"""
    for i in range(count):
        offset = 8 * i
        part = data[offset : offset + 8]
        word = int.from_bytes(part, "little")
        args = " ".join(f'"{b}"' for b in part)
        if i == 0:
            start = "unfold_at h1 [table_payload_origin, table_payload_rest_0_def]; rewrite [add_zero]; assumption"
        else:
            start = f'use table_payload_split_{i - 1} "h" "p"; unfold_at h3 [{parts[i]}_def]; assumption'
        yield f"""
theorem table_payload_split_{i}: !h p. loaded table_payload h p ==>
  load 8 h (p + {offset}) = {word} /\\ loaded {parts[i + 1]} h (p + {offset + 8})
proof
  intro; apply table_payload_step {args}
  {{ {start} }} {{ simp }} {{ simp }}
qed

theorem table_cell_{i}: !h p. loaded table_payload h p ==> load 8 h (p + {offset}) = {word}
proof intro; use table_payload_split_{i} "h" "p"; assumption qed
"""


def laws(data: bytes) -> str:
    if not isinstance(data, bytes) or not 8 <= len(data) <= 2048 or len(data) % 8:
        raise ValueError("expected 8 to 2048 bytes in complete 8-byte cells")
    return _RULES + "".join(_pieces(data))
