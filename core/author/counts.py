import re

from verify import Rejected


def test(from_stack, value, span):
    if (
        type(from_stack) is not bool
        or type(value) is not int
        or not 0 <= value < 1 << 64
    ):
        raise Rejected("expected an unsigned count or stack offset")
    if type(span) is not int or span not in (4, 8, 12, 16):
        raise Rejected("expected one to four instructions for a count")
    if from_stack and (span != 4 or value % 8 or value >= 32768):
        raise Rejected("expected one aligned count load from a scaled stack offset")
    return f"(count_block {'T' if from_stack else 'F'} {value} {span})"


def sequence(from_stack, value, code):
    if from_stack:
        return [f"Ldrx 1 {value}"], "apply count_stack >> assumption"
    word = int.from_bytes(code, "little")
    if len(code) == 4 and word & 0xFF8003FF == 0xB20003E1:
        nb, ir, im = (word >> 22) & 1, (word >> 16) & 63, (word >> 10) & 63
        return (
            [f"Ext (LogI 1 1 1 31 {nb} {ir} {im})"],
            f"""apply count_fill "{nb}" "{ir}" "{im}"
  {{ assumption }}
  {{ simp [amask_def, arep_def, alim_def, WORD_def, aesize_def, arot_def, pow2_num] }}
  {{ arith [WORD_def] }}
  {{ assumption }}""",
        )
    low = value & 65535
    ops = [f"Movz 1 {low}"]
    steps = [
        "unfold [count_operand_def, select_no]",
        f'apply count_start "{low}" "p + 4" "{len(code) - 4}"',
        "{ assumption } { apply wadd_small >> arith } { arith }",
    ]
    for lane in range(1, 4):
        part = (value >> (16 * lane)) & 65535
        if not part:
            continue
        ops.append(f"Ext (Movw 1 3 1 {lane} {part})")
        low += part << (16 * lane)
        offset = 4 * len(ops)
        steps.extend(
            [
                f'apply count_keep "{lane}" "{part}" "{low}" "p + {offset}" "{len(code) - offset}"',
                "{ assumption } { simp [ains_def, afield_def, WORD_def, pow2_num] }",
                "{ apply wadd_small >> arith } { arith }",
            ]
        )
    if len(code) != 4 * len(ops):
        raise Rejected("the count span differs from its constant materialization")
    return ops, "\n  ".join([*steps, "apply count_stop"])


def point(name, from_stack, value, code):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise Rejected("invalid count packet name")
    goal = test(from_stack, value, len(code))
    ops, steps = sequence(from_stack, value, code)
    program = "".join(f"Cons ({op}) (" for op in ops) + "Nil" + ")" * len(ops)
    literal = "".join(f"Byte {b} (" for b in code) + "End" + ")" * len(code)
    memory = "".join(f"if x = {i} then {b} else " for i, b in enumerate(code, 4)) + "0"
    return f"""
define {name} = {literal};

theorem {name}_decoded: !h p.
  aligned p /\\ loaded {name} h p ==> installed ({program}) (fetch h) p
proof
  unfold [{name}_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem {name}_checked: {goal} {name}
proof
  unfold [count_block_def]; conjs
  {{ simp [{name}_def, extent_def] }}
  {{ arith }}
  {{ arith [WORD_def] }}
  {{ arith [WORD_def] }}
  {{ simp }}
  {{ exists "\\x. {memory}"; simp [{name}_def, loaded_def] }}
  intro
  have decoded "installed ({program}) (fetch h) p" {{ apply {name}_decoded >> assumption }}
  simp_at decoded [installed_def, add_assoc]
  {steps}
qed
"""
