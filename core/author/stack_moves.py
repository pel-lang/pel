from verify import Rejected


def operation(item, final):
    if not isinstance(item, tuple) or not item:
        raise Rejected("expected a stack instruction and its operands")
    op, *args = item
    if not isinstance(op, str) or any(type(i) is not int or i < 0 for i in args):
        raise Rejected("expected a stack instruction with unsigned operands")
    values = " ".join(map(str, args))
    if op in ("Subsp", "Addsp") and len(args) == 1:
        if args[0] >= 4096 or args[0] % 16:
            raise Rejected(
                "a stack adjustment must preserve 16-byte alignment and fit 12 bits"
            )
        rule = "stack_sub" if op == "Subsp" else "stack_add"
    elif op in ("Ldrx", "Strx") and len(args) == 2:
        d, offset = args
        if d >= 32 or offset % 8 or offset >= 32768:
            raise Rejected("expected a register and an encodable stack word offset")
        load = op == "Ldrx"
        if d == 31:
            rule = "stack_discard" if load else "stack_zero"
            return (
                f"Ext (Ldst 3 {int(load)} 31 31 0 {offset})",
                f"{rule} {offset}",
                f"apply {rule}_step",
            )
        rule = "stack_load" if load else "stack_store"
    elif op in ("Vfmovd", "Vfmovx", "Vinsh", "Vmovh") and len(args) == 2:
        d, n = args
        vector, scalar = (d, n) if op in ("Vfmovd", "Vinsh") else (n, d)
        if vector >= 32 or scalar >= 31:
            raise Rejected("expected a vector register and a general register")
        edit = "stack_" + op.lower()
        return (
            f"Vector ({op} {values})",
            f"stack_modify ({edit} {values})",
            f"apply stack_vector_step {{ intro; rewrite [vgo_def, {edit}_def] }}",
        )
    elif op == "Bl" and len(args) == 1 and final:
        if not 0 < args[0] < 1 << 27 or args[0] % 4:
            raise Rejected("expected an aligned forward call within branch range")
        return f"Ext (Bl {values})", f"stack_call {values}", "apply stack_call_step"
    elif op == "Ret" and not args and final:
        return "Ret", "stack_return", "apply stack_return_step"
    else:
        raise Rejected(
            "expected stack moves with an optional final forward call or return"
        )
    return f"{op} {values}", f"{rule} {values}", f"apply {rule}_step"


def plan(ops):
    if not ops:
        raise Rejected("select at least one stack instruction")
    steps = [operation(item, i + 1 == len(ops)) for i, item in enumerate(ops)]
    terminal = ops[-1][0] in ("Bl", "Ret")
    move = "" if terminal else " stack_next"
    for _, action, _ in reversed(steps):
        move = f" ({action}{move})"
    return f"stack_block {4 * len(ops)}{move}", steps, terminal


def test(ops):
    return plan(ops)[0]


def point(name, ops, data):
    predicate, steps, terminal = plan(ops)
    if len(data) != 4 * len(ops):
        raise Rejected("the stack instructions and image have different lengths")
    literal = "".join(f"Byte {x} (" for x in data) + "End" + ")" * len(data)
    code = "".join(f"Cons ({op}) (" for op, _, _ in steps) + "Nil" + ")" * len(ops)
    memory = "".join(f"if x = {i} then {b} else " for i, b in enumerate(data, 4)) + "0"
    rules = [step for _, _, step in steps]
    if not terminal:
        rules.append("apply stack_end")
    proof = "\n  ".join(rules)
    return f"""
define {name} = {literal};

theorem {name}_decoded: !h p.
  aligned p /\\ loaded {name} h p ==> installed ({code}) (fetch h) p
proof
  unfold [{name}_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem {name}_checked: {predicate} {name}
proof
  apply stack_certify "{code}"
  {{ simp [{name}_def, extent_def] }}
  {{ exists "\\x. {memory}"; simp [{name}_def, loaded_def] }}
  {{ simp [size_def] }}
  {{ apply {name}_decoded }}
  {proof}
qed
"""
