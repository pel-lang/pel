from author import bookends, capacity, scopes
from verify import Rejected


def page(layout):
    bookends.boundaries(layout)
    if layout.value or len(layout.mappings) != 1 or layout.mappings[0].width != 1:
        raise Rejected("the mapped body needs one byte page and one status result")
    limit = next(capacity.limits(layout))
    if "register" in limit:
        i = limit["register"]
        return f"r {i}", "T", f'apply argument_source "{i}" >> arith'
    return str(limit["literal"]), "F", "apply literal_source"


def demand(platform, layout, image="image"):
    count, _, _ = page(layout)
    _, leave, _, _ = list(capacity.layers(layout))[-1]
    return (
        f"memory_page {scopes.target(platform)} {layout.frame} {layout.outgoing} "
        f"{layout.inputs} {layout.mappings[0].slot} {leave} (\\r. {count}) expected {image}"
    )


def prove(platform, layout):
    _, stack, source = page(layout)
    row = layout.mappings[0]
    _, _, resume, _, _ = bookends.boundaries(layout)
    return f"""  have invoked "{demand(platform, layout, "emitted")}"
  {{ apply memory_page_wrap "body" "admitted" "{row.slot + 8}" "{layout.wrapper}" "{resume}" "{stack}" "{row.count}"
    {{ assumption }} {bookends.aligned(layout.wrapper)} {{ arith }} {{ apply exact_buffer }}
    {{ arith }} {{ arith }} {{ arith }} {{ arith }}
    {{ {source} }} {{ apply accepted_buffer }} {{ assumption }} }}"""


def pc(offset):
    return f"(p + {offset})" if offset else "p"


def operation(term):
    match term.replace("(", "").replace(")", "").split():
        case ["Ext", "AddI", "1", "1", "1", "31", reg, value]:
            return "Cmpi", (int(reg), int(value))
        case ["Ext", "Cbr", "1", "1", reg, offset]:
            return "Cbnz", (int(reg), int(offset))
        case ["Ext", "Bcond", "0", offset]:
            return "Beq", (int(offset),)
        case [op, *args] if all(arg.isdecimal() for arg in args):
            return op, tuple(map(int, args))
    return None, ()


def condition(op, args, regs, flags):
    if op in ("Cbz", "Cbnz"):
        return f"{regs[args[0]]} = 0"
    if flags is None:
        raise Rejected("expected a comparison before the mapped page branch")
    a, b = flags
    return f"{b} <= {a}" if op in ("Blo", "Bhs") else f"{a} = {b}"


def candidate(layout, terms):
    count, stack, _ = page(layout)
    frame, inputs, slot = layout.frame, layout.inputs, layout.mappings[0].slot
    read = f"(\\r. {count})"
    admits = f"buffer_inputs {frame} {inputs} {slot} {read} admitted"
    effect = f"buffer_output {inputs} {slot} {read} expected"
    instructions = terms.decode("ascii").splitlines()
    size = 4 * len(instructions)
    code = (
        "".join(f"Cons ({term}) (" for term in instructions)
        + "Nil"
        + ")" * len(instructions)
    )
    ptr = f"(load 8 h (r 31 + {slot}))"
    mask = f"(byte_in {ptr} ({count}))"
    contract = "apply h1; arith" if stack == "T" else "simp"
    steps = [
        f"""define code_image = {code};
compute body = assemble code_image [code_image_def, split_word_def];

theorem accepted_buffer: buffer_contract {inputs} {read} admitted
proof
  unfold [buffer_contract_def]; split
  {{ intro; {contract} }}
  {{ intro; unfold_at h2 [page_buffer_def]
    have small "!i. i < {inputs} ==> r i < WORD" {{ assumption }}
    simp [admitted_def, UPDATE_def] >> {{ conjs >> {{ assumption | arith | {{ apply small; arith }} }} }} }}
qed

theorem decode_buffer: !mem p.
  aligned p /\\ loaded body mem p ==> installed code_image (fetch mem) p
proof
  unfold [body_def, code_image_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed

theorem implements_buffer: !f R W (r:num -> num) z c p (h:num -> num) a b.
  installed code_image f p ==> p + {size} < WORD ==> {admits} R W r h ==>
  returns f R W (Mach r z c p h a b) ({effect} r h)
proof
  intro
  unfold_at h1 [code_image_def, installed_def, add_assoc]
  unfold_at h3 [buffer_inputs_def]
  have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
  have words "!i. i < {inputs} ==> r i < WORD" {{ assumption }}
  have region "page_buffer {frame} (r 31) {ptr} ({count}) R W h" {{ assumption }}
  unfold_at region [page_buffer_def]
  have entry "live {mask} h h" {{ apply live_entry }}"""
    ]
    length = 0

    def line(text):
        nonlocal length
        length += len(text)
        if length > 4_194_304:
            raise Rejected("the page proof exceeds the size budget")
        steps.append(text)

    same = []
    equal = []
    for j in range(inputs):
        line(f'  have word{j} "r {j} < WORD" {{ apply words; arith }}')
        same.append(f'  have same{j} "s {j} = r {j}" {{ apply saved; arith }}')
        equal.append(f"same{j}")
    values = "UPDATE_def, select_yes, select_no, reflexive, add_zero"
    rules = f"go_def, {values}"
    visits = 0

    def finish(regs, mem):
        line(f"  rewrite [{rules}]; apply leave; unfold [buffer_output_def]")
        line(f'  exists "{regs[0]}" "{mem}"; conjs')
        line(
            "  { simp [observed_def, UPDATE_def]; repeat { ifs }; conjs >> { { intro; ifs >> { arith | simp } } | arith | simp } }"
        )
        line("  { arith | { diffs; arith } }")
        line(
            f'  {{ have final "live {mask} h {mem}" {{ assumption }}; unfold_at final [live_def]; assumption }}'
        )
        line("  unfold [buffer_agreement_def]; intro")
        line(f'  have saved "!i. i < {inputs} ==> s i = r i" {{ assumption }}')
        steps.extend(same)
        line(f"  rewrite [{', '.join(['expected_def', values, *equal])}]")
        line("  repeat { ifs }; simp >> { arith | { diffs; arith } }")

    def access(i, op, args, regs, mem, extra):
        d, n, m = args
        if regs[n] != ptr:
            raise Rejected("expected the mapped page as the memory base")
        k = regs[m]
        addr = ptr if k == "0" else f"({ptr} + {k})"
        permit = "R" if op == "Ldrb" else "W"
        line(f'  have fits{i} "{k} < ({count})" {{ arith | {{ diffs; arith }} }}')
        line(
            f'  have addr{i} "WADD {ptr} {k} = {ptr} + {k}" {{ apply at_offset "{ptr}" "{count}" "h" >> assumption }}'
        )
        line(
            f'  have allow{i} "{permit} ({ptr} + {k})" {{ apply may_access "{permit}" "{ptr}" "{count}" >> assumption }}'
        )
        extra.extend([f"addr{i}", f"allow{i}"])
        if k == "0":
            line(
                f'  unfold_at allow{i} [add_zero]; have allow{i} "{permit} {ptr}" {{ assumption }}'
            )
        if op == "Ldrb":
            line(
                f'  have byte{i} "h ({ptr} + {k}) < 256" {{ apply typed_at "{ptr}" "{count}" >> assumption }}'
            )
            if k == "0":
                line(f"  unfold_at byte{i} [add_zero]")
            regs[d] = f"({mem} {addr})"
            if mem != "h":
                line(
                    f'  have current{i} "{regs[d]} < 256" {{ apply live_byte "{mask}" "h" >> assumption }}'
                )
        else:
            val = regs[d]
            line(
                f'  have byte{i} "MOD {val} 256 = {val}" {{ apply byte_value; arith }}'
            )
            extra.append(f"byte{i}")
            mem = f"(UPDATE {mem} {addr} {val})"
            line(
                f'  have write{i} "live {mask} h {mem}" {{ apply live_store {{ assumption }} {{ unfold [byte_in_def]; split >> arith }} {{ arith }} }}'
            )

        return mem

    def branches(i, op, args, regs, mem, flags, depth):
        jump = args[-1]
        if not i < i + jump < size:
            raise Rejected("expected a forward branch inside the mapped body")
        cond = condition(op, args, regs, flags)
        yes, no = (jump, 4) if op in ("Cbz", "Bhs", "Beq") else (4, jump)
        line(f'  cases "{cond}"')
        for positive in (True, False):
            target = i + (yes if positive else no)
            test = cond if positive else f"~({cond})"
            choose = "take_yes" if positive else "take_no"
            line(f'  {{ have guard{i} "{test}" {{ assumption }}')
            line(
                f'  have pc{i} "(if {cond} then WADD {pc(i)} {yes} else WADD {pc(i)} {no}) = {pc(target)}"'
            )
            line(
                f"  {{ apply {choose} {{ assumption }} {{ apply wadd_small >> arith }} }}"
            )
            if op in ("Cbz", "Cbnz"):
                d = args[0]
                branch = "empty_test" if op == "Cbz" else "filled_test"
                line(f'  apply {branch} "{d}" "{regs[d]}" "{pc(target)}" "{jump}"')
                if op == "Cbnz":
                    line(
                        "  { assumption } { arith } { simp [UPDATE_def] } { arith } { assumption }"
                    )
                else:
                    line("  { assumption } { simp [UPDATE_def] } { assumption }")
            else:
                more = ", ago_def, aholds_def" if op == "Beq" else ""
                line(f"  rewrite [{rules}{more}, pc{i}]")
            path(target, regs.copy(), mem, flags, depth + 1)
            line("  }")

    def path(i, regs, mem, flags, depth):
        nonlocal visits
        while 0 <= i < size:
            visits += 1
            if visits > 4096 or depth > 96 or max(map(len, [mem, *regs])) > 16384:
                raise Rejected("the page proof exceeds the instruction budget")
            term = instructions[i // 4]
            op, args = operation(term)
            nxt = i + 4
            extra = []
            if op == "Cmpi":
                n, literal = args
                a = regs[n]
                flags = (a, str(literal))
                line(f'  apply compare_small "{literal}" "{n}" "{a}" "{pc(nxt)}"')
                line(
                    "  { assumption } { simp [UPDATE_def] } { arith } { arith } { apply wadd_small >> arith }"
                )
                line("  intro")
                i = nxt
                continue
            if op == "Ldrx":
                d, offset = args
                if offset != slot:
                    raise Rejected("expected a load of the saved page pointer")
                regs[d] = ptr
                if mem != "h":
                    line(f'  have live{i} "live {mask} h {mem}" {{ assumption }}')
                    line(f"  unfold_at live{i} [UPDATE_def]")
                line(
                    f'  apply buffer_pointer "{d}" "{slot}" "{frame}" "r 31" "{ptr}" "{count}" "{pc(nxt)}" "h"'
                )
                line(
                    "  { assumption } { apply wadd_small >> arith } { simp [UPDATE_def] } { simp }"
                )
                line(
                    "  { assumption } { assumption } { arith } { assumption } { assumption } { assumption }"
                )
                i = nxt
                continue
            if op not in ("Cbz", "Cbnz"):
                line(f'  apply enter "{term}" {{ assumption }}')
            if op == "Ret":
                return finish(regs, mem)
            if op in ("Movz", "Mov"):
                d, n = args
                regs[d] = str(n) if op == "Movz" else regs[n]
            elif op in ("Ldrb", "Strb"):
                mem = access(i, op, args, regs, mem, extra)
            elif op in ("Add", "Addi", "Sub", "Subi"):
                d, n, m = args
                a = regs[n]
                b = str(m) if op.endswith("i") else regs[m]
                if op.startswith("Sub"):
                    line(
                        f'  have calc{i} "WSUB {a} {b} = DIFF {a} {b}" {{ apply checked_sub >> {{ arith | close }} }}'
                    )
                    line(
                        f'  have exact{i} "{a} = {b} + DIFF {a} {b}" {{ apply diff_spec; {{ arith | close }} }}'
                    )
                    regs[d] = f"(DIFF {a} {b})"
                else:
                    line(
                        f'  have calc{i} "WADD {a} {b} = {a} + {b}" {{ apply wadd_small >> {{ arith | {{ diffs; arith }} | close }} }}'
                    )
                    regs[d] = f"({a} + {b})"
                extra.append(f"calc{i}")
            elif op == "Cmp":
                n, m = args
                flags = (regs[n], regs[m])
            elif op == "Branch":
                nxt = i + args[0]
                if not i < nxt < size:
                    raise Rejected("expected a forward jump inside the mapped body")
            elif op in ("Cbz", "Cbnz", "Bhs", "Blo", "Bne", "Beq"):
                return branches(i, op, args, regs, mem, flags, depth)
            else:
                raise Rejected(f"unsupported mapped page instruction at byte {i}")
            line(
                f'  have pc{i} "WADD {pc(i)} {nxt - i} = {pc(nxt)}" {{ apply wadd_small >> arith }}'
            )
            line(f"  rewrite [{', '.join([rules, f'pc{i}', *extra])}]")
            i = nxt
        raise Rejected("a mapped page path falls off the end of the body")

    path(0, [f"(r {i})" for i in range(32)], "h", None, 0)
    line(f"""qed

theorem exact_buffer: conforms ({admits}) ({effect}) body
proof
  have len "extent body = {size}" {{ simp [body_def, extent_def] }}
  have words "size code_image = {size}" {{ simp [code_image_def, size_def] }}
  unfold [conforms_def]; rewrite [len]; intro
  apply from_returns {{ assumption }}
  apply implements_buffer
  {{ apply installed_within {{ apply decode_buffer >> assumption }} {{ arith }} {{ rewrite [words]; arith }} }}
  {{ assumption }} {{ assumption }}
qed""")
    return "\n".join(steps).encode() + b"\n"
