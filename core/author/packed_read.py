REV = {(0, 1): 2, (0, 2): 4, (1, 3): 8}


def field_terms(octets, reverse=False):
    for i, x in enumerate(octets):
        n = len(octets) - 1 - i if reverse else i
        yield x if not n else f"MOD (({x}) * {256 ** n}) 18446744073709551616"


def packed(octets, reverse=False):
    terms = field_terms(octets, reverse)
    result = next(terms)
    for term in terms:
        result = f"BOR ({result}) ({term})"
    return result


def octet(at):
    return "h (r 0)" if at == 0 else f"h (r 0 + {at})"


def total(digits, base=256):
    return " + ".join(x if not i else f"{x} * {base ** i}" for i, x in enumerate(digits)) or "0"


def little(digits):
    unit = digits[-1]
    for x in reversed(digits[:-1]):
        unit = f"({x}) + 256 * ({unit})"
    return unit


def step_reverse(k):
    sf, op = next(code for code, size in REV.items() if size == k)
    return f"""theorem field_reverse{k}: !d n x y q f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (Dp1 {sf} {op} d n) ==> d < 31 ==> n < 31 ==> r n = x ==>
  packed_flip{k} x = y ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d y) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have rev "aput {sf} r d (aone {sf} {op} (aget {sf} r n)) = UPDATE r d (packed_flip{k} (r n))"
  {{ apply packed_rev_{k} >> assumption }}
  apply enter "Ext (Dp1 {sf} {op} d n)" {{ assumption }}
  rewrite [go_def, ago_def, rev, h4, h5, h6]; assumption
qed
"""


def statement(name, digits, body):
    bounds = "".join(f"{x} < 256 ==> " for x in digits)
    return [
        f"theorem {name}{len(digits)}: !{' '.join(digits)}. {bounds}{body}",
        "proof",
        "  intro",
        '  have full "WORD = 18446744073709551616" { rewrite [WORD_def] }',
    ]


def order(digits, reverse):
    values = digits[::-1] if reverse else digits
    expression = packed(digits, reverse)
    mode = "big" if reverse else "little"
    lines = statement(f"packed_{mode}", digits, f"{expression} = {little(values)}")
    parts = []
    for i, x in enumerate(digits):
        j = len(digits) - 1 - i if reverse else i
        power = 256 ** j
        parts.append(x if not j else f"{x} * {power}")
        if j:
            rule = f"number{i}"
            term = tuple(field_terms(digits, reverse))[i]
            lines.append(f'  have {rule} "{term} = {parts[-1]}" {{ apply octet_shift; arith }}')
            lines.append(f"  rewrite [{rule}]")
    acc = parts[0]
    for i, term in enumerate(parts[1:], start=1):
        high, low = (acc, term) if reverse else (term, acc)
        n = len(digits) - i if reverse else i
        value = total(digits[:i][::-1]) if reverse else digits[i]
        if not reverse:
            lines.append(f'  have turn{i} "BOR ({low}) ({high}) = BOR ({high}) ({low})" {{ apply bor_comm }}')
            lines.append(f"  rewrite [turn{i}]")
        next_value = f"({high}) + ({low})"
        lines.append(f'  have sum{i} "BOR ({high}) ({low}) = {next_value}"')
        lines.append(f'  {{ apply packed_join "{8 * n}" "{256 ** n}" "{value}" >> {{ arith | simp [pow2_num] }} }}')
        lines.append(f"  rewrite [sum{i}]")
        acc = next_value
    return "\n".join([*lines, "  arith", "qed", ""])


def laws(widths, flips):
    result = []
    for k in sorted(set(widths)):
        digits = [f"x{i}" for i in range(k)]
        result.append(order(digits, False))
        if k in flips:
            result.extend((order(digits, True), step_reverse(k)))
    return "\n".join(result)
