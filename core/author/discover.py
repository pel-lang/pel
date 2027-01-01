from dataclasses import dataclass
import struct

import component
from verify import Rejected


RD, RN, RA, RM = 0, 5, 10, 16
RET = 0xD65F03C0


def _operands(word, flags):
    wide, op = word >> 31, word >> 29 & 3
    base = word >> RN & 31
    immediate = word & 0x1F800000
    if immediate == 0x11000000 and base != 31:
        return (RN,), bool(op & 1)
    if immediate == 0x12000000:
        n, ones = word >> 22 & 1, word >> 10 & 63
        length = (n << 6 | (ones ^ 63)).bit_length() - 1
        if n <= wide and length > 0 and (ones + 1) % (1 << length):
            return (RN,), op == 3
    if immediate == 0x12800000 and op != 1 and (wide or not word & 0x400000):
        return ((RD,) if op == 3 else ()), False
    if immediate == 0x13000000 and op != 3 and word >> 22 & 1 == wide and (wide or not word & 0x208000):
        return ((RN, RD) if op == 1 else (RN,)), False
    if wide or not word & 0x8000:
        if word & 0x1F000000 == 0x0A000000:
            return (RN, RM), op == 3
        if word & 0x1F200000 == 0x0B000000 and word >> 22 & 3 != 3:
            return (RN, RM), bool(op & 1)
    if word & 0x3FE00800 == 0x1A800000:
        if not flags:
            raise Rejected("the reference depends on incoming flags")
        return (RN, RM), False
    if word & 0x7FE00000 == 0x1B000000:
        return (RN, RM, RA), False
    if word & 0x7FE00000 == 0x1AC00000 and word >> 10 & 63 in (2, 3, 8, 9, 10, 11):
        return (RN, RM), False
    if word & 0xFFFFFC00 in (0xDAC00000, 0xDAC01000):
        return (RN,), False
    if base != 31:
        if word & 0x3FC00000 == 0x39400000:
            return (RN,), False
        if word & 0x3FE04C00 == 0x38604800:
            return (RN, RM), False
    raise Rejected(f"unsupported reference instruction {word:08x}")


@dataclass(frozen=True)
class _Step:
    mask: int
    fixed: int
    reads: tuple
    result: int | None


def _words(code):
    return struct.unpack(f"<{len(code) // 4}I", code)


def _pattern(code, slots, results):
    if not 8 <= len(code) <= 516 or code[-4:] != struct.pack("<I", RET):
        raise Rejected("expected one to 128 straight-line instructions followed by ret")
    steps = []
    values = {i: i for i in range(slots)}
    seen = set()
    flags = False
    for index, word in enumerate(_words(code[:-4])):
        fields, sets_flags = _operands(word, flags)
        flags |= sets_flags
        mask = 0xFFFFFFFF
        reads = []
        for field in fields:
            reg = word >> field & 31
            if reg == 31:
                continue
            if reg not in values:
                raise Rejected(f"the reference reads an undeclared input x{reg}")
            reads.append((field, values[reg]))
            seen.add(values[reg])
            mask &= ~(15 << field)
        dest = word & 31
        result = None
        if dest < 16:
            result = values[dest] = slots + index
            mask &= ~15
        elif dest != 31 or not sets_flags:
            raise Rejected("unsupported reference destination register")
        steps.append(_Step(mask, word & mask, tuple(reads), result))
    if not seen.issuperset(range(slots)):
        raise Rejected("the reference does not read all input slots")
    if results == 2 and 1 not in values:
        raise Rejected("the reference does not define a second result in x1")
    outputs = tuple(values[i] for i in range(results))
    if all(value < slots for value in outputs):
        raise Rejected("the reference must produce at least one result")
    return steps, outputs


def _binding(words, start, steps, slots, outputs):
    inputs = [None] * slots
    values = [None] * 16
    for i, step in enumerate(steps):
        word = words[start + i]
        if word & step.mask != step.fixed:
            return None
        for field, value in step.reads:
            reg = word >> field & 31
            if value < slots and inputs[value] is None:
                if values[reg] is not None:
                    return None
                inputs[value] = reg
                values[reg] = value
            if values[reg] != value:
                return None
        if step.result is not None:
            values[word & 31] = step.result
    if any(value not in values for value in outputs):
        return None
    registers = [values.index(value) for value in outputs]
    return inputs, registers[0] if len(registers) == 1 else registers


def proposals(program: bytes, reference: str, slots: int, within: str | None = None, *, results: int = 1) -> list[dict]:
    if type(slots) is not int or not 1 <= slots <= 8:
        raise Rejected("expected one to eight input words")
    if type(results) is not int or results not in (1, 2):
        raise Rejected("expected one or two result words")
    origin, code = component.extract(program, reference, True)
    pin = component.match(program, reference, code)["sha256"]
    steps, outputs = _pattern(code, slots, results)
    names = [within] if within is not None else sorted(component.retained_names(program))
    found = []
    for name in names:
        try:
            at, body = component.extract(program, name, True)
            if at < origin + len(code) and origin < at + len(body):
                continue
            if len(body) > 16384:
                continue
            words = _words(body)
            placed = False
            for start in range(len(words) - len(steps) + 1):
                if words[start] & steps[0].mask != steps[0].fixed:
                    continue
                binding = _binding(words, start, steps, slots, outputs)
                if binding is None:
                    continue
                if not placed:
                    component.match(program, name, body)
                    placed = True
                inputs, output = binding
                found.append(dict(symbol=name, offset=4 * start, bytes=4 * len(steps),
                                  inputs=inputs, output=output, program=pin))
        except Rejected:
            if within is not None:
                raise
    return found
