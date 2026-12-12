import itertools


def edit(name, face):
    changes = {
        "checksum": [("out[0] == sum_octets(input, input.len())", "out[0] + sum_octets(input, input.len()) == 255")],
        "decimal": [("out[j] + 48 == input[j]", "out[j] == input[j]")],
        "header": [("4", "2"), ("3 - j", "1 - j")],
        "hex": [("87 + n", "55 + n")],
        "keyfold": [("61", "58")],
        "mask": [("j + 4", "j + 2")],
        "packet": [("input[0] + 1", "input[0]"), ("r == input[0]", "r + 1 == input.len()")],
        "pad": [("out[j] == 0", "out[j] == 32")],
        "rotate": [("j + 1 < r ==> out[j] == input[j + 1]", "0 < j ==> out[j] == input[j - 1]"),
                   ("j + 1 == r ==> out[j] == input[0]", "j == 0 ==> out[j] == input[input.len() - 1]")],
        "stripcr": [("13", "10")],
    }
    for old, new in changes[name]:
        if old not in face:
            raise ValueError(f"missing {old} in {name}")
        face = face.replace(old, new)
    return face


def oracle(name, s):
    if name == "checksum":
        return bytes([255 - sum(s) % 256])
    if name == "decimal":
        return bytes(itertools.takewhile(lambda x: 48 <= x <= 57, s))
    if name == "header":
        return s[:2][::-1] + s[2:] if len(s) >= 2 else b""
    if name == "hex":
        return s.hex().upper().encode("ascii") if len(s) <= 524288 else b""
    if name == "keyfold":
        return s.partition(b":")[0].lower()
    if name == "mask":
        return b"*" * max(0, len(s) - 2) + s[-2:]
    if name == "packet":
        return s[1:] if s and s[0] == len(s) else b""
    if name == "pad":
        return s.ljust(16, b" ") if len(s) <= 16 else b""
    if name == "rotate":
        return s[-1:] + s[:-1]
    if name == "stripcr":
        return s.removesuffix(b"\n")
    raise ValueError(name)
