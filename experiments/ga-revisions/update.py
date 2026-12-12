def update(name, body):
    changes = {
        "checksum": [("sum as u8", "(255 - sum) as u8")],
        "decimal": [("out[j] + 48", "out[j]"), ("c - 48", "c")],
        "header": [("4", "2"), ("3 -", "1 -")],
        "hex": [("87 +", "55 +")],
        "keyfold": [("61", "58")],
        "mask": [("+ 4", "+ 2")],
        "packet": [("let n = input[0] as usize;", "let n = input.len() - 1;"),
                   ("if n + 1 != input.len()", "if input[0] as usize != input.len()"),
                   ("n == input[0],", "input[0] == input.len(),")],
        "pad": [("out[j] == 0", "out[j] == 32"), ("out[i] = 0", "out[i] = 32")],
        "rotate": [("j + 1 < input.len() ==> out[j] == input[j + 1]", "0 < j ==> out[j] == input[j - 1]"),
                   ("j + 1 == input.len() ==> out[j] == input[0]", "j == 0 ==> out[j] == input[input.len() - 1]"),
                   ("i <= input.len(),", "i <= input.len(),\n            0 < i ==> out[0] == input[input.len() - 1],"),
                   ("if i + 1 < input.len()", "if 0 < i"), ("input[i + 1]", "input[i - 1]"),
                   ("out[i] = input[0]", "out[i] = input[input.len() - 1]")],
        "stripcr": [("13", "10")],
    }
    for old, new in changes[name]:
        if old not in body:
            raise ValueError(f"missing {old} in {name}")
        body = body.replace(old, new)
    return body
