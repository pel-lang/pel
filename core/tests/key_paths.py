import json
import random
import subprocess

SHOWN, ABSENT, BEYOND, NO_JSON, STOPPED, TOO_LARGE = range(6)
KEYS = [
    "a",
    "b",
    "",
    "é",
    "e\u0301",
    "ab",
    "\n",
    '"',
    "\\",
    "😀",
    "aa",
    "abcdefgh",
    "abcdefgi",
]
SCALARS = [
    "1",
    "-2.5e3",
    '"x"',
    '"{"',
    '"a\\"}"',
    "null",
    "true",
    "false",
    "{}",
    "[]",
    "-0",
    "1.0",
]
SCALARS += ["18446744073709551615", "18446744073709551616", '"\\u0000z"']
SCALARS += ["-9223372036854775808", "-9223372036854775809", "0", "1e5"]
BROKEN = [
    (b"[1,", NO_JSON),
    (b"", NO_JSON),
    (b"{'a':1}", NO_JSON),
    (b'{"a":1e999}', TOO_LARGE),
]


class Pairs(list):
    pass


def wanted(text, keys):
    value = json.loads(text, object_pairs_hook=Pairs)
    for key in keys:
        found = [v for k, v in value if k == key] if isinstance(value, Pairs) else []
        if not found:
            return ABSENT, b""
        value = found[-1]
    if value is None or isinstance(value, bool):
        return SHOWN, json.dumps(value).encode() + b"\n"
    if (
        isinstance(value, str)
        or isinstance(value, int)
        and -(1 << 63) <= value < 1 << 64
    ):
        return SHOWN, str(value).encode() + b"\n"
    return BEYOND, b""


def texts(seed, rounds):
    rng = random.Random(seed)

    def gap():
        return rng.choice(["", "", "", " ", "\n "])

    def name():
        out = '"'
        for c in rng.choice(KEYS):
            raw = c.encode("utf-16-be").hex()
            units = [raw[k : k + 4] for k in range(0, len(raw), 4)]
            hard = rng.random() < 0.3 or c in '"\\\n'
            out += "".join(f"\\u{u}" for u in units) if hard else c
        return out + '"'

    def value(depth):
        pick = rng.random()
        if depth > 3 or pick < 0.35:
            return rng.choice(SCALARS)
        sep = gap() + "," + gap()
        count = rng.randrange(5)
        if pick < 0.8:
            items = (
                name() + gap() + ":" + gap() + value(depth + 1) for _ in range(count)
            )
            return "{" + gap() + sep.join(items) + gap() + "}"
        return (
            "[" + gap() + sep.join(value(depth + 1) for _ in range(count)) + gap() + "]"
        )

    for _ in range(rounds):
        text = (gap() + value(0) + gap()).encode()
        keys, inner = [], json.loads(text, object_pairs_hook=Pairs)
        while isinstance(inner, Pairs) and inner and rng.random() < 0.85:
            key, inner = rng.choice(inner)
            keys.append(key)
        yield text, keys + [rng.choice(KEYS)] * (rng.random() < 0.2)


def check(rules, text, keys, code, out):
    rules["known"].clear()
    args = b"".join(k.encode() + b"\0" for k in ("json_get", "file", *keys))
    if code in (NO_JSON, TOO_LARGE):
        wrong = (
            rules["any_large"](text, len(text))
            if code == TOO_LARGE
            else not rules["valid"](text)
        )
        return wrong and not out
    if not rules["valid"](text):
        return False
    place = rules["reached"](text, args, rules["rank"](args, len(args)) - 2)
    if code == SHOWN:
        return out[-1:] == b"\n" and rules["content"](out[:-1], text, place)
    return not out and (
        rules["unprinted"](text, place) if code == BEYOND else place == len(text)
    )


def spoiled(code, out):
    yield (code + 1) % 3, out
    yield (code + 2) % 3, out
    if code == SHOWN:
        for k in range(len(out)):
            yield code, out[:k] + bytes([out[k] ^ 1]) + out[k + 1 :]
        yield code, out + b"\n"
        yield code, b"0" + out
        yield code, b"-0" + out.removeprefix(b"-")
        yield code, out[:-1]


def survey(exe, rules, file, seed=5, rounds=1500, evaluated=800):
    count = [0, 0, 0]
    cases = [
        (b'{"a":1,"a":2}', ["a"]),
        (b'{"a":{},"b":1}', ["a", "b"]),
        *texts(seed, rounds),
    ]
    for k, (text, keys) in enumerate(cases):
        file.write_bytes(text)
        run = subprocess.run([exe, file, *keys], capture_output=True, timeout=60)
        found = run.returncode, run.stdout
        assert found == wanted(text, keys), (text, keys, found)
        count[found[0]] += 1
        if len(text) <= 120 and k < evaluated:
            assert check(rules, text, keys, *found), (text, keys, found)
            for wrong in spoiled(*found):
                assert not check(rules, text, keys, *wrong), (text, keys, wrong)
    for text, code in BROKEN:
        file.write_bytes(text)
        run = subprocess.run([exe, file], capture_output=True, timeout=60)
        assert (run.returncode, run.stdout) == (code, b""), (text, run)
        assert check(rules, text, [], code, b""), text
    return count
