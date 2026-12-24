import csv
import datetime
import io
import random
import subprocess
import sys
from pathlib import Path

tool, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 400
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 11)
SIGNED = {"i8": 8, "i16": 16, "i32": 32, "i64": 64, "date": 32}
PLAIN = {"u8": 8, "u16": 16, "u32": 32}
TEXTS = ["", "a", 'say "hi"', "one, two", "two\nlines", "a|b;c", "\r", "abcdefghijklmnopq", " x ", '"', '""']


class Wrong(Exception):
    pass


def field_end(data, at, divider):
    if data[at : at + 1] == b'"':
        at += 1
        while at < len(data):
            if data[at] == 34:
                if data[at + 1 : at + 2] != b'"':
                    return at + 1
                at += 1
            at += 1
        raise Wrong
    ends = [k for k in (data.find(divider, at), data.find(b"\n", at)) if k >= 0]
    return min(ends, default=len(data))


def split(data, count, divider, header):
    at = 0
    if header:
        at = data.find(b"\n") + 1 or len(data)
    rows = []
    while at < len(data):
        row = []
        for left in range(count - 1, -1, -1):
            try:
                end = field_end(data, at, divider)
            except Wrong:
                raise Wrong(len(rows) + 1) from None
            row.append(data[at:end])
            at = end
            if left == 0:
                at += data[at : at + 1] == divider
                at += data[at : at + 1] == b"\r"
                if at < len(data) and data[at] != 10:
                    raise Wrong(len(rows) + 1)
                at += at < len(data)
            elif data[at : at + 1] == divider:
                at += 1
            else:
                raise Wrong(len(rows) + 1)
        rows.append(row)
    return rows


def number(text, places):
    sign, digits = text[:1], text[text[:1] in (b"-", b"+") :]
    whole, _, part = digits.partition(b".")
    if not (whole + part) or not all(48 <= c < 58 for c in whole + part) or part[places:].strip(b"0"):
        raise Wrong
    value = int(whole + part[:places].ljust(places, b"0") or b"0")
    return -value if sign == b"-" else value


def value(text, kind):
    quoted = text[:1] == b'"' and len(text) > 1
    if text[-1:] == b"\r" and not quoted:
        text = text[:-1]
    if quoted:
        text = text[1:-1]
    if not text and not quoted:
        return ""
    if kind == "text":
        return text.replace(b'""', b'"').decode() if quoted else text.decode()
    if kind == "date":
        if len(text) != 10 or text[4:5] + text[7:8] != b"--" or not (text[:4] + text[5:7] + text[8:]).isdigit():
            raise Wrong
        try:
            return datetime.date.fromisoformat(text.decode()).isoformat()
        except ValueError:
            raise Wrong from None
    name, _, places = kind.partition(" ")
    places = int(places or 0)
    found = number(text, places)
    bits = SIGNED.get(name, 64)
    low, high = (0, (1 << PLAIN[name]) - 1) if name in PLAIN else (-(1 << bits - 1), (1 << bits - 1) - 1)
    if not low <= found <= high:
        raise Wrong
    if name != "decimal" or not places:
        return str(found)
    return f"{'-' if found < 0 else ''}{abs(found) // 10**places}.{abs(found) % 10**places:0{places}}"


def answer(data, kinds, divider, header):
    out = []
    try:
        rows = split(data, len(kinds), divider, header)
        for row in rows:
            made = []
            for text, kind in zip(row, kinds, strict=True):
                if kind != "skip":
                    try:
                        made.append(value(text, kind))
                    except Wrong:
                        raise Wrong(len(out) + 1) from None
            out.append(made)
    except Wrong as e:
        return e.args[0]
    return out


def good(kind, divider):
    if rng.random() < 0.1:
        return ""
    if kind in ("text", "skip"):
        text = rng.choice(TEXTS)
        if text == "" or any(c in text for c in divider + '"\n\r'):
            return '"' + text.replace('"', '""') + '"'
        return text
    if kind == "date":
        return datetime.date.fromordinal(rng.randrange(1, 3652059)).isoformat()
    name, _, places = kind.partition(" ")
    places = int(places or 0)
    bits = PLAIN.get(name) or SIGNED.get(name, 64)
    low, high = (0, (1 << bits) - 1) if name in PLAIN else (-(1 << bits - 1), (1 << bits - 1) - 1)
    n = rng.choice([low, high, 0, rng.randint(low, high), rng.randint(-9, 9) if low else 7])
    if not places:
        return rng.choice(["", "+"][: 1 + (n >= 0)]) + str(n)
    return f"{'-' if n < 0 else ''}{abs(n) // 10**places}.{abs(n) % 10**places:0{places}}" + "0" * rng.randrange(2)


def made(kinds, divider):
    if rng.random() < 0.2:
        letters = b'01,.-+"\n\r9' + divider.encode() * 3
        return bytes(rng.choices(letters, k=rng.randrange(60 if rng.random() < 0.99 else 5000)))
    count, end = rng.choice([0, 1, 2, 7, 8, 9, 40, 300]), rng.choice(["\n", "\r\n"])
    lines = [divider.join(good(k, divider) for k in kinds) + divider * (rng.random() < 0.05) for _ in range(count)]
    data = bytearray((end.join(lines) + end * (rng.random() < 0.7 and count > 0)).encode())
    if rng.random() < 0.5 and data:
        for _ in range(rng.randrange(1, 4)):
            at = rng.randrange(len(data) or 1)
            data[at : at + rng.randrange(4)] = bytes(rng.choices(b'\n\r,"-.0129|;x\0', k=rng.randrange(4)))
    return bytes(data)


tally = [0, 0]
for turn in range(rounds):
    count = rng.choice([1, 2, 3, 5, 9, 14, 128])
    names = [*SIGNED, *PLAIN, "text", "text", "skip", "decimal 2", "decimal 9", "decimal 0"]
    kinds = [rng.choice(names) for _ in range(count)]
    for k in range(count):
        if k >= 14 and kinds[k] != "skip":
            kinds[k] = "skip"
    divider, header = rng.choice(",|;"), rng.random() < 0.3
    data = made(kinds, divider)
    if b"0000-" in data:
        continue
    (work / "data").write_bytes(data)
    shown = [k for k in range(count) if kinds[k] != "skip"]
    query = f"table t {work / 'data'}{' header' if header else ''} {divider}\n"
    query += "".join(f"column t.c{k} {kinds[k]}\n" for k in range(count)) + "scan t\n"
    query += "".join(f"load r{i} t.c{k}\n" for i, k in enumerate(shown))
    if shown:
        query += "emit " + ",".join(f"r{i}" for i in range(len(shown))) + "\nprint "
        query += " ".join(kinds[k] if kinds[k][:4] in ("text", "date", "deci") else "int" for k in shown) + "\n"
    (work / "query").write_text(query)
    done = subprocess.run([tool, work / "query"], capture_output=True, timeout=300)
    want = answer(data, kinds, divider.encode(), header)
    said = (turn, kinds, divider, header, data, want, done)
    if isinstance(want, int):
        assert (done.returncode, done.stderr) == (1, b"wrong value in row %d of table t\n" % want), said
        tally[1] += 1
        continue
    assert done.returncode == 0, said
    if shown:
        found = list(csv.reader(io.StringIO(done.stdout.decode(), newline="")))
        assert [r or [""] for r in found] == want, said
    tally[0] += 1
print(f"{tally[0]} tables read, {tally[1]} refused")
