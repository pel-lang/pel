import csv
import datetime
import io
import random
import subprocess
import sys
from pathlib import Path

tool, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 40
rng = random.Random(7)
EPOCH = datetime.date(1970, 1, 1)
NAMES = ["", "a", "ab", "O", "say \"hi\"", "one, two", "two\nlines", "ünï", "abcdefghijklmnopq", " x "]


def run(query, *threads, **given):
    file = work / "query"
    file.write_text(query)
    return subprocess.run([tool, file, *threads], capture_output=True, timeout=300, **given)


def rows(query):
    done = run(query)
    assert done.returncode == 0, (query, done)
    return list(csv.reader(io.StringIO(done.stdout.decode(), newline="")))


def cents(value):
    return "" if value is None else f"{'-' if value < 0 else ''}{abs(value) // 100}.{abs(value) % 100:02}"


def field(value, divider):
    if value is None:
        return ""
    if value == "" or any(c in value for c in divider + '"\n\r'):
        return '"' + value.replace('"', '""') + '"'
    return value


def table(count, name, divider=",", header=True, end="\n", final=True):
    made = []
    for _ in range(count):
        made.append(
            (
                rng.choice([rng.randrange(-5, 5), 2**31 - 1, -(2**31)]),
                None if rng.random() < 0.2 else rng.choice([rng.randrange(-999, 999), 2**63 - 1, -(2**63)]),
                None if rng.random() < 0.1 else datetime.date.fromordinal(rng.randrange(1, 3650000)),
                None if rng.random() < 0.1 else rng.choice(NAMES),
            )
        )
    lines = ["key" + divider + "price" + divider + "day" + divider + "name"] if header else []
    for key, price, day, text in made:
        cells = [str(key), cents(price), day.isoformat() if day else "", field(text, divider)]
        lines.append(divider.join(cells))
    data = end.join(lines) + (end if final and lines else "")
    (work / name).write_bytes(data.encode())
    return made


def columns(path, name, divider="", header=" header"):
    return (
        f"table {name} {work / path}{header}{divider}\ncolumn {name}.key i32\n"
        f"column {name}.price decimal 2\ncolumn {name}.day date\ncolumn {name}.name text\n"
    )


def copies():
    for _ in range(rounds):
        divider, header = rng.choice([",", "|", ";"]), rng.random() < 0.5
        size = rng.choice([0, 1, 7, 1024, 1500])
        made = table(size, "t", divider, header, rng.choice(["\n", "\r\n"]), rng.random() < 0.7)
        query = columns("t", "t", f" {divider}", " header" if header else "")
        query += "scan t\nload r0 t.key\nload r1 t.price\nload r2 t.day\nload r3 t.name\nmissing r4 r3\n"
        query += "emit r0,r1,r2,r3,r4\nprint int decimal 2 date text int\n"
        want = [
            [str(k), cents(p), d.isoformat() if d else "", t or "", str(int(t is None))] for k, p, d, t in made
        ]
        assert rows(query) == want


def groups():
    for _ in range(rounds):
        made = table(rng.choice([0, 3, 900, 2500]), "t")
        low = rng.choice(made)[0] if made else 0
        query = columns("t", "t") + f"store s0 4000 5 9 1\nstore s1 100 1 5\nscan t\nrange t.key {low} max\n"
        query += "load r0 t.name\nintern r1 r0 s1\nload r2 t.price\nload r3 t.key\n"
        query += "group s0 r1\nsum 1 r2\ncount 3\nmax 4 r3\nsort s0 0,3 asc-first,desc\nsorted s0\n"
        query += "fetch r0 0\nlow r1 1\nhigh r2 1\nfetch r3 3\nfetch r4 4\nemit r0,r1,r2,r3,r4\nprint text wide 2 int int\n"
        found = {}
        for key, price, _, text in made:
            if key >= low:
                found.setdefault(text, []).append((key, price))
        want = []
        for text in sorted(found, key=lambda t: (t is not None, (t or "").encode())):
            some = [p for _, p in found[text] if p is not None]
            total = cents(sum(some)) if some else ""
            want.append([text or "", total, str(len(found[text])), str(max(k for k, _ in found[text]))])
        assert rows(query) == want


def joins():
    for _ in range(rounds):
        left, right = table(rng.choice([1, 40, 1100]), "a"), table(rng.choice([0, 5, 60]), "b")
        query = columns("a", "a") + columns("b", "b") + "store s0 100 2 6\nscan b\nload r0 b.key\nload r1 b.day\n"
        query += "keep s0 r0,r1 1\nscan a\nload r0 a.key\n"
        for word in ("join", "semi", "anti"):
            tail = f"{word} s0 r0\nload r1 a.day\ntake r2 r0\n"
            tail += "fetch r3 1\nemit r2,r1,r3\n" if word == "join" else "emit r2,r1\n"
            got = rows(query + tail + "print int date date\n")
            want = []
            text = [(k, d.isoformat() if d else "") for k, _, d, _ in left]
            other = [(k, d.isoformat() if d else "") for k, _, d, _ in right]
            for key, day in text:
                partners = [d for k, d in other if k == key]
                if word == "join":
                    want += [[str(key), day, d] for d in partners]
                elif bool(partners) == (word == "semi"):
                    want.append([str(key), day])
            assert sorted(got) == sorted(want)


def refused():
    table(3, "t")
    head = columns("t", "t")
    wrong = {
        "x": b"line 1 is wrong\n",
        head + "scan t\nload r32 t.key\n": b"line 7 is wrong\n",
        head + "scan t\nload r0 key\n": b"line 7 is wrong\n",
        head + "scan t\nload r0 t.key 5\n": b"line 7 is wrong\n",
        head + "scan t\n\n# a\nadd r1 r0 r0\n": b"line 9 step is not allowed here\n",
        head + "scan t\nfixed r0 max\nfixed r1 1\nadd r2 r0 r1\n": b"line 9 a number is too large\n",
        head + "store s0 1 1 0\nscan t\nload r0 t.key\nkeep s0 r0\n": b"line 9 no room for more rows\n",
        head + "column x i32\nscan t\n": b"wrong value in row 1 of table t\n",
    }
    for query, message in wrong.items():
        done = run(query)
        assert (done.returncode, done.stderr, done.stdout) == (1, message, b""), (query, done)
    for text in ("1,x,,\n", "1,1.234,,\n", "2147483648,,,\n", "1,,1900-02-29,\n", "1,,,a,b\n", '1,,,"a\n', "1,,\n", "--1,,,\n"):
        (work / "u").write_text("1,1.230,2000-02-29,a\n" + text)
        done = run(columns("u", "u", "", "") + "scan u\n")
        assert (done.returncode, done.stderr) == (1, b"wrong value in row 2 of table u\n"), (text, done)
    assert run(columns("none", "t") + "scan t\n").returncode == 2
    assert subprocess.run([tool, work / "none"], capture_output=True).returncode == 2
    assert subprocess.run([tool], capture_output=True).stderr == b"usage: column FILE [THREADS]\n"


def changed():
    table(20, "t")
    base = columns("t", "t") + "store s0 100 5 5 1\nstore s1 90 1 5\nscan t\nload r0 t.name\nintern r1 r0 s1\n"
    base += "load r2 t.price\ngroup s0 r1\nsum 1 r2\ncount 3\nsort s0 0,3 asc-first,desc\nsorted s0\nfetch r0 0\nlow r1 1\n"
    base += "emit r0,r1 5\nprint text decimal 2\n"
    csv_text = (work / "t").read_bytes()
    for _ in range(rounds * 8):
        query, data = bytearray(base.encode()), bytearray(csv_text)
        for text in (query, data):
            for _ in range(rng.randrange(4)):
                at = rng.randrange(len(text))
                text[at : at + rng.randrange(3)] = bytes(rng.choices(b' \n,"-.0129rs|;\0\xff', k=rng.randrange(3)))
        (work / "t").write_bytes(data)
        (work / "query").write_bytes(query)
        done = subprocess.run([tool, work / "query"], capture_output=True, timeout=300)
        assert done.returncode in (0, 1, 2), (bytes(query), bytes(data), done)


def threads():
    many = [(rng.randrange(-9, 90), rng.randrange(10**6), rng.choice(NAMES)) for _ in range(150000)]
    with (work / "many").open("w", newline="") as file:
        csv.writer(file, lineterminator="\n").writerows(many)
    query = f"table m {work / 'many'}\ncolumn a i64\ncolumn b i64\ncolumn c text\nstore s0 200 5 6 1\nstore s1 100000 2 14\n"
    query += "scan m\nrange a 7 60\nrange b 0 9000\nload r0 b\nload r1 a\nkeep s1 r0,r1 1\n"
    query += "scan m\nload r2 b\nload r3 a\njoin s1 r2\ntake r4 r3\nfetch r5 1\ngroup s0 r5\nsum 1 r4\ncount 3\nmin 4 r4\n"
    query += "sort s0 3,0 desc,asc\nsorted s0\nfetch r0 0\ntotal r1 1\nfetch r2 3\nfetch r3 4\nemit r0,r1,r2,r3\nprint int int int int\n"
    whole = run(query)
    assert whole.returncode == 0 and whole.stdout.count(b"\n") == 54, whole
    for count in ("1", "2", "5", "128"):
        done = run(query, count)
        assert (done.returncode, done.stdout) == (0, whole.stdout), (count, done)
    for wrong in ("0", "x", "129", "-1"):
        assert run(query, wrong).returncode == 2, wrong
    partners = {}
    for a, b, _ in many:
        if 7 <= a <= 60 and b <= 9000:
            partners.setdefault(b, []).append(a)
    cells = {}
    for a, b, _ in many:
        for key in partners.get(b, ()):
            total, count, least = cells.get(key, (0, 0, a))
            cells[key] = total + a, count + 1, min(least, a)
    wanted = sorted(((k, *v) for k, v in cells.items()), key=lambda x: (-x[2], x[0]))
    assert whole.stdout.decode() == "".join(",".join(map(str, row)) + "\n" for row in wanted)


copies()
threads()
groups()
joins()
refused()
changed()
print("ok")
