import random, subprocess, sys

sys.setrecursionlimit(5000)

def value(s, i):
    if i >= len(s):
        return None
    if s[i] == 34:
        j = s.find(b'"', i + 1)
        return None if j < 0 else (j + 1, 2 * (j - i - 1) + 3)
    if s[i] != 91:
        return None
    i += 1
    cells = 3
    if i < len(s) and s[i] == 93:
        return i + 1, cells
    while True:
        got = value(s, i)
        if got is None or got[0] >= len(s):
            return None
        i = got[0]
        cells += got[1] + 1
        if s[i] == 93:
            return i + 1, cells
        if s[i] != 44:
            return None
        i += 1

def want(s):
    if len(s) > 1300:
        return b""
    got = value(s, 0)
    if got is None or got[0] != len(s) or 2 + 3 * got[1] > 4000:
        return b""
    return s

def doc(depth):
    if depth == 0 or random.random() < 0.4:
        return b'"' + bytes(random.choice(b"ab,[] \\xyz\n") for _ in range(random.randrange(0, 6))) + b'"'
    return b"[" + b",".join(doc(depth - 1) for _ in range(random.randrange(0, 4))) + b"]"

random.seed(5)
bad = 0
same = 0
n = 400
for k in range(n):
    s = doc(random.randrange(0, 6))
    kind = k % 4
    if kind == 1 and s:
        p = random.randrange(len(s))
        s = s[:p] + bytes([random.choice(b'"[],a')]) + s[p + 1:]
    if kind == 2 and s:
        s = s[:random.randrange(len(s))]
    if kind == 3:
        s = bytes(random.choice(b'"[],a') for _ in range(random.randrange(0, 12)))
    if k == 0:
        s = b"[" * 700 + b"]" * 700
    if k == 4:
        s = b"[" * 300 + b"]" * 300
    if k == 8:
        s = b'"' + b"a" * 1298 + b'"'
    if k == 12:
        s = b'"' + b"a" * 664 + b'"'
    if k == 16:
        s = b'"' + b"a" * 665 + b'"'
    if k == 20:
        s = b"[" + b",".join(doc(3) for _ in range(40)) + b"]"
    if k == 24:
        s = b"[" * 200 + b"]" * 200
    got = subprocess.run([sys.argv[1]], input=s, capture_output=True).stdout
    if got != want(s):
        bad += 1
        print("differs on", s[:40], got, want(s))
    same += got == s
print(f"{n} inputs, {same} printed back, {bad} differences")
sys.exit(1 if bad else 0)
