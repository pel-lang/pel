import os, random, subprocess, sys
W = 65536

def run(data):
    h = [0] * W
    h[0] = 1
    def atom(n):
        t = h[0]
        if t + 3 > W:
            return 0
        h[t], h[t + 1] = 0, n
        h[0] = t + 3
        return t
    def cons(a, b):
        t = h[0]
        if t + 3 > W:
            return 0
        h[t], h[t + 1], h[t + 2] = 1, a, b
        h[0] = t + 3
        return t
    def nth(p, i):
        q = p
        for _ in range(i):
            if h[q] == 1:
                q = h[q + 2]
        return h[q + 1] if h[q] == 1 else 0
    def eq(p, q):
        if h[p] != 1:
            return 1 if h[q] != 1 and h[p + 1] == h[q + 1] else 0
        if h[q] != 1:
            return 0
        return 1 if eq(h[p + 1], h[q + 1]) == 1 and eq(h[p + 2], h[q + 2]) == 1 else 0
    def matches(p, i):
        if i >= len(data):
            return 0
        c = data[i]
        if h[p] != 1:
            n = h[p + 1]
            return i + 2 if n != 62 and c == n else 0
        if c != 62:
            return 0
        e = matches(h[p + 1], i + 1)
        if e == 0:
            return 0
        return matches(h[p + 2], e - 1)
    def push(v, tl):
        r = cons(v, tl)
        return tl if r == 0 else r
    def f_var(fl, n):
        p = atom(n)
        if p == 0:
            return fl
        r = cons(p, fl)
        return fl if r == 0 else r
    def f_imp(fl, a, b):
        x = nth(fl, a)
        if x == 0:
            return fl
        y = nth(fl, b)
        if y == 0:
            return fl
        p = cons(x, y)
        if p == 0:
            return fl
        r = cons(p, fl)
        return fl if r == 0 else r
    def do_k(fl, tl, a, b):
        x = nth(fl, a)
        if x == 0:
            return tl
        y = nth(fl, b)
        if y == 0:
            return tl
        u = cons(y, x)
        if u == 0:
            return tl
        v = cons(x, u)
        if v == 0:
            return tl
        return push(v, tl)
    def do_s(fl, tl, a, b, c):
        x = nth(fl, a)
        if x == 0:
            return tl
        y = nth(fl, b)
        if y == 0:
            return tl
        z = nth(fl, c)
        if z == 0:
            return tl
        u = cons(y, z)
        if u == 0:
            return tl
        l = cons(x, u)
        if l == 0:
            return tl
        ab = cons(x, y)
        if ab == 0:
            return tl
        ac = cons(x, z)
        if ac == 0:
            return tl
        r = cons(ab, ac)
        if r == 0:
            return tl
        v = cons(l, r)
        if v == 0:
            return tl
        return push(v, tl)
    def do_mp(tl, a, b):
        x = nth(tl, a)
        if x == 0:
            return tl
        y = nth(tl, b)
        if y == 0:
            return tl
        if x > 4000 or h[x] != 1:
            return tl
        if eq(h[x + 1], y) != 1:
            return tl
        return push(h[x + 2], tl)
    def pack(st, f, t):
        r = cons(f, t)
        return st if r == 0 else r
    if len(data) < 32:
        return 0
    nil = atom(0)
    st = cons(nil, nil)
    p = 32
    while p + 4 <= len(data):
        op, a, b, c = data[p:p + 4]
        fl, tl = h[st + 1], h[st + 2]
        if op == 1:
            st = pack(st, f_var(fl, a), tl)
        elif op == 2:
            st = pack(st, f_imp(fl, a, b), tl)
        elif op == 3:
            st = pack(st, fl, do_k(fl, tl, a, b))
        elif op == 4:
            st = pack(st, fl, do_s(fl, tl, a, b, c))
        elif op == 5:
            st = pack(st, fl, do_mp(tl, a, b))
        p += 4
    tl = h[st + 2]
    if h[tl] != 1:
        return 0
    th = h[tl + 1]
    if th > 4000:
        return 0
    return 1 if matches(th, 0) != 0 else 0

def claim(text):
    return text.encode() + bytes(32 - len(text))

def binary(b, data):
    return subprocess.run([b], input=data, capture_output=True).stdout

skk = bytes([1, 97, 0, 0, 2, 0, 0, 0, 4, 1, 0, 1, 3, 1, 0, 0, 5, 1, 0, 0, 3, 1, 1, 0, 5, 1, 0, 0])
cases = [
    (claim('>aa') + skk, 1),
    (claim('>ab') + skk, 0),
    (claim('>aa') + skk[:-4], 0),
    (claim('>a>aa') + skk[:-4], 1),
    (claim('>aa'), 0),
    (claim('>a>ba') + bytes([1, 97, 0, 0, 1, 98, 0, 0, 3, 1, 0, 0]), 1),
    (claim('>b>ab') + bytes([1, 97, 0, 0, 1, 98, 0, 0, 3, 0, 1, 0]), 1),
    (claim('>a>ba') + bytes([1, 97, 0, 0, 1, 98, 0, 0, 3, 0, 1, 0]), 0),
    (claim('>>a>bc>>ab>ac') + bytes([1, 97, 0, 0, 1, 98, 0, 0, 1, 99, 0, 0, 4, 2, 1, 0]), 1),
    (claim('>>a>bc>>ab>ac') + bytes([1, 97, 0, 0, 1, 98, 0, 0, 1, 99, 0, 0, 4, 2, 0, 1]), 0),
    (b'', 0),
]
random.seed(7)
for _ in range(300):
    n = random.randrange(0, 40)
    body = bytearray()
    for _ in range(n):
        op = random.choice([1, 1, 2, 2, 3, 3, 4, 5, 5, 5, 0, 9])
        body += bytes([op, random.choice([97, 98, 62]) if op == 1 else random.randrange(0, 4), random.randrange(0, 4), random.randrange(0, 4)])
    c = random.choice(['>aa', '>a>ba', '>b>ab', 'a', '>>a>bc>>ab>ac', '>a>aa'])
    cases.append((claim(c) + bytes(body), None))
bad = 0
yes = 0
for data, want in cases:
    ref = run(data)
    if want is not None and ref != want:
        print('reference disagrees with the expected answer', data[:8], want, ref)
        bad += 1
    got = binary(sys.argv[1], data)
    if got != bytes([ref]):
        print('difference', list(data), list(got), ref)
        bad += 1
    yes += ref
print('%d cases, %d accepted, %d differences' % (len(cases), yes, bad))
sys.exit(1 if bad else 0)
