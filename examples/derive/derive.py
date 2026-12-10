import random, subprocess, sys

def want(s, words):
    t = [1]
    for p in range(0, len(s) - 2, 3):
        op, i, j = s[p], s[p + 1], s[p + 2]
        c = len(t)
        if c + 1 >= words or i >= c or j >= c:
            continue
        a, b = t[i], t[j]
        if a >= 1 << 62 or b >= 1 << 62:
            continue
        t.append(a + 3 if op == 2 else 2 * a if op == 1 else a + b)
    return bytes([t[-1] % 256])

random.seed(11)
bad = 0
n = 300
for k in range(n):
    size = random.choice([0, 1, 2, 3, 4, 300, 600]) if k < 30 else random.randrange(0, 400)
    hi = random.choice([1, 2, 4, 30, 256])
    s = bytes(random.choice([0, 1, 2, 3]) if p % 3 == 0 else random.randrange(hi) for p in range(size))
    got = subprocess.run([sys.argv[1]], input=s, capture_output=True).stdout
    if got != want(s, 65536):
        bad += 1
        print("differs on", s[:30], got, want(s, 65536))
print(f"{n} inputs, {bad} differences")
sys.exit(1 if bad else 0)
