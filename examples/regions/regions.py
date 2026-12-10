import random, subprocess, sys

def want(s):
    if not s:
        return b""
    k = min(len(s), 200)
    return bytes([s[0], s[k - 1], k % 256, s[:k].count(s[0]) % 256])

random.seed(7)
bad = 0
n = 300
for i in range(n):
    size = random.choice([0, 1, 2, 3, 17, 199, 200, 201, 400]) if i < 40 else random.randrange(0, 300)
    alpha = random.choice([2, 5, 16, 17, 256])
    s = bytes(random.randrange(alpha) for _ in range(size))
    got = subprocess.run([sys.argv[1]], input=s, capture_output=True).stdout
    if got != want(s):
        bad += 1
        print("differs on", s[:20], got, want(s))
print(f"{n} inputs, {bad} differences")
sys.exit(1 if bad else 0)
