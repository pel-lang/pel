import random, struct, subprocess, sys
sys.dont_write_bytecode = True

def fir(h, x):
    out = []
    for q in range(len(x) - 3):
        acc = 0.0
        for n in range(4):
            acc = acc + h[n] * x[q + n]
        out.append(acc)
    return out

def bits(v): return struct.pack('<d', v)

def special(r):
    k = r.randrange(8)
    if k == 0: return r.choice([0.0, -0.0, float('inf'), float('-inf'), float('nan'), 5e-324, -5e-324, 1.7976931348623157e308, 2.2250738585072014e-308])
    if k == 1: return struct.unpack('<d', struct.pack('<Q', r.getrandbits(64)))[0]
    if k == 2: return r.uniform(-1, 1) * 10.0 ** r.randrange(-320, 308)
    return r.uniform(-1000, 1000)

r = random.Random(3)
cases = bad = 0
for i in range(300):
    n = r.choice([0, 1, 3, 4, 5, 8, 64, 500])
    h = [special(r) for _ in range(4)]
    x = [special(r) for _ in range(n)]
    data = b''.join(bits(v) for v in h + x) + bytes(r.randrange(8) if i % 3 == 0 else 0)
    if i % 50 == 0:
        data = data[:r.randrange(64)]
        h, x = [], []
    got = subprocess.run([sys.argv[1]], input=data, capture_output=True).stdout
    want = b''.join(bits(v) for v in fir(h, x)) if len(data) >= 64 else b''
    cases += 1
    bad += got != want
print(f'{cases} inputs, {bad} differences from IEEE double arithmetic on this CPU')
sys.exit(1 if bad else 0)
