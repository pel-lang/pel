import random, subprocess, sys
src = open(sys.argv[1], "rb").read().split(b"\n")
random.seed(int(sys.argv[2]))
N = int(sys.argv[3])
exe = sys.argv[4]
diff = acc = 0
for it in range(N):
    lines = list(src)
    i = random.randrange(1, len(lines) - 1)
    m = random.randrange(6)
    parts = lines[i].split()
    if m == 0 and len(parts) > 1:
        j = random.randrange(1, len(parts))
        if parts[j].isdigit():
            parts[j] = str(max(0, int(parts[j]) + random.choice([-1, 1, -2, 2]))).encode()
        lines[i] = b" ".join(parts)
    elif m == 1:
        del lines[i]
    elif m == 2:
        lines[i], lines[i + 1] = lines[i + 1], lines[i]
    elif m == 3 and len(parts) > 2:
        parts[1], parts[2] = parts[2], parts[1]
        lines[i] = b" ".join(parts)
    elif m == 4:
        parts[0] = random.choice([b"REFL", b"TRANS", b"COMB", b"EQMP", b"DEDUCT", b"ASSUME", b"BETA", b"a", b"l", b"ABS", b"INST"])
        lines[i] = b" ".join(parts)
    else:
        lines = lines[:i]
    data = b"\n".join(lines)
    open(sys.argv[5], "wb").write(data)
    r = subprocess.run([sys.argv[6], sys.argv[5]], capture_output=True, text=True)
    go = r.stdout.startswith("ok")
    mine = subprocess.run([exe], input=data, capture_output=True).stdout
    ok = mine.startswith(b"accepted")
    acc += go
    if ok != go:
        diff += 1
        print("DIFF", it, i, m, "go", go, r.stdout[:120].strip(), "mine", mine, src[i], lines[i] if i < len(lines) else b"")
print("mutations", N, "pel-check accepted", acc, "differences", diff)
