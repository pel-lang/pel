import glob, os, re, sys

root = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(root, "build")
stats = sys.argv[1] if len(sys.argv) > 1 else ""
log = sys.argv[2] if len(sys.argv) > 2 else ""
secs = {}
if stats and os.path.exists(stats):
    for line in open(stats):
        m = re.match(r"\./build/(\w+)_body\.lib secs=([0-9.]+) made=(\d+) trace=(\d+)", line)
        if m:
            secs[m.group(1)] = (float(m.group(2)), int(m.group(3)), int(m.group(4)))
path = {}
if log and os.path.exists(log):
    for line in open(log):
        m = re.match(r"\s+(\w+): (separation logic|old path|error)", line)
        if m:
            path[m.group(1)] = {"separation logic": "new", "old path": "old", "error": "none"}[m.group(2)]
FULL = {"get", "put", "tm_hash", "mm_slot", "closing", "is_name", "header", "kw", "line_end", "tok_end", "skip_sp", "clean", "num"} | {"kw%d" % i for i in range(1, 9)}
rows, tot = [], [0, 0, 0, 0.0, 0, 0]
for f in sorted(glob.glob(os.path.join(root, "*.pel"))):
    name = os.path.basename(f)[:-4]
    text = open(f).read()
    lines = [l for l in text.split("\n") if l.strip()]
    head = text.split("\n{")[0]
    contract = len([l for l in head.split("\n")[1:] if l.strip()])
    hints = 0
    for m in re.finditer(r"\n(\s+)(invariant|decreases)(.*?)\n\s*\{", text[len(head):], re.S):
        hints += 1 + m.group(3).count("\n")
    hints += len(re.findall(r"^\s*assert ", text, re.M))
    code = 0
    cp = os.path.join(out, name + "_code.thy")
    if os.path.exists(cp):
        m = re.search(r"define pel_%s_code =(.*?);\n" % name, open(cp).read(), re.S)
        code = 4 * m.group(1).count("Cons (") if m else 0
    s, made, trace = secs.get(name, (0.0, 0, 0))
    kind = "full" if name in FULL else "structural"
    rows.append((name, len(lines), contract, hints, code, s, trace, path.get(name, "?"), kind))
    for i, v in enumerate((len(lines), contract, hints, s, code, trace)):
        tot[i] += v
print("| function | lines | contract | hints | code bytes | body proof s | body trace bytes | path | contract kind |")
print("|---|---|---|---|---|---|---|---|---|")
for r in rows:
    print("| %s | %d | %d | %d | %d | %.1f | %d | %s | %s |" % r)
print("| **total (%d)** | %d | %d | %d | %d | %.1f | %d | | |" % (len(rows), tot[0], tot[1], tot[2], tot[4], tot[3], tot[5]))
