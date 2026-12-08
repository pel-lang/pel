import glob, os, re, struct, subprocess, sys

root = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(root, "..", ".."))
proj = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else root
out = os.path.join(proj, "build")
prover = os.path.join(repo, "target", "release", "pel-prover")
pel = os.path.join(repo, "target", "release", "pel")
names = sorted(os.path.basename(f)[:-4] for f in glob.glob(os.path.join(proj, "*.pel")))
sources = "".join(open(os.path.join(proj, n + ".pel")).read() for n in names)
for lib in sorted(glob.glob(os.path.join(out, "*_code.lib"))):
    n = os.path.basename(lib)[:-9]
    if n not in names and re.search(r"\b%s\(" % n, sources):
        names.append(n)


def callees(name):
    path = os.path.join(out, name + "_body.thy")
    if not os.path.exists(path) or "--source" in sys.argv:
        if not os.path.exists(os.path.join(proj, name + ".pel")):
            return []
        text = open(os.path.join(proj, name + ".pel")).read()
        body = text[text.index("\n{"):]
        found = set(re.findall(r"\b([a-z_0-9]+)\(", body)) & set(names)
        return sorted(found - {name}) + ([name] if name in found else [])
    text = open(path).read()
    m = re.search(r"theorem pel_%s_contract:(.*?)\nproof" % name, text, re.S)
    stated = m.group(1)
    if "==>" not in stated:
        return []
    premise = stated.split("==> meet")[0]
    at = premise.find("(q + pel_%s_size)" % name)
    if at < 0:
        return []
    return re.findall(r"pel_(\w+?)_specd?\b", premise[at:])


def machine(names):
    uses = []
    for n in names:
        for lib in open(os.path.join(out, n + "_code.uses")).read().split():
            if lib not in uses:
                uses.append(lib)
    args = [prover]
    for lib in uses:
        args += ["--use", lib]
    for n in names:
        args += ["--use", os.path.join(out, n + "_code.lib")]
    thy = os.path.join(out, "link_bytes.thy")
    open(thy, "w").write("theorem link_bytes: T\nproof simp qed\n")
    args.append(thy)
    for n in names:
        args += ["--bytes", "pel_%s_machine" % n, os.path.join(out, n + ".bin")]
    args += ["--export", os.path.join(out, "link_bytes.holproof")]
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("pel-prover: " + (r.stdout + r.stderr)[-400:])
    return {n: open(os.path.join(out, n + ".bin"), "rb").read() for n in names}


def branch(frm, to):
    return struct.pack("<I", 0x14000000 | (((to - frm) // 4) & 0x3FFFFFF))


SELECT = struct.pack("<III", 0xB4000067, 0xD10004E7, 0x14000002)

code = machine(names)
kids = {n: callees(n) for n in names}
order = ["main"] + [n for n in names if n != "main"]
place, at = {}, 0
for n in order:
    place[n] = at
    k = len(kids[n])
    at += len(code[n]) + (0 if k == 0 else 16 * (k - 1) + 4)
image = bytearray()
for n in order:
    assert len(image) == place[n]
    image += code[n]
    k = len(kids[n])
    for i, kid in enumerate(kids[n]):
        if i + 1 < k:
            image += SELECT
        image += branch(len(image), place[kid])
bin_path = os.path.join(out, "linked.bin")
open(bin_path, "wb").write(image)
exe = os.path.join(out, os.path.basename(os.path.abspath(proj)) + ".unproved")
shape = "arena" if "heap" in open(os.path.join(proj, "main.pel")).read().split("{")[0] else "split"
r = subprocess.run([pel, "exe", bin_path, exe, shape], capture_output=True, text=True)
print(r.stdout + r.stderr, end="")
edges = sum(len(v) for v in kids.values())
print("linked %d functions, %d call edges, %d bytes of code (%d bytes of it selectors and branches) -> %s" % (len(names), edges, len(image), len(image) - sum(len(c) for c in code.values()), exe))
