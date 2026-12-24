import contextlib
import importlib
import re
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "core"))
verify = importlib.import_module("verify")

if len(sys.argv) < 3:
    sys.exit("usage: check.py PROVER OUT|- [LAST]")
program, out = Path(sys.argv[1]), Path(sys.argv[2])
names = (HERE / "order.txt").read_text().split()
if len(sys.argv) > 3:
    names = names[: names.index(sys.argv[3]) + 1]
with (
    tempfile.TemporaryDirectory() as d,
    contextlib.closing(verify.Worker(program, "--worker")) as worker,
):
    prover = verify.Prover(worker, Path(d), limit=len(names) + 100)
    proofs = list(verify.basis(prover, ROOT / "prover/theories"))
    for name in names:
        text = (HERE / f"{name}.thy").read_bytes()
        shown = re.findall(r"^theorem (\w+)", text.decode(), re.M)[-2:]
        start = time.perf_counter()
        try:
            node, _ = prover.build(name, proofs, [text], *shown)
        except verify.Rejected as e:
            sys.exit(str(e))
        proofs.append(node)
        print(f"{name}: proved in {time.perf_counter() - start:.2f} s")
    if str(out) != "-":
        out.mkdir(parents=True, exist_ok=True)
        for old in out.glob("*.holproof"):
            old.unlink()
        for i, p in enumerate(proofs):
            (out / f"{i:03}-{p.path.name}").write_bytes(p.path.read_bytes())
