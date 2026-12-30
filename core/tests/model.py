import contextlib
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify

THEORIES = verify.ROOT / "prover/theories"
ACCEPTED = Path(__file__).with_name("model.txt")
PROVED = {"theorem", "proof", "qed"}
CHOSEN = {"specify", "typedef"}
MEANING = CHOSEN | {"datatype", "define", "inductive", "primrec"}


def statements(text):
    starts = list(re.finditer(r"^([a-z]+)\b", text, re.M))
    for m, after in zip(starts, [*starts[1:], None]):
        end = after.start() if after else len(text)
        yield m[1], " ".join(text[m.start() : end].split())


def meaning(theories=THEORIES):
    rows, proved = [], {}
    for part, inputs in verify.theory_files(theories, verify.MODEL):
        for word, text in (s for data in inputs for s in statements(data.decode())):
            if word == "theorem":
                proved[text.split(":")[0].split()[1]] = text
            elif word in MEANING:
                name = text.replace("(", " ").split()[1].strip(":")
                if word in CHOSEN:
                    text += proved.get(text.strip(";").split()[-1], "")
                rows.append(f"{part} {word} {name} {hashlib.sha256(text.encode()).hexdigest()[:16]}")
            elif word not in PROVED:
                raise ValueError(f"{part}: unknown statement '{word}'")
    return rows


def cache_pins():
    program = verify.ROOT / "target/release/pel-prover"
    worker = verify.Worker(program, "--worker", "--preload", str(len(verify.MODEL)))
    with contextlib.closing(worker), verify.workplace() as store:
        prover = verify.Prover(worker, store)
        proofs, pins = [], {}
        for name, texts in verify.theory_files(THEORIES, verify.MODEL):
            proof, hit = prover.build(name, proofs, texts)
            if hit:
                raise RuntimeError(f"expected a fresh proof of {name}")
            pins[name] = {".lib": verify.stamp(proof.library), ".holproof": proof.sha, "key": proof.key}
            proofs.append(proof)
        return pins


if __name__ == "__main__":
    if sys.argv[1:] == ["--cache-pins"]:
        print(json.dumps(cache_pins(), indent=2, sort_keys=True))
    elif sys.argv[1:] == ["--accept"]:
        ACCEPTED.write_text("\n".join(meaning()) + "\n")
    else:
        sys.exit("usage: python3 core/tests/model.py --cache-pins | --accept")
