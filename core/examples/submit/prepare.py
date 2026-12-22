import argparse
from contextlib import closing
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from offer import publish
from verify import Compiler, OUTPUT, ROOT, Prover, Worker, basis

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def prepare(prover, model, out, compiler):
    foundation = model[:3]
    execution, _ = prover.build(
        "execution", foundation, [(CORE / "proof/execution.thy").read_bytes()]
    )
    algebra, _ = prover.build(
        "algebra", [*foundation, execution], [(HERE / "algebra.thy").read_bytes()]
    )
    for proof in (execution, algebra):
        shutil.copyfile(proof.path, out / proof.path.name)
    law, _ = prover.build("law", foundation, [(HERE / "double.thy").read_bytes()])
    example, _ = prover.build(
        "hand",
        [*foundation, law, execution],
        [(HERE / "hand.thy").read_bytes()],
        "applies",
    )
    hand = out / "hand"
    hand.mkdir()
    shutil.copyfile(execution.path, hand / "000.holproof")
    shutil.copyfile(example.path, hand / "001.holproof")
    (hand / "body.bin").write_bytes(bytes.fromhex("410080d2007c019bc0035fd6"))

    (text,) = compiler.render(
        ("policy.thy",),
        "interface",
        (CORE / "examples/copy_bytes/interface.peli").read_bytes(),
        OUTPUT,
    )
    contract, _ = prover.build("copy", foundation, [text])
    reverse, _ = prover.build(
        "backwards",
        [*model, contract],
        [(HERE / "reverse.thy").read_bytes()],
        "applies",
    )
    transfer = out / "reverse"
    transfer.mkdir()
    for i, node in enumerate([*model[3:], reverse]):
        shutil.copyfile(node.path, transfer / f"{i:03}.holproof")
    (transfer / "body.bin").write_bytes(
        bytes.fromhex(
            "e40303aaa40000b4840400d14568643805682438fcffff17e00303aac0035fd6"
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Prepare shared lemmas and a handwritten submission"
    )
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    args = parser.parse_args()
    with publish(args.output) as folder, tempfile.TemporaryDirectory() as tmp:
        with closing(Worker(args.bin / "pel-prover", "--worker")) as worker:
            prover = Prover(worker, Path(tmp))
            prepare(
                prover,
                basis(prover, ROOT / "prover/theories"),
                folder,
                Compiler(args.bin / "pel-core", Path(tmp)),
            )
