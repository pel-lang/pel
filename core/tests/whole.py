import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Session, choose_native

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
PROGRAMS = {
    "term_admit": ("terms", ()),
    "term_derive": ("terms", ()),
    "trace_read": ("trace", ()),
    "trace_names": ("trace", ()),
    "trace_begin": ("replay", ("terms", "trace")),
    "trace_check": ("replay", ("terms", "trace")),
}


def main():
    parser = argparse.ArgumentParser(
        description="Prove the large programs as one linked image each"
    )
    parser.add_argument("names", nargs="*", default=list(PROGRAMS))
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    parser.add_argument("--python", action="store_true", help="replay in Python too")
    parser.add_argument("--pel", action="store_true", help="check with holcheck too")
    parser.add_argument(
        "--records", action="store_true", help="check with holrecords, for large proofs"
    )
    parser.add_argument("--no-cache", action="store_true", help="search every proof")
    args = parser.parse_args()
    checker = ROOT / "hol/check.py" if args.python else None
    store = {"cache": None} if args.no_cache else {}
    examples = CORE / "examples"
    store["native"] = choose_native(args)
    with Session(args.bin, ROOT / "prover/theories", checker, **store) as session:
        for name in args.names:
            file, used = PROGRAMS[name]
            used = tuple((examples / f"{x}.pel").read_bytes() for x in used)
            source = (examples / f"{file}.pel").read_bytes()
            made = session.check(session.choose(source, name, used))
            asked = [
                "OK",
                *["Python"] * args.python,
                *["Pel"] * (args.pel or args.records),
            ]
            if not all(made[key] for key in asked):
                raise SystemExit(f"{name} was not accepted")
            keys = ("Bytes", "Files", "Steps", "Image", "PreparationMs", "SourceMs")
            keys += ("MachineMs", "ReplayMs", "PythonMs", "PelMs", "TotalMs")
            print(name, *(f"{k}={made[k]}" for k in keys if k in made), flush=True)


if __name__ == "__main__":
    main()
