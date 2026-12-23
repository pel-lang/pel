import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Session

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
PROGRAMS = {
    "term_admit": ("terms", ()),
    "trace_check": ("replay", ("terms", "trace")),
}


def main():
    parser = argparse.ArgumentParser(
        description="Prove the large programs as one linked image each"
    )
    parser.add_argument("names", nargs="*", default=list(PROGRAMS))
    parser.add_argument("--bin", type=Path, default=ROOT / "target/release")
    parser.add_argument("--python", action="store_true", help="replay in Python too")
    parser.add_argument("--no-cache", action="store_true", help="search every proof")
    args = parser.parse_args()
    checker = ROOT / "hol/check.py" if args.python else None
    store = {"cache": None} if args.no_cache else {}
    examples = CORE / "examples"
    with Session(args.bin, ROOT / "prover/theories", checker, **store) as session:
        for name in args.names:
            file, used = PROGRAMS[name]
            used = tuple((examples / f"{x}.pel").read_bytes() for x in used)
            source = (examples / f"{file}.pel").read_bytes()
            made = session.check(session.choose(source, name, used))
            if not made["OK"] or args.python and not made["Python"]:
                raise SystemExit(f"{name} was not accepted")
            keys = ("Bytes", "Files", "Steps", "Image", "PreparationMs", "SourceMs")
            keys += ("MachineMs", "ReplayMs", "PythonMs", "TotalMs")
            print(name, *(f"{k}={made[k]}" for k in keys if k in made), flush=True)


if __name__ == "__main__":
    main()
