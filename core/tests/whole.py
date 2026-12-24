import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import page
import program
from verify import NATIVE_ROOMS, RECORD_ROOMS, SYSTEM, Session, choose_native, imports

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
PROGRAMS = {
    "term_admit": "terms",
    "term_derive": "terms",
    "trace_read": "trace",
    "trace_names": "trace",
    "trace_begin": "replay",
    "trace_check": "replay",
    "holrecords": "holrecords",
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
    parser.add_argument(
        "--page", action="store_true", help="end with the theorem that a stranger reads"
    )
    parser.add_argument("--system", choices=("macos", "linux"), default=SYSTEM)
    parser.add_argument("--no-cache", action="store_true", help="search every proof")
    args = parser.parse_args()
    checker = ROOT / "hol/check.py" if args.python else None
    store = {"cache": None} if args.no_cache else {}
    examples = CORE / "examples"
    store["native"] = choose_native(args)
    with Session(args.bin, ROOT / "prover/theories", checker, **store) as session:
        for name in args.names:
            path = examples / f"{PROGRAMS[name]}.pel"
            source = session.choose(path.read_bytes(), name, imports(path, args.system))
            ends = args.page and name == "holrecords"
            code, more = b"", {}
            if ends and args.system == "linux":
                with tempfile.TemporaryDirectory() as folder:
                    file = Path(folder) / name
                    program.build(path, name, "linux", file, NATIVE_ROOMS | RECORD_ROOMS)
                    code = file.read_bytes()[program.HEAD :]
                more["image"] = code[page.STARTED :]
            if ends:
                front = args.system, code[: page.STARTED]
                more["policy"] = page.page(*front)
                more["proof"] = page.proof(*front) + page.APPLIES[args.system]
            made = session.check(source, **more)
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
        print(session.line())


if __name__ == "__main__":
    main()
