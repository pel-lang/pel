import argparse
import hashlib
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import program
import verify

HOME = verify.HERE / "examples/checker/proved"
FRONT = program.HEAD + 880
ROOMS = (
    ("m", 6425678848, 4, False),
    ("text", 67108864, 1, False),
    ("out", 16777216, 1, False),
    ("told", 23072768, 4, False),
)


def sums(system):
    rows = (HOME / system / "SHA256SUMS").read_text().splitlines()
    return {name: sha for sha, name in (row.split("  ") for row in rows)}


def image(system):
    if system == "linux":
        data = (HOME / system / "holrecords").read_bytes()[FRONT:]
    else:
        data = (HOME / system / "image.bin").read_bytes()
    if hashlib.sha256(data).hexdigest() != sums(system)["image.bin"]:
        raise verify.Rejected(f"the image for {system} is not the proved one")
    return data


def link(system, out):
    body = image(system)
    if system == "linux":
        whole = HOME / system / "holrecords"
        if verify.digest(whole.read_bytes()) != sums(system)["holrecords"]:
            raise verify.Rejected("the file for linux is not the proved one")
        shutil.copy(whole, out)
    else:
        with tempfile.TemporaryDirectory() as folder:
            program.hosted(body, ROOMS, Path(folder), out, system)


def proofs(system, folder):
    found = []
    for name, sha in sums(system).items():
        if not name.endswith(".holproof"):
            continue
        with open(folder / name, "rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != sha:
                raise verify.Rejected(f"{name} is another file than the one in the list")
        piece = name.split("-")[1].startswith("piece")
        found.append(verify.Proof(folder / name, sha, "", (), piece))
    return found


def go(files, place, sha):
    parts = [p for p in files if not p.piece]
    request = {
        "Model": [p.object() for p in parts[:5]],
        "Image": {"Path": str(place), "SHA256": sha},
        "Pieces": [p.object() for p in files if p.piece],
    }
    request.update({k: p.object() for k, p in zip(verify.ROLES, parts[5:], strict=True)})
    worker = verify.Worker(verify.ROOT / "target/release/pel-receive", "--serve")
    try:
        worker.receive(request)
    finally:
        worker.close()


def check(system, folder, checkers):
    data = image(system)
    sha = verify.digest(data)
    files = proofs(system, folder)
    with tempfile.TemporaryDirectory() as work:
        place = Path(work) / "image.bin"
        place.write_bytes(data)
        for name in checkers:
            if name == "go":
                go(files, place, sha)
            elif name == "python":
                verify.check_again(verify.ROOT / "hol/check.py", files, place, sha)
            else:
                host = Path(work) / "holrecords"
                link(verify.SYSTEM, host)
                verify.check_native(host, files, place, sha)
            print(f"{name}: accepted for the image {sha}", flush=True)


def main():
    parser = argparse.ArgumentParser(description="The proof checker as the bytes that were proved")
    parser.add_argument("action", choices=("link", "check"))
    parser.add_argument("place", type=Path, help="the program to write, or the unpacked proof")
    parser.add_argument("--system", choices=("macos", "linux"), default=verify.SYSTEM)
    parser.add_argument("--with", dest="checkers", default="go", help="go, python, holrecords")
    args = parser.parse_args()
    try:
        if args.action == "link":
            link(args.system, args.place)
        else:
            check(args.system, args.place, args.checkers.split(","))
    except (verify.Rejected, verify.Undecided, subprocess.CalledProcessError, OSError) as e:
        sys.exit(f"refused: {e}")


if __name__ == "__main__":
    main()
