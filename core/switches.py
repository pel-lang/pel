import functools
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = (("pel-core", "switches"), ("pel-prover", "--switches"))
SOURCES = ("core/src", "core/proof", "core/check", "prover", "hol", "digest", "Cargo.toml", "Cargo.lock")
PASSED = {"PEL_CACHE_SIZE", "PEL_WORKERS"}
SETTINGS = PASSED | {
    "PEL_BEFORE",
    "PEL_CACHE",
    "PEL_CHECKER",
    "PEL_COMMIT",
    "PEL_DAILY",
    "PEL_DISK_GB",
    "PEL_EDIT_STREAM",
    "PEL_LONG",
    "PEL_MEMORY_MB",
    "PEL_MODEL",
    "PEL_RANDOM",
    "PEL_SHARED",
    "PEL_TREES",
    "PEL_ZSTD",
}
os.environ.pop("PEL_PARENT", None)


class Unknown(RuntimeError):
    pass


def ask(folder):
    rows = {}
    for tool, word in TOOLS:
        path = Path(folder) / tool
        if not path.exists():
            continue
        done = subprocess.run([path, word], capture_output=True, text=True)
        if done.returncode:
            continue
        for line in done.stdout.splitlines():
            name, usual, seen = line.split("\t")
            rows[name] = (usual, seen)
    return rows


@functools.cache
def names(folder):
    return frozenset(ask(folder))


def check(folder):
    memory = os.environ.get("PEL_MEMORY_GB", "4")
    if not re.fullmatch(r"\d*\.?\d+", memory) or not 0 < float(memory) < 1e6:
        raise Unknown(f"PEL_MEMORY_GB must be a number of gigabytes above 0, not '{memory}'")
    known = names(folder) | SETTINGS
    strange = [key for key in sorted(os.environ) if key.startswith("PEL_") and key not in known]
    if strange:
        raise Unknown(
            f"unknown setting {', '.join(strange)}: neither the tools in {folder} nor their scripts read it. "
            "If a switch is new, build again with core/build.sh"
        )


def environment(folder):
    check(folder)
    kept = names(folder) | PASSED
    return {k: v for k, v in os.environ.items() if not k.startswith("PEL_") or k in kept}


def stamp(folder):
    paths = [Path(folder) / tool for tool, _ in TOOLS]
    return hashlib.sha256(b"".join(hashlib.sha256(p.read_bytes()).digest() for p in paths)).hexdigest()


def commit(folder):
    try:
        found, made = (Path(folder) / "built.txt").read_text().split()
        return found if made == stamp(folder) else "not built with core/build.sh"
    except (OSError, ValueError):
        return "not built with core/build.sh"


def line(folder, stored):
    check(folder)
    set_to = [f"{name}={seen}" for name, (usual, seen) in ask(folder).items() if seen != usual]
    return f"run: {', '.join(set_to) or 'no switches'}; compiler {commit(folder)}; stored answers {stored}"


def begin(folder, stored):
    try:
        print(line(folder, "allowed" if stored else "off"), file=sys.stderr, flush=True)
    except Unknown as e:
        sys.exit(str(e))


def record(folder):
    found = os.environ.get("PEL_COMMIT", "")
    if not found:
        git = ["git", "-C", ROOT]
        try:
            head = subprocess.run([*git, "rev-parse", "--short=8", "HEAD"], capture_output=True, text=True)
            changed = subprocess.run([*git, "status", "--porcelain", "--", *SOURCES], capture_output=True, text=True)
            found = head.stdout.strip() + "+" * bool(changed.stdout.strip())
        except OSError:
            pass
    found = found if re.fullmatch(r"[0-9a-f]{7,40}\+?", found) else "unknown"
    made = Path(folder) / f"built.{os.getpid()}"
    made.write_text(f"{found} {stamp(folder)}\n")
    made.replace(Path(folder) / "built.txt")


if __name__ == "__main__":
    folder = ROOT / "target/release"
    record(folder) if sys.argv[1:] == ["--built"] else begin(folder, True)
