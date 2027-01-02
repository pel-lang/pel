import functools
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = (("pel-core", "switches"), ("pel-prover", "--switches"))
BINARIES = ("pel-compiler", "pel-core", "pel-prover", "pel-accept", "pel-receive")
SOURCES = ("compiler/src", "compiler/Cargo.toml", "lib", "core/Cargo.toml", "core/fingerprint", "core/src", "core/proof", "core/check", "prover", "hol", "digest", "logic", "Cargo.toml", "Cargo.lock")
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


def ask(folder, tools=TOOLS):
    rows = {}
    for tool, word in tools:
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
    extra = {key for key in os.environ if key.startswith("PEL_")} - SETTINGS
    if not extra:
        return PASSED
    known = names(folder)
    strange = sorted(extra - known)
    if strange:
        raise Unknown(
            f"unknown setting {', '.join(strange)}: neither the tools in {folder} nor their scripts read it. "
            "If a switch is new, build again with core/build.sh"
        )
    return known | PASSED


def environment(folder):
    kept = check(folder)
    return {k: v for k, v in os.environ.items() if not k.startswith("PEL_") or k in kept}


def stamp(folder):
    paths = [Path(folder) / tool for tool, _ in TOOLS]
    return hashlib.sha256(b"".join(hashlib.sha256(p.read_bytes()).digest() for p in paths)).hexdigest()


def commit(folder, expected=None):
    try:
        found, made = (Path(folder) / "built.txt").read_text().split()
        return found if made == (expected or stamp(folder)) else "not built with core/build.sh"
    except (OSError, ValueError):
        return "not built with core/build.sh"


def report(stored, rows, revision):
    set_to = [f"{name}={seen}" for name, (usual, seen) in rows.items() if seen != usual]
    return f"run: {', '.join(set_to) or 'no switches'}; compiler {revision}; stored answers {stored}"


def line(folder, stored):
    check(folder)
    return report(stored, ask(folder), commit(folder))


class Watch:
    def __init__(self, folder, compiler, hashes):
        self.folder = folder
        self.files = (compiler, folder / "pel-core", folder / "pel-prover", folder / "pel-receive")
        self.hashes = (hashes[0], *hashes[:3])
        self.expected = hashlib.sha256(bytes.fromhex(hashes[0] + hashes[1])).hexdigest()
        self.observed = None

    def identity(self):
        return tuple((s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns) for s in (path.stat() for path in self.files))

    def observe(self, workers, opening=False):
        check(self.folder)
        files = self.identity()
        key = files, tuple(w.process for w in workers), tuple(os.environ.get(k) for k in sorted(names(self.folder)))
        if opening or key != self.observed:
            for path, expected in zip(self.files, self.hashes, strict=True):
                if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                    raise Unknown(f"{path.name} changed, restart this check")
            compiler = ask(self.folder, TOOLS[:1])
            prover = ask(self.folder, TOOLS[1:])
            if not compiler or not prover or self.identity() != files:
                raise Unknown("could not confirm the tools, restart this check")
            if any(w.settings.get(k) != os.environ.get(k) for k in prover for w in workers):
                raise Unknown("prover settings changed, restart this check")
            self.rows = compiler | prover
            self.observed = key

    def line(self, stored):
        return report(stored, self.rows, commit(self.folder, self.expected))


def begin(folder, stored):
    try:
        print(line(folder, "allowed" if stored else "off"), file=sys.stderr, flush=True)
    except Unknown as e:
        sys.exit(str(e))


def record(folder):
    found = os.environ.get("PEL_COMMIT", "")
    if not found and (ROOT / ".git").exists():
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
    return found


def binary_hashes(folder):
    return {name: hashlib.sha256((folder / name).read_bytes()).hexdigest() for name in BINARIES}


def record_toolchain(folder):
    version = (ROOT / "Cargo.toml").read_text().split("[workspace.package]", 1)[1].split("[", 1)[0]
    version = re.search(r'^version\s*=\s*"([^"]+)"', version, re.MULTILINE)[1]
    identity = dict(version=version, revision=record(folder), tools=binary_hashes(folder))
    temp = folder / f"toolchain.{os.getpid()}"
    temp.write_text(json.dumps(identity, indent=2, sort_keys=True) + "\n")
    temp.replace(folder / "toolchain.json")


def version(folder):
    if any(not (folder / name).is_file() for name in BINARIES):
        return "pel, tools missing. Reinstall Pel or run sh core/build.sh"
    try:
        info = json.loads((folder / "toolchain.json").read_bytes())
        number = info["version"]
        revision = info["revision"]
        if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-[a-zA-Z0-9.-]+)?", number):
            raise ValueError
        if not re.fullmatch(r"(?:unknown|[0-9a-f]{7,40}\+?)", revision):
            raise ValueError
        tools = binary_hashes(folder)
        if info["tools"] != tools:
            return "pel, tools changed since build. Reinstall Pel or run sh core/build.sh"
    except (KeyError, ValueError, TypeError, OSError):
        return "pel, build metadata unavailable. Reinstall Pel or run sh core/build.sh"
    identity = hashlib.sha256("".join(tools.values()).encode()).hexdigest()[:16]
    source = f", commit {revision}" if revision != "unknown" else ""
    return f"pel {number} (build {identity}{source})"


if __name__ == "__main__":
    folder = ROOT / "target/release"
    record_toolchain(folder) if sys.argv[1:] == ["--built"] else begin(folder, True)
