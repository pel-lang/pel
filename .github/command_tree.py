import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SEPARATE = (
    "core/",
    "benchmarks/feedback/",
    "benchmarks/readers/",
    "benchmarks/submissions/",
)
WORKSPACE = {"core/Cargo.toml", "core/src/lib.rs", "core/src/main.rs"}


def included(path):
    return path in WORKSPACE or not path.startswith(SEPARATE)


def listing():
    raw = subprocess.check_output(["git", "ls-tree", "-rz", "HEAD"])
    entries = []
    for line in raw.split(b"\0"):
        if not line:
            continue
        meta, name = line.split(b"\t", 1)
        mode, kind, oid = meta.decode("ascii").split()
        path = name.decode("utf-8")
        if included(path):
            entries.append((path, mode, kind, oid))
    return entries


def records(entries):
    paths = set()
    for path, mode, kind, oid in sorted(entries):
        if (
            not path
            or path in paths
            or "\0" in path
            or kind != "blob"
            or mode not in ("100644", "100755")
            or not re.fullmatch("[0-9a-f]{40}", oid)
        ):
            raise ValueError("unsupported command input")
        paths.add(path)
        yield f"{mode} {kind} {oid}\t{path}\0".encode()
    if not WORKSPACE <= paths:
        raise ValueError("incomplete workspace")


def identity(entries):
    return hashlib.sha256(b"".join(records(entries))).hexdigest()


def prior(data, tree):
    if data["sha"] != tree or data["truncated"] is not False:
        raise ValueError("incomplete Git tree")
    return identity(
        (item["path"], item["mode"], item["type"], item["sha"])
        for item in data["tree"]
        if item["type"] != "tree" and included(item["path"])
    )


def checkout(destination, expected):
    files = listing()
    if identity(files) != expected:
        raise ValueError("command inputs changed between jobs")
    destination.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        subprocess.run(
            ["git", "update-index", "-z", "--index-info"],
            input=b"".join(records(files)),
            env=env,
            check=True,
        )
        subprocess.run(
            ["git", "checkout-index", "--all", f"--prefix={destination.resolve()}/"],
            env=env,
            check=True,
        )


if __name__ == "__main__":
    checkout(Path(sys.argv[1]), sys.argv[2])
