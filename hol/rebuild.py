import argparse
import json
import math
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
upgrade = runpy.run_path(str(HERE / "upgrade.py"))
archive = runpy.run_path(str(HERE / "release.py"))["archive_tools"]
inventory = runpy.run_path(str(HERE / "benchwork.py"))["inventory"]
sha, require, measure = upgrade["sha"], upgrade["require"], upgrade["measure"]
KITS = {"macos": "pel-tools", "linux": "pel-tools-linux-arm64"}
BINARIES = {"pel", "pel-prover", "pel-check", "pel-verify"}
VERSIONS = {"rustc": ("rustc", "--version"), "cargo": ("cargo", "--version"),
            "go": ("go", "version"), "python": (sys.executable, "--version")}


def snapshot(root, listing, dest):
    files = upgrade["manifest"](listing.read_text())
    dest.mkdir()
    for name, key in files.items():
        source = upgrade["check_file"](root, name, key)
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        target.chmod(0o755 if source.stat().st_mode & 0o111 else 0o644)
        require(sha(target) == key, "source changed during copy " + name)
    return files


def environment(work, jobs):
    env = {k: v for k, v in os.environ.items() if k in
           {"HOME", "PATH", "USER", "LOGNAME", "TMPDIR", "RUSTUP_HOME", "SDKROOT", "DEVELOPER_DIR"}}
    env.update(CARGO_TARGET_DIR=str(work / "src" / "target"), CARGO_HOME=str(work / "cargo"),
               CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS=str(jobs), CARGO_INCREMENTAL="0",
               GOENV="off", GOFLAGS="-p=" + str(jobs), GOMAXPROCS=str(jobs), GOCACHE=str(work / "go"),
               GOMODCACHE=str(work / "modules"), GOPROXY="off", GOTOOLCHAIN="local")
    return env


def installation(work, kit, known):
    base = work / KITS[kit]
    expected = {n.removeprefix(base.name + "/"): v for n, v in known.items() if n.startswith(base.name + "/")}
    paths = list(base.rglob("*"))
    require(base.is_dir() and not base.is_symlink() and all(not p.is_symlink() and (p.is_file() or p.is_dir())
            for p in paths), "unexpected installed file")
    actual = {p.relative_to(base).as_posix(): sha(p) for p in paths if p.is_file()}
    binaries = {n[4:]: v for n, v in actual.items() if n.startswith("bin/")}
    require(binaries.keys() == BINARIES | ({"pel-cpu"} if kit == "macos" else set()), "wrong set of installed tools")
    internal = upgrade["manifest"]((base / "SHA256SUMS").read_text())
    require(internal == {k: v for k, v in actual.items() if k != "SHA256SUMS"}, "invalid new installation manifest")
    name = f"pel-tools-{kit}-arm64.tar.gz"
    package = work / name
    archive(base, package)
    changed = {k: actual.get(k) for k in sorted(expected.keys() | actual.keys()) if expected.get(k) != actual.get(k)}
    return dict(files=len(actual), tools=binaries, manifest=actual["SHA256SUMS"], bytes=package.stat().st_size,
                expected=known[name], rebuilt=sha(package), different=changed)


def build(data, args, work, output, retained):
    files, hashes, facts = retained
    result = json.loads(files["result.json"].read_bytes())
    data["release"] = facts
    require(facts["sources"] == args.source_sha256, "different source manifest")
    root = work / "src"
    listing = snapshot(args.source.resolve(strict=True), files["source.sha256"], root)
    data["sources"] = len(listing)
    env = environment(work, args.jobs)
    tools = {k: subprocess.check_output(command, cwd=root, env=env, text=True).splitlines()[0]
             for k, command in VERSIONS.items()}
    data["toolchains"] = tools
    require(tools == {k: result["toolchains"][k] for k in tools}, "toolchain versions differ")
    for kit, name in KITS.items():
        flags = ["--linux-arm64"] if kit == "linux" else []
        command = ["sh", "hol/install.sh", *flags, work / name]
        print("building", kit, flush=True)
        cost = measure(command, log=output / (kit + ".log"), env=env, cwd=root)
        data["costs"][kit] = cost
        require(cost["status"] == 0, "installation failed for " + kit)
        record = data["kits"][kit] = installation(work, kit, hashes)
        print(kit, record["files"], "files,", len(record["different"]), "differ,", record["rebuilt"], flush=True)
    upgrade["contents"](root, listing)
    require(sha(args.release.resolve() / "SHA256SUMS") == args.manifest_sha256, "retained manifest changed")


def validate(data, facts, hashes):
    require(data["schema"] == "pel-rebuild-1" and data["passed"] is True and data["release"] == facts
            and data["kits"].keys() == data["costs"].keys() == KITS.keys()
            and type(data["sources"]) is int and data["sources"] > 0
            and type(data["jobs"]) is int and 1 <= data["jobs"] <= 64, "incomplete rebuild")
    for kit, name in KITS.items():
        cost = data["costs"][kit]
        require(type(cost["status"]) is int and cost["status"] == 0 and
                all(type(cost[k]) in (int, float) and math.isfinite(cost[k]) and cost[k] > 0
                    for k in ("wall_s", "cpu_s", "peak_mib", "maxrss_mib"))
                and all(type(cost[k]) in (int, float) and math.isfinite(cost[k]) and cost[k] >= 0
                        for k in ("user_s", "system_s", "group_rss_mib"))
                and cost["peak_mib"] == max(cost["group_rss_mib"], cost["maxrss_mib"])
                and type(cost["samples"]) is int and cost["samples"] > 0
                and abs(cost["user_s"] + cost["system_s"] - cost["cpu_s"]) < .000002, "missing rebuild measurements")
        row = data["kits"][kit]
        tools = {p.removeprefix(name + "/bin/"): key for p, key in hashes.items() if p.startswith(name + "/bin/")}
        key = "archive_sha256" if kit == "macos" else "linux_archive_sha256"
        require(tools.keys() == BINARIES | ({"pel-cpu"} if kit == "macos" else set())
                and row["tools"] == tools and row["manifest"] == hashes[name + "/SHA256SUMS"]
                and type(row["files"]) is int and type(row["bytes"]) is int and row["bytes"] > 0
                and row["files"] == sum(p.startswith(name + "/") for p in hashes)
                and row["different"] == {} and row["rebuilt"] == row["expected"] == facts[key],
                "different rebuilt installation or archive for " + kit)
    require(data["kits"]["linux"]["tools"]["pel-verify"] == hashes["pel-tools/share/pel/linux-arm64/pel-verify"],
            "different Linux verifier")


def audit(data, retained):
    files, hashes, facts = retained
    validate(data, facts, hashes)
    report = json.loads(files["result.json"].read_bytes())
    require(data["toolchains"] == {k: report["toolchains"][k] for k in VERSIONS}
            and data["sources"] == len(upgrade["manifest"](files["source.sha256"].read_text())),
            "source tree or toolchains differ")
    for kit in KITS:
        require(data["kits"][kit]["bytes"] == files[f"pel-tools-{kit}-arm64.tar.gz"].stat().st_size,
                "wrong archive size")


def main():
    parser = argparse.ArgumentParser(description="Rebuild a trusted source snapshot and compare both installation archives.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--release", required=True, type=Path)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--source-sha256", required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    require(1 <= args.jobs <= 64, "invalid build jobs")
    retained = upgrade["inspect_release"](args.release.resolve(strict=True), args.manifest_sha256)
    output = args.output.resolve()
    output.mkdir(parents=True)
    data = dict(schema="pel-rebuild-1", passed=False, jobs=args.jobs, costs={}, kits={})
    try:
        with tempfile.TemporaryDirectory(prefix="rebuild-", suffix=".noindex", dir=output) as folder:
            work = Path(folder)
            try:
                build(data, args, work, output, retained)
            finally:
                data["scratch"] = inventory(work)
        audit(dict(data, passed=True), retained)
        data["passed"] = True
    finally:
        (output / "result.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"Rebuild failed: {error}")
