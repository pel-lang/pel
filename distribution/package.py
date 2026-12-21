from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parents[1]
VERSION = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]["package"]["version"]
RELEASE = runpy.run_path(str(ROOT / "hol/release.py"))
sha = RELEASE["sha"]


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def notices(tools):
    rust = Path(output("rustc", "--print", "sysroot")) / "share/doc/rust"
    go = Path(output("go", "env", "GOROOT"))
    target = tools / "share/pel/licenses"
    target.mkdir()
    shutil.copyfile(rust / "COPYRIGHT-library.html", target / "rust-library.html")
    license_file = go / "LICENSE" if (go / "LICENSE").is_file() else go.parent / "LICENSE"
    shutil.copyfile(license_file, target / "go.txt")
    with (tools / "SHA256SUMS").open("a") as manifest:
        for path in sorted(target.iterdir()):
            manifest.write(f"{sha(path)}  {path.relative_to(tools)}\n")


def package(dest):
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("build the macOS arm64 package on Apple silicon")
    if output("git", "status", "--porcelain"):
        raise SystemExit("package a clean checkout")
    dest.mkdir(parents=True)
    source = dest / f"pel-{VERSION}.tar.gz"
    archive = dest / f"pel-{VERSION}-macos-arm64.tar.gz"
    script = dest / "install.sh"
    subprocess.run(["git", "archive", "--format=tar.gz", f"--prefix=pel-{VERSION}/",
                    "-o", source, "HEAD"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as work:
        tools = Path(work) / "pel-tools"
        subprocess.run(["sh", "hol/install.sh", tools], cwd=ROOT, check=True)
        notices(tools)
        sysroot = output("rustc", "--print", "sysroot").encode() + b"/lib/rustlib/"
        for binary in sorted((tools / "bin").iterdir()):
            if sysroot in binary.read_bytes():
                raise SystemExit(f"{binary.name} contains the local Rust toolchain path")
            subprocess.run(["codesign", "--verify", "--strict", binary], check=True)
        RELEASE["archive_tools"](tools, archive)
    template = (ROOT / "distribution/install.sh.in").read_text()
    script.write_text(template.replace("@VERSION@", VERSION).replace("@SHA256@", sha(archive)))
    sums = "".join(f"{sha(p)}  {p.name}\n" for p in (source, archive, script))
    (dest / "SHA256SUMS").write_text(sums)
    print(sums, end="")


if __name__ == "__main__":
    package(Path(sys.argv[1]).resolve())
