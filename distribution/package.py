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


def package_tools(dest, target):
    archive = dest / f"pel-{VERSION}-{target}.tar.gz"
    flags = ["--linux-arm64"] if target == "linux-arm64" else []
    with tempfile.TemporaryDirectory() as work:
        tools = Path(work) / "pel-tools"
        subprocess.run(["sh", "hol/install.sh", *flags, tools], cwd=ROOT, check=True)
        notices(tools)
        sysroot = output("rustc", "--print", "sysroot").encode() + b"/lib/rustlib/"
        for binary in sorted((tools / "bin").iterdir()):
            if sysroot in binary.read_bytes():
                raise SystemExit(f"{binary.name} contains the local Rust toolchain path")
            if target == "macos-arm64":
                subprocess.run(["codesign", "--verify", "--strict", binary], check=True)
        RELEASE["archive_tools"](tools, archive)
    return archive


def package(dest):
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("build the preview packages on Apple silicon")
    if output("git", "status", "--porcelain"):
        raise SystemExit("package a clean checkout")
    dest.mkdir(parents=True)
    source = dest / f"pel-{VERSION}.tar.gz"
    script = dest / "install.sh"
    subprocess.run(["git", "archive", "--format=tar.gz", f"--prefix=pel-{VERSION}/",
                    "-o", source, "HEAD"], cwd=ROOT, check=True)
    macos = package_tools(dest, "macos-arm64")
    linux = package_tools(dest, "linux-arm64")
    template = (ROOT / "distribution/install.sh.in").read_text()
    script.write_text(template.replace("@VERSION@", VERSION)
                      .replace("@MACOS_SHA256@", sha(macos)).replace("@LINUX_SHA256@", sha(linux)))
    sums = "".join(f"{sha(p)}  {p.name}\n" for p in (source, macos, linux, script))
    (dest / "SHA256SUMS").write_text(sums)
    print(sums, end="")


if __name__ == "__main__":
    package(Path(sys.argv[1]).resolve())
