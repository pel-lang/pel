import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parents[1]
VERSION = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]["package"]["version"]


def test_install(release, work):
    script = (release / "install.sh").read_bytes()
    archive = release / f"pel-{VERSION}-macos-arm64.tar.gz"
    subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=release, check=True)
    home = work / "user home"
    home.mkdir()
    root = home / ".pel"
    tools = root / "current"
    env = {"HOME": str(home), "PATH": "/usr/bin:/bin"}

    def install(*args, error=None):
        result = subprocess.run(["/bin/sh", "-s", "--", *args], input=script, env=env, cwd=work,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if error is None:
            assert result.returncode == 0, result.stderr
        else:
            assert result.returncode != 0 and error in result.stderr, result.stderr
        assert not list(root.glob(".install*"))

    bad = work / "corrupt.tar.gz"
    bad.write_bytes(b"invalid tar")
    install("--archive", bad, error=b"SHA-256 mismatch")
    assert not root.exists()
    install("--archive", archive)
    original = tools.readlink()
    install()
    assert tools.readlink() == original
    assert list(home.iterdir()) == [root]
    assert {p.name for p in root.iterdir()} == {"current", original.name}

    previous = root / ("pel-0.0.0-" + "0" * 64)
    tools.unlink()
    (root / original).rename(previous)
    receipt = previous / ".pel-release"
    receipt.write_text(receipt.read_text().replace(original.name, previous.name))
    tools.symlink_to(previous.name)
    install("--archive", bad, error=b"SHA-256 mismatch")
    assert tools.resolve() == previous.resolve()
    install("--archive", archive)
    assert tools.readlink() == original and not previous.exists()

    def pel(*args):
        return subprocess.check_output(["pel", *args], env=env, cwd=work)

    env["PATH"] = str(tools / "bin")
    assert pel("--version").strip() == f"pel {VERSION}".encode()
    for tool in ("pel-check", "pel-verify"):
        assert subprocess.check_output([tool, "--version"], env=env).startswith(f"{tool} {VERSION} ".encode())
    hello = work / "hello"
    shutil.copytree(tools / "share/pel/examples/upcase", hello)
    pel("build", "hello")
    assert subprocess.check_output([hello / "build/hello"], input=b"Hello, Pel!\n", env=env) == b"HELLO, PEL!\n"
    assert b"program_traces" in pel("report", "hello")
    env["PATH"] += f":{Path(sys.executable).parent}:/usr/bin:/bin"
    proposal = json.loads(pel("review", "hello", "--json"))
    pel("approve", "hello", "--expect", proposal["proposed_lock_sha256"])
    pel("build", "hello")
    pel("policy", "hello", "-o", "reviewed.json")
    pel("pack", "hello", "-o", "hello.pack")
    receipt = subprocess.check_output([tools / "bin/pel-verify", "hello.pack", "--policy", "reviewed.json",
                                       "--extract", "checked.elf", "--json"], cwd=work, env={"PATH": "/nonexistent"})
    assert json.loads(receipt)["verified"]
    assert (work / "checked.elf").read_bytes() == (hello / "build/hello.linux").read_bytes()

    license_file = tools / "share/pel/LICENSE"
    saved = license_file.read_bytes()
    license_file.write_bytes(b"edited")
    install("--uninstall", error=b"have changed")
    assert license_file.read_bytes() == b"edited"
    license_file.write_bytes(saved)
    extra = tools / "mine"
    extra.touch()
    install("--uninstall", error=b"unexpected files")
    assert extra.exists()
    extra.unlink()
    untouched = root / "unrelated"
    untouched.touch()
    install("--uninstall")
    install("--uninstall")
    assert list(root.iterdir()) == [untouched]
    tools.symlink_to(hello)
    install("--uninstall", error=b"unexpected installation link")
    assert hello.is_dir() and tools.is_symlink()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        test_install(Path(sys.argv[1]).resolve(), Path(work))
    print("Installer, upgrade, standalone verification and uninstall passed")
