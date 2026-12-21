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
    linux = sys.platform == "linux"
    macos_archive = release / f"pel-{VERSION}-macos-arm64.tar.gz"
    linux_archive = release / f"pel-{VERSION}-linux-arm64.tar.gz"
    archive, other = (linux_archive, macos_archive) if linux else (macos_archive, linux_archive)
    checksum = ["sha256sum"] if linux else ["shasum", "-a", "256"]
    subprocess.run([*checksum, "-c", "SHA256SUMS"], cwd=release, check=True)
    home = work / "user home"
    home.mkdir()
    root = home / ".pel"
    tools = root / "current"
    env = {"HOME": str(home), "PATH": "/usr/bin:/bin"}

    def install(*args, error=None, setup=b""):
        result = subprocess.run(["/bin/sh", "-s", "--", *args], input=setup + script, env=env, cwd=work,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if error is None:
            assert result.returncode == 0, result.stderr
        else:
            assert result.returncode != 0 and error in result.stderr, result.stderr
        assert not list(root.glob(".install*"))

    bad = work / "corrupt.tar.gz"
    bad.write_bytes(b"invalid tar")
    install(setup=b'uname() { if [ "$1" = -s ]; then echo Linux; else echo x86_64; fi; }\n',
            error=b"this preview requires")
    install("--archive", other, error=b"SHA-256 mismatch")
    install("--archive", bad, error=b"SHA-256 mismatch")
    assert not root.exists()
    env["URL"] = f"https://github.com/pel-lang/pel/releases/download/v{VERSION}/{archive.name}"
    env["ARCHIVE"] = str(archive)
    install(setup=b'''curl() {
        while [ "$1" != -o ]; do shift; done
        [ "$3" = "$URL" ] || exit 1
        cp "$ARCHIVE" "$2"
    }
''')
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
    executable = hello / ("build/hello.linux" if linux else "build/hello")
    assert subprocess.check_output([executable], input=b"Hello, Pel!\n", env=env) == b"HELLO, PEL!\n"
    assert b"program_traces" in pel("report", "hello")
    env["PATH"] += f":{Path(sys.executable).parent}:/usr/bin:/bin"
    proposal = json.loads(pel("review", "hello", "--json"))
    pel("approve", "hello", "--expect", proposal["proposed_lock_sha256"])
    pel("build", "hello")
    pel("policy", "hello", "-o", "reviewed.json")
    pel("pack", "hello", "-o", "hello.pack")
    verify = [tools / "bin/pel-verify", "hello.pack", "--policy", "reviewed.json", "--json"]
    receipt = subprocess.check_output([*verify, "--extract", "checked.elf"], cwd=work, env={"PATH": "/nonexistent"})
    assert json.loads(receipt)["verified"]
    assert (work / "checked.elf").read_bytes() == (hello / "build/hello.linux").read_bytes()
    changed = bytearray((work / "checked.elf").read_bytes())
    changed[-1] ^= 1
    (work / "changed.elf").write_bytes(changed)
    rejected = subprocess.run([*verify, "--elf", "changed.elf"], cwd=work, env={"PATH": "/nonexistent"},
                              capture_output=True)
    assert rejected.returncode != 0 and json.loads(rejected.stdout)["verified"] is False
    assert b"supplied ELF differs from the bundle" in rejected.stdout + rejected.stderr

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
