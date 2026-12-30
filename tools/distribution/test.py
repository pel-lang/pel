import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from package import EXAMPLES, check, digest, package, require


def links(root):
    count = 0
    for page in root.rglob("*.md"):
        prose = re.sub(r"```.*?```|`[^`]*`", "", page.read_text(), flags=re.S)
        for link in re.findall(r"\]\(([^)\n]+)\)", prose):
            if link.startswith("https://"):
                continue
            path, _, anchor = link.partition("#")
            target = (page.parent / path).resolve() if path else page
            require(target.is_relative_to(root) and target.is_file(), f"{page}: missing {link}")
            if anchor:
                titles = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
                require(anchor in {s.lower().replace(" ", "-") for s in titles}, f"{page}: missing {link}")
            count += 1
    print(f"checked {count} local links")


def help_paths(kit, run):
    names = set(re.findall(r"^  pel (\S+) ", run(kit, "pel", "--help").decode(), re.M))
    require(names, "missing command list")
    for name in sorted(names):
        text = run(kit, "pel", name, "--help").decode()
        examples = re.findall(r"^  pel .+", text, re.M)
        require(examples, f"no examples for {name}")
        outputs = set()
        for line in examples:
            words = shlex.split(line)
            for option, word in zip(words, words[1:]):
                path = Path(word)
                if option in ("--out", "-o", "--objects"):
                    outputs.add(path)
                elif "/" in word or path.suffix or option == "verify":
                    require(not path.is_absolute() and ".." not in path.parts, f"external path in {line}")
                    require((kit / path).exists() or any(path.is_relative_to(p) for p in outputs),
                            f"{name} help needs {path}")
    print(f"checked examples in {len(names)} help pages")


def install(output, dest):
    package(output)
    archive, = output.glob("*.tar.gz")
    checksum = digest(archive.read_bytes())
    require(archive.with_suffix(".gz.sha256").read_text() == f"{checksum}  {archive.name}\n", "wrong checksum")
    subprocess.run(["tar", "-xzf", archive, "-C", output], check=True)
    folder, = (p for p in output.iterdir() if p.is_dir())
    folder.rename(dest)
    check(dest)
    return checksum


def changes(kit):
    original = kit.parent / "original"
    for name in ("README.md", "examples/packet/load16.peli", "target/release/pel-compiler"):
        path = kit / name
        path.rename(original)
        path.write_bytes(original.read_bytes() + b"!")
        path.chmod(original.stat().st_mode)
        try:
            check(kit)
        except ValueError as error:
            expected = "toolchain.json" if name.endswith("pel-compiler") else "MANIFEST.json"
            require(expected in str(error), f"unexpected refusal for {name}: {error}")
        else:
            raise ValueError(f"accepted changed {name}")
        original.replace(path)
    check(kit)


def exercise(root):
    first, second = root / "Pel tools", root / "New tools"
    before = install(root / "one", first)
    after = install(root / "two", second)
    require(before == after, "non-reproducible archives")
    links(first)
    changes(second)
    project, commands = root / "My project", root / "commands"
    commands.mkdir()
    for name in ("python3", "ld") + (("xcrun",) if sys.platform == "darwin" else ()):
        (commands / name).symlink_to(shutil.which(name))
    shutil.copytree(first / "examples", project / "examples")
    app = Path("examples/packet")
    policy = app / "load16.peli"

    def run(kit, *args, data=b"", status=0):
        env = dict(PATH=f"{kit}/bin:{commands}", HOME=str(root / ("home " + kit.name)), TMPDIR=str(root), LC_ALL="C")
        Path(env["HOME"]).mkdir(exist_ok=True)
        done = subprocess.run(args, env=env, cwd=project, input=data, capture_output=True, timeout=480)
        require(done.returncode == status, f"{args}: {done.stdout[-500:]!r} {done.stderr[-500:]!r}")
        return done.stdout

    version = run(first, "pel", "--version")
    help_paths(first, run)
    for name in EXAMPLES:
        run(first, "pel", "check", "--types", Path("examples") / name)
    output = run(first, "pel", "run", "examples/reverse_lines", data=b"one\ntwo\n")
    require(output == b"two\none\n", "incorrect line output")
    run(first, "pel", "build", app, "--objects", "objects", "-o", "reader")
    require(run(first, "./reader", data=b"\x05\0hello") == b"hello", "incorrect packet output")
    require(not run(first, "./reader", data=b"\x05\0shorter", status=1), "invalid packet accepted")
    proof = json.loads(run(first, "pel", "check", app, "--component", "load16", "--out", "proof", "--json"))
    require(proof["component"]["accepted"] and proof["program_status"] == "open", "incorrect proof scope")
    require(b" (build " in version and version == run(second, "pel", "--version"), "wrong tool identity")
    command = ("pel", "verify", "proof", policy, "--object", "objects/load16.o", "--program", "reader", "--json")
    checked = json.loads(run(second, *command, "--python"))
    require(checked["accepted"] and checked["receipt"]["Python"], "replay failed")
    for key in ("Image", "Interface", "Linked", "Model", "Symbol"):
        require(checked["receipt"][key] == proof["component"]["receipt"][key], f"wrong {key}")
    for kit in (first, second):
        check(kit)
        shelf = root / ("home " + kit.name) / ".cache/pel/model"
        (index,) = shelf.glob("*/index.json")
        pin = json.loads((kit / "core/proof/model.json").read_bytes())
        require(json.loads(index.read_bytes()) == pin, "model differs from the installed proof digests")
    files = {p: p.read_bytes() for p in project.rglob("*") if p.is_file()}
    shutil.rmtree(first)
    shutil.rmtree(second)
    require(files == {p: p.read_bytes() for p in project.rglob("*") if p.is_file()}, "project changed")
    print("copied examples, linked proof and clean removal passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="Pel test ") as folder:
        exercise(Path(folder).resolve())
