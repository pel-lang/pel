import argparse
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from package import EXAMPLES, IDENTITY, MANIFEST, check, check_links, digest, package, read_archive, read_directory, require


def links(root):
    files = read_directory(root)
    print(f"checked {check_links(files)} local links")
    for target in ("not-here.md", "docs/replay.md#missing-heading", "../README.md"):
        try:
            check_links(files | {"trial.md": f"[See more]({target})".encode()})
        except ValueError as error:
            require(target in str(error), f"unexpected link failure for {target}")
        else:
            raise ValueError(f"accepted missing link {target}")


def help_paths(kit, run):
    names = set(re.findall(r"^  pel (\S+) ", run(kit, "pel", "--help").decode(), re.M))
    require(names, "missing command list")
    for name in sorted(names):
        text = run(kit, "pel", name, "--help").decode()
        require("current directory" in text and "Pel root" in text,
                f"missing input path guidance for {name}")
        examples = re.findall(r"^  pel .+", text, re.M)
        require(examples, f"no examples for {name}")
        outputs = set()
        for line in examples:
            words = shlex.split(line)
            for option, word in zip(words, words[1:]):
                path = Path(word)
                if option in ("--out", "-o", "--objects"):
                    outputs.add(path)
                elif "/" in word or option == "verify" or (path.suffix and option not in ("--symbol", "--keep-call")):
                    require(not path.is_absolute() and ".." not in path.parts, f"external path in {line}")
                    require((kit / path).exists() or any(path.is_relative_to(p) for p in outputs),
                            f"{name} help needs {path}")
        if outputs:
            require("outside the installation" in text, f"missing output path guidance for {name}")
    print(f"checked examples in {len(names)} help pages")


def library_paths(kit, project):
    guide = (kit / "docs/programming.md").read_text()
    for command in re.findall(r"^pel .+", guide.replace("\\\n", " "), re.M):
        if "lib/contracts/" not in command:
            continue
        for word in shlex.split(command):
            if "lib/contracts/" in word:
                path = project / word.replace("${kit:-.}", str(kit))
                require(path.is_file(), f"missing declaration in {command}")


def previous_checker(output, archive):
    files, _ = read_archive(archive)
    manifest = files[MANIFEST]
    checker = output / "previous.py"
    checker.write_bytes(files["tools/distribution/package.py"])

    def validate(path):
        if path.is_dir():
            require((path / MANIFEST).read_bytes() == manifest, "previous manifest changed")
        result = subprocess.run([sys.executable, "-ISB", checker, "--check", path], capture_output=True)
        require(result.returncode == 0, result.stderr.decode())
        print(result.stdout.decode(), end="")

    return validate


def install(output, dest, archive, previous=False):
    if archive is None:
        package(output)
        archive, = output.glob("*.tar.gz")
    else:
        output.mkdir()
    checksum = digest(archive.read_bytes())
    require(archive.with_suffix(".gz.sha256").read_text() == f"{checksum}  {archive.name}\n", "wrong checksum")
    validate = previous_checker(output, archive) if previous else check
    validate(archive)
    subprocess.run(["tar", "-xzf", archive, "-C", output], check=True)
    folder, = (p for p in output.iterdir() if p.is_dir())
    folder.rename(dest)
    validate(dest)
    return checksum, validate


def changes(kit, validate):
    original = kit.parent / "original"
    for name in ("README.md", "examples/packet/load16.peli", "target/release/pel-compiler"):
        path = kit / name
        path.rename(original)
        path.write_bytes(original.read_bytes() + b"!")
        path.chmod(original.stat().st_mode)
        try:
            validate(kit)
        except ValueError as error:
            expected = "toolchain.json" if name.endswith("pel-compiler") else "MANIFEST.json"
            require(expected in str(error), f"unexpected refusal for {name}: {error}")
        else:
            raise ValueError(f"accepted changed {name}")
        original.replace(path)
    validate(kit)


def exercise(root, upgrade=None):
    first, second = root / "Pel tools", root / "New tools"
    old, new = upgrade or (None, None)
    before, check_first = install(root / "one", first, old, previous=old is not None)
    if upgrade:
        changes(first, check_first)
    links(first)
    project, commands = root / "My project", root / "commands"
    author, recipient = root / "Author home", root / "Recipient home"
    cache = root / "Shared cache"
    for folder in (author, recipient, cache):
        folder.mkdir()
    personal = [author / ".profile", cache / "keep", root / "Other files"]
    for path in personal:
        path.write_text(f"Keep {path.name}\n")
    commands.mkdir()
    for name in ("python3", "ld") + (("xcrun",) if sys.platform == "darwin" else ()):
        (commands / name).symlink_to(shutil.which(name))
    shutil.copytree(first / "examples", project / "examples")
    app = Path("examples/packet")
    policy = app / "load16.peli"

    def run(kit, *args, data=b"", status=0, home=author):
        env = dict(PATH=f"{kit}/bin:{commands}" if kit else str(commands), HOME=str(home), TMPDIR=str(root),
                   LC_ALL="C", PEL_WORKERS="1", GOMAXPROCS="1")
        if home == author:
            env["PEL_CACHE"] = str(cache)
        done = subprocess.run(args, env=env, cwd=project, input=data, capture_output=True, timeout=480)
        require(done.returncode == status, f"{args}: {done.stdout[-500:]!r} {done.stderr[-500:]!r}")
        return done.stdout

    version = run(first, "pel", "--version")
    output = run(first, "pel", "run", "examples/reverse_lines", data=b"one\ntwo\n")
    require(output == b"two\none\n", "incorrect line output")
    run(first, "pel", "build", app, "--objects", "objects", "-o", "reader")
    require(run(first, "./reader", data=b"\x05\0hello") == b"hello", "incorrect packet output")
    require(not run(first, "./reader", data=b"\x05\0shorter", status=1), "invalid packet accepted")
    proof = json.loads(run(first, "pel", "check", app, "--component", "load16", "--out", "proof", "--json"))
    require(proof["component"]["accepted"] and proof["program_status"] == "open", "incorrect proof scope")

    def saved():
        paths = personal + [p for p in project.rglob("*") if p.is_file()]
        return {p: (p.stat().st_mode, digest(p.read_bytes())) for p in paths}

    files = saved()
    after, _ = install(root / "two", second, new)
    replacement = run(second, "pel", "--version")
    require(b" (build " in version and b" (build " in replacement, "missing build identity")
    if upgrade:
        tools = [json.loads((kit / IDENTITY).read_bytes())["tools"] for kit in (first, second)]
        require(tools[0] != tools[1] and version != replacement, "upgrade needs two different builds")
    else:
        require(before == after, "non-reproducible archives")
        require(version == replacement, "wrong tool identity")
    print(version.decode().strip(), "->", replacement.decode().strip())
    changes(second, check)
    second = second.rename(root / "Moved tools")
    check(second)
    require(run(second, "pel", "--version") == replacement, "relocation changed the version")
    help_paths(second, run)
    library_paths(second, project)
    for name in EXAMPLES:
        run(second, "pel", "check", "--types", second / "examples" / name)
    command = ("pel", "verify", "proof", policy, "--object", "objects/load16.o", "--program", "reader", "--json")
    checked = json.loads(run(second, *command, "--python", home=recipient))
    require(checked["accepted"] and checked["receipt"]["Python"], "replay failed")
    require(checked["receipt"]["Symbol"] == "load16" and
            checked["receipt"]["Linked"] == digest((project / "reader").read_bytes()), "wrong linked component")
    for key in ("Image", "Interface", "Linked", "Model", "Symbol"):
        require(checked["receipt"][key] == proof["component"]["receipt"][key], f"wrong {key}")
    for kit, shelf, validate in ((first, cache, check_first), (second, recipient / ".cache/pel", check)):
        validate(kit)
        (index,) = (shelf / "model").glob("*/index.json")
        pin = json.loads((kit / "core/proof/model.json").read_bytes())
        require(json.loads(index.read_bytes()) == pin, "model differs from the installed proof digests")
    require(run(first, "pel", "--version") == version, "cannot switch back to the original build")
    require(saved() == files, "upgrade changed user files")
    note = first / "my notes"
    note.write_text("user data\n")
    try:
        check_first(first)
    except ValueError as error:
        require(note.name in str(error), f"unexpected refusal for personal file: {error}")
    else:
        raise ValueError("missed a personal file in the old installation")
    require(note.read_text() == "user data\n", "changed a personal file")
    personal.append(note.rename(author / note.name))
    files = saved()
    check_first(first)
    shutil.rmtree(first)
    output = run(second, "pel", "run", app, data=b"\x05\0hello", home=recipient)
    require(output == b"hello", "replacement needs the original")
    check(second)
    shutil.rmtree(second)
    require(run(None, "./reader", data=b"\x05\0hello") == b"hello", "installed tools needed at runtime")
    require(saved() == files, "removal changed user files")
    print("copied examples, relocation, linked proof and clean removal passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Test the local build or two compatible distribution archives.")
    parser.add_argument("--upgrade", type=Path, nargs=2, metavar=("OLD", "NEW"),
                        help="exercise an upgrade between two trusted archives with checksum files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="Pel test ") as folder:
        exercise(Path(folder).resolve(), args.upgrade)
