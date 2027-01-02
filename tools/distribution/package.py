import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import posixpath
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import zlib


MAC = "aarch64-apple-darwin"
LINUX = "aarch64-unknown-linux-gnu"
TOOLS = ("pel-compiler", "pel-core", "pel-prover", "pel-receive", "pel-accept")
IDENTITY = "target/release/toolchain.json"
MANIFEST = "MANIFEST.json"
LIMIT = 128 << 20
EXAMPLES = {
    "cat": "main.pel",
    "count": "main.pel README.md",
    "deframe": "main.pel README.md",
    "denul": "main.pel compact.peli README.md",
    "digits": "main.pel ascii.peli output.peli README.md",
    "dircmp": "main.pel names.pel diff.pel output.pel quote.peli README.md",
    "indexed_file": "main.pel archive.pel README.md",
    "kv": "main.pel resp.pel snapshot.pel entry_end.peli compact.peli ping.peli README.md",
    "kv_dump": "main.pel pel.paths README.md",
    "location": "main.pel after.peli advance.peli refine.peli reference/steps.pel reference/count.peli README.md",
    "mailidx": "main.pel classify.peli README.md",
    "packet": "main.pel load16.peli load16.pel",
    "phnum": "main.pel phnum.peli README.md",
    "records": "main.pel marks.peli pop.peli README.md",
    "relief": "main.pel grid.pel sweep.pel best.pel report.pel candidate_key.peli hills.hgt README.md",
    "reverse_lines": "main.pel lines.pel",
    "schedule": "main.pel graph.pel plan.pel wire.pel extend_path.peli README.md",
    "size_diff": "main.pel difference.peli elf.pel macho.pel table.pel README.md",
    "squeeze": "main.pel transfer.pel README.md",
    "store": "main.pel record_size.peli first_difference.peli README.md",
    "tail_bytes": "main.pel README.md",
    "waveidx": "main.pel roles.pel roles.peli README.md",
    "zipstat": "main.pel directory.pel entry_end.peli README.md",
}
GROUPS = {
    "lib/*.pel": """bufio byte_map clock_id.linux clock_id.macos digits directories
        directory_entries.linux directory_entries.macos file file_flags.linux file_flags.macos
        hash_map io option ordering pool priority process result ring sequence slice tcp tcp_flags.linux tcp_flags.macos
        time vector""",
    "core/lib/*.pel": """arena args byte_map byte_pool byte_set bytes delimited files named
        numbers ordered packed packed_batch sequence slab streams tcp_service""",
    "core/system/*.pel": "linux macos",
    "core/examples/*.pel": """btree_page cache digits double exact halfway limbs log nearest
        pool powers row scan score server store table xxhash""",
    "core/*.py": """activity application call_plan cli component composition contract definitions
        edits fastest goals lines objects obligations offer page_plan pel program proved
        stack_plan switches unneeded verify workplace""",
    "core/author/*.py": """arithmetic bookends call_window capacity classifier classifier_run compose compute counts coverage decision_sites discover dispatch entered events evidence expression_sites
        execution handoff hol invoke joined lineage linked lookup lookup_run lookup_sites loop_sites packed_read page_call page_memory pages pipeline prefix_map process projection prologue retained retained_code returning
        scopes single source_chain span splice stack_moves statement table_cells table_law transfer unmap watch window window_piece""",
    "core/check/*.py": "linked native replay still submission",
    "prover/theories/*.thy": "bool num tree arith pel borrow arm machine decoding packed",
    "core/proof/*.thy": """adapter blocks bookends bridge bytes calls capacity compare confined counts
        deliver deliver_layout dispatch dispatch_return effects entry equal execution fold foreign frames handoff invoke join_layout lanes layout ledger length_path
        lifetimes locations mappings masks modules packing page_call page_memory page_size pages
        partition pass_input pipeline prefix reads reduction regions release_status relocation replies reserved retained retained_access retained_stack routing run_call run_frame run_pair run_pass run_setup run_span scopes
        search settle setup signals slice_span stack_moves stages stores tables target transfer unmap wrapper writes""",
    "core/proof/calm/*.thy": "front page runs start",
    "core/proof/threads/*.thy": """grants local late alone access over over2 still steps tied
        invariant apart joined words moving hold block dead word still2 roomy kid kid2 stops
        rules lead lead2 give take kin owes crew crew2 gang kin2 step low step2 together bounds
        claim drives sole glue yard supply desk shift ghost watch weave tent args team run room
        whole order doors seat piece""",
    "target/release/*": " ".join(TOOLS),
    "licenses/go/*": "LICENSE PATENTS",
    "licenses/rust/*": "COPYRIGHT-library.html licenses/MIT.txt licenses/Apache-2.0.txt",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inventory(target, version, identity):
    require(target in (MAC, LINUX), "unsupported target")
    match = re.fullmatch(r"([0-9]+)\.([0-9]+)\.([0-9]+)(?:-[a-zA-Z0-9.-]+)?", version)
    require(match, "invalid version")
    paths = {
        "LICENSE", "bin/pel", "docs/distribution.md", "tools/distribution/package.py",
        "hol/check.py", "core/checks.c", "core/fastest.c", "core/proof/threads/order.txt",
        "core/examples/checker/logic.trace", "target/release/built.txt",
    }
    for pattern, names in GROUPS.items():
        for name in names.split():
            paths.add(pattern.replace("*", name))
    system, native = ("macos", "image.bin") if target == MAC else ("linux", "holrecords")
    for name in ("SHA256SUMS", native):
        paths.add(f"core/examples/checker/proved/{system}/{name}")
    if tuple(map(int, match.groups())) >= (0, 2, 0):
        paths.update((IDENTITY, "README.md", "docs/collections.md", "docs/programming.md", "docs/replay.md", "core/proof/model.json"))
        paths.update({
            "core/examples/advance.pel", "core/examples/find_from.pel",
            "core/examples/copy_bytes.pel", "core/examples/copy_bytes/interface.peli",
            "core/examples/read_value/main.pel", "core/examples/read_value/interface.peli",
            "lib/contracts/remaining_ms.peli", "lib/contracts/slice_equal_u8.peli",
        })
        for app, names in EXAMPLES.items():
            paths.update(f"examples/{app}/{name}" for name in names.split())
    elif identity:
        paths.add(IDENTITY)
    return paths


def mode(name):
    if name == "bin/pel" or name.endswith("/holrecords") or name.startswith("target/release/pel-"):
        return 0o755
    return 0o644


def digest(data):
    return hashlib.sha256(data).hexdigest()


def describe(files, target, version):
    wanted = inventory(target, version, IDENTITY in files)
    different = wanted.symmetric_difference(files)
    require(not different, f"unexpected or missing files: {sorted(different)}")
    sums = {path: digest(data) for path, data in files.items()}
    tools = {name: sums["target/release/" + name] for name in TOOLS}
    for name in TOOLS:
        data = files["target/release/" + name]
        if target == MAC:
            valid = data[:8] == bytes.fromhex("cffaedfe0c000001") and data[12:16] == b"\2\0\0\0"
        else:
            valid = (data[:7] == b"\x7fELF\2\1\1" and data[16:20] in (b"\2\0\xb7\0", b"\3\0\xb7\0"))
        require(valid, f"{name} is not an executable for {target}")
    revision, stamp = files["target/release/built.txt"].decode().split()
    require(re.fullmatch(r"(?:unknown|[0-9a-f]{7,40}\+?)", revision), "invalid source revision")
    expected = digest(bytes.fromhex(tools["pel-core"] + tools["pel-prover"]))
    require(stamp == expected, "built.txt does not match the compiler and prover")
    if IDENTITY in files:
        identity = json.loads(files[IDENTITY])
        require(identity == dict(version=version, revision=revision, tools=tools),
                "toolchain.json does not match the version, revision and binaries")
    info = dict(format=1, target=target, version=version, sha256=sums)
    return (json.dumps(info, sort_keys=True, indent=2) + "\n").encode()


def tree(target, version):
    return f"pel-{version}-{target}"


def archive(files, prefix):
    memory = io.BytesIO()
    with tarfile.open(fileobj=memory, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for path, data in sorted(files.items()):
            item = tarfile.TarInfo(f"{prefix}/{path}")
            item.mode = mode(path)
            item.size = len(data)
            tar.addfile(item, io.BytesIO(data))
    return memory.getvalue()


def read_archive(path):
    with gzip.open(path, "rb") as src:
        plain = src.read(LIMIT + 1)
    require(len(plain) <= LIMIT, "oversized archive")
    files = {}
    total = 0
    with tarfile.open(fileobj=io.BytesIO(plain), mode="r:") as tar:
        for member in tar:
            total += member.size
            require(member.type == tarfile.REGTYPE and 0 <= member.size and total <= LIMIT,
                    f"invalid member {member.name}")
            _, sep, path = member.name.partition("/")
            require(sep and path not in files, f"duplicate or invalid path {member.name}")
            files[path] = tar.extractfile(member).read()
    return files, plain


def read_directory(root):
    files, folders = {}, set()
    total = 0
    for path in root.rglob("*"):
        name = path.relative_to(root).as_posix()
        meta = path.lstat()
        if stat.S_ISDIR(meta.st_mode):
            folders.add(name)
            continue
        total += meta.st_size
        require(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1 and total <= LIMIT,
                f"unexpected file {name}")
        permissions = stat.S_IMODE(meta.st_mode)
        require(permissions & ~mode(name) == 0 and permissions & 0o700 == mode(name) & 0o700,
                f"unexpected permissions on {name}")
        files[name] = path.read_bytes()
    parents = {str(p) for name in files for p in Path(name).parents if str(p) != "."}
    require(folders == parents, "unexpected directory")
    return files


def check_links(files):
    pages = {name: data.decode() for name, data in files.items() if name.endswith(".md")}
    titles = {name: {s.lower().replace(" ", "-") for s in re.findall(r"^#+ (.+)$", body, re.M)}
              for name, body in pages.items()}
    count = 0
    for name, body in pages.items():
        prose = re.sub(r"```.*?```|`[^`]*`", "", body, flags=re.S)
        for link in re.findall(r"\]\(([^)\n]+)\)", prose):
            if link.startswith("https://"):
                continue
            path, _, anchor = link.partition("#")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(name), path)) if path else name
            require(target in files and (not anchor or anchor in titles.get(target, set())), f"{name}: missing {link}")
            count += 1
    return count


def check(path):
    if path.is_dir():
        files, plain = read_directory(path), None
    else:
        files, plain = read_archive(path)
    saved = files.pop(MANIFEST)
    details = json.loads(saved)
    target, version = details["target"], details["version"]
    require(saved == describe(files, target, version), "files differ from MANIFEST.json")
    check_links(files)
    name = tree(target, version)
    if plain is not None:
        files[MANIFEST] = saved
        require(plain == archive(files, name), "archive metadata or layout differs")
    print(f"{name} checked {len(details['sha256'])} files")


def licenses():
    def tool(*command):
        env = dict(os.environ, GOTOOLCHAIN="local")
        return Path(subprocess.check_output(command, text=True, env=env).strip())

    go = tool("go", "env", "GOROOT")
    rust = tool("rustc", "--print", "sysroot") / "share/doc/rust"
    for name in ("LICENSE", "PATENTS"):
        src = go / name
        yield "licenses/go/" + name, src if src.exists() else go.parent / name
    for name in GROUPS["licenses/rust/*"].split():
        yield "licenses/rust/" + name, rust / name


def offline(name, text):
    if name == "README.md":
        return text.replace("](../", "](")
    if name == "docs/distribution.md":
        return text.split("\n## Build an archive", 1)[0]
    if name in ("docs/programming.md", "docs/replay.md"):
        links = {
            "install.md": "distribution.md",
            "build-obligations.md": "../README.md#build-reports",
            "start.md#a-program-that-reads-its-input": "../README.md#build-reports",
            "../compiler/providers.md": "../README.md#scoped-resources",
            "../compiler/src/arm64/platform.rs": "distribution.md",
            "../core/README.md#trust-boundary": "../README.md#trust-boundary",
            "../core/check/format.md": "../README.md#portable-replay",
            "../core/check/README.md": "../README.md#trust-boundary",
            "../examples/location": "../examples/location/README.md",
            "../examples/phnum": "../examples/phnum/README.md",
            "../examples/indexed_file/": "../examples/indexed_file/README.md",
            "../examples/size_diff": "../examples/size_diff/README.md",
            "../examples/tail_bytes/": "../examples/tail_bytes/README.md",
        }
        for path, local in links.items():
            text = text.replace(f"]({path})", f"]({local})")
        text = text.replace("](../compiler/README.md#", "](../README.md#")
        text = text.replace("examples/cat -- README.md", "examples/cat -- examples/cat/main.pel")
    return text.replace("repository root", "directory containing your copy of `examples`")


def package(output):
    root = Path(__file__).resolve().parents[2]
    require(platform.machine() in ("arm64", "aarch64"), "package on an AArch64 host")
    if sys.platform == "darwin":
        target = MAC
    else:
        require(sys.platform == "linux" and (os.confstr("CS_GNU_LIBC_VERSION") or "").startswith("glibc "),
                "expected macOS or GNU/Linux")
        target = LINUX
    cargo = (root / "Cargo.toml").read_text()
    section = cargo.partition("[workspace.package]")[2].partition("[")[0]
    found = re.search(r'^version\s*=\s*"([^"]+)"', section, re.MULTILINE)
    require(found, "missing workspace package version")
    version = found.group(1)
    paths = inventory(target, version, (root / IDENTITY).exists())
    sources = {name: root / name for name in paths}
    if "README.md" in sources:
        sources["README.md"] = root / "docs/offline.md"
    sources.update(licenses())
    files = {}
    for name, path in sorted(sources.items()):
        require(not path.is_symlink() and path.is_file(), f"missing or linked input {path}")
        data = path.read_bytes()
        files[name] = offline(name, data.decode()).encode() if name.endswith(".md") else data
    files[MANIFEST] = describe(files, target, version)
    name = tree(target, version)
    output.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output) as stage:
        path = Path(stage) / (name + ".tar.gz")
        with path.open("wb") as out, gzip.GzipFile(fileobj=out, filename="", mode="wb", mtime=0) as zipped:
            zipped.write(archive(files, name))
        check(path)
        checksum = f"{digest(path.read_bytes())}  {path.name}\n"
        sums = path.with_suffix(".gz.sha256")
        sums.write_text(checksum)
        path.replace(output / path.name)
        sums.replace(output / sums.name)
        print(checksum, end="")


def main():
    command = argparse.ArgumentParser(description="Pack a native Pel build or check a fresh distribution.")
    choice = command.add_mutually_exclusive_group(required=True)
    choice.add_argument("--output", type=Path, metavar="DIR", help="write the archive and SHA-256 sidecar")
    choice.add_argument("--check", type=Path, metavar="PATH", help="check the archive or pristine extracted folder")
    args = command.parse_args()
    try:
        if args.check:
            check(args.check)
        else:
            package(args.output)
    except (OSError, ValueError, KeyError, TypeError, EOFError, zlib.error,
            tarfile.TarError, subprocess.CalledProcessError) as exc:
        command.error(str(exc))


if __name__ == "__main__":
    main()
