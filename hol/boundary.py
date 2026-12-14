import hashlib
from pathlib import Path
import runpy
import tarfile


HERE = Path(__file__).resolve().parent
upgrade = runpy.run_path(str(HERE / "upgrade.py"))
require = upgrade["require"]
KITS = {"macos": "pel-tools", "linux": "pel-tools-linux-arm64"}
SHARE = "share/pel/"
GUEST = SHARE + "linux-arm64/pel-verify"
TOOLS = {"pel", "pel-check", "pel-prover", "pel-verify"}


def archive(path, prefix, files, known):
    seen = set()
    directories = {str(p) for name in known for p in Path(name).parents if str(p) != "."}
    try:
        with tarfile.open(path, "r|gz") as stream:
            for item in stream:
                name = item.name
                require(name not in seen, f"duplicate entry in {prefix} archive: {name}")
                seen.add(name)
                if item.isdir():
                    require(name in directories and item.mode == 0o755 and item.size == 0,
                            f"unexpected directory in {prefix} archive: {name}")
                    continue
                require(name in known and item.isfile() and item.size == files[name].stat().st_size,
                        f"unexpected file in {prefix} archive: {name}")
                key = name[len(prefix) + 1:]
                tool = key.startswith("bin/") or key == GUEST
                require(item.mode == (0o755 if tool or files[name].stat().st_mode & 0o111 else 0o644),
                        f"unexpected permissions for {name}")
                with stream.extractfile(item) as data:
                    require(hashlib.file_digest(data, "sha256").hexdigest() == known[name],
                            "archive content differs for " + name)
    except (tarfile.TarError, EOFError) as exc:
        raise ValueError("invalid distribution " + prefix) from exc
    require(seen == directories | known.keys(), "incomplete archive " + prefix)


def installation(platform, sources, files, hashes):
    prefix = KITS[platform]
    members = {p: h for p, h in hashes.items() if p.startswith(prefix + "/")}
    listing = prefix + "/SHA256SUMS"
    manifest = upgrade["manifest"](files[listing].read_text())
    require({prefix + "/" + p: h for p, h in manifest.items()} == {p: h for p, h in members.items() if p != listing},
            "internal package manifest differs for " + prefix)
    tools = {p[4:]: h for p, h in manifest.items() if p.startswith("bin/")}
    require(tools.keys() == TOOLS | ({"pel-cpu"} if platform == "macos" else set()),
            "wrong set of tools in " + prefix)
    payload = {}
    for name, digest in manifest.items():
        if name.startswith("bin/") or name == GUEST and platform == "macos":
            continue
        relative = name.removeprefix(SHARE)
        require(name.startswith(SHARE) and digest == sources.get(relative), "unmatched installation source " + name)
        payload[relative] = digest
    require({"hol/check.py", "hol/checkall.py", "hol/roundtrip.py"} <= payload.keys(), "missing verifier sources")
    archive(files[f"pel-tools-{platform}-arm64.tar.gz"], prefix, files, members)
    return tools, payload


def inventory(release):
    files, hashes, facts = release
    source = files["source.sha256"]
    require(upgrade["sha"](source) == hashes["source.sha256"] == facts["sources"], "source manifest changed")
    listing = upgrade["manifest"](source.read_text())
    host, shared = installation("macos", listing, files, hashes)
    guest, linux = installation("linux", listing, files, hashes)
    require(shared == linux, "shared files differ between macOS and Linux")
    require(hashes.get(KITS["macos"] + "/" + GUEST) == guest["pel-verify"], "bundled Linux verifier differs")
    return listing, shared, dict(source_sha256=facts["sources"], source_files=len(listing),
                                 shared_files=len(shared), macos=host, linux=guest)


def group(name):
    path = Path(name)
    if name.startswith("hol/") and name.endswith(".go") and not name.endswith("_test.go"):
        return "go_checker_and_receiver"
    if name in {"hol/check.py", "hol/checkall.py", "hol/guard.py"}:
        return "python_replay"
    if name in {"hol/roundtrip.py", "hol/receiver.py", "hol/application.py", "hol/library.py"}:
        return "translation_and_delivery"
    if name == "hol/model.names" or name.startswith("prover/theories/") or path.suffix == ".thy":
        return "model_and_theories"
    if name.startswith(("hol/src/", "prover/src/", "kernel/")):
        return "logic_and_prover"
    if name.startswith(("lib/", "pel/", "optimizer/", "digest/")) and path.suffix in {".rs", ".pel", ".peli"}:
        return "compiler_and_libraries"
    if path.name in {"Cargo.toml", "Cargo.lock", "build.rs"} or path.suffix == ".sh":
        return "build"
    return "other"


def changes(before, after):
    prior, installed, previous = before
    current, shipped, candidate = after
    groups = {}
    for name in sorted(prior.keys() | current.keys()):
        old, new = prior.get(name), current.get(name)
        first, last = name in installed, name in shipped
        if old != new or first != last:
            groups.setdefault(group(name), {})[name] = dict(previous=old, candidate=new, installed_before=first,
                                                           installed_after=last)
    return dict(previous=previous, candidate=candidate, changes=groups)
