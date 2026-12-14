import io
from pathlib import Path
import runpy
import tarfile
from tempfile import TemporaryDirectory
import unittest


HERE = Path(__file__).resolve().parent
module = runpy.run_path(str(HERE / "boundary.py"))
inventory = module["inventory"]
changes = module["changes"]
archive_tools = runpy.run_path(str(HERE / "release.py"))["archive_tools"]
sha = module["upgrade"]["sha"]


def manifest(base, paths, listing):
    listing.write_text("".join(sha(p) + "  " + str(p.relative_to(base)) + "\n" for p in sorted(paths)))


def package(work, *, edit=None):
    source = work / "source"
    source.mkdir()
    for name in ("hol/check.py", "hol/checkall.py", "hol/roundtrip.py", "docs/user.md", "hol/abi.go"):
        path = source / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(name)
    manifest(source, [p for p in source.rglob("*") if p.is_file()], work / "source.sha256")
    for platform, prefix in module["KITS"].items():
        kit = work / prefix
        (kit / "bin").mkdir(parents=True)
        for tool in module["TOOLS"] | ({"pel-cpu"} if platform == "macos" else set()):
            path = kit / "bin" / tool
            path.write_text(platform + tool)
            path.chmod(0o755)
        for src in source.rglob("*"):
            if src.is_file() and src.suffix != ".go":
                file = kit / module["SHARE"] / src.relative_to(source)
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(src.read_bytes())
        if platform == "macos":
            path = kit / module["GUEST"]
            path.parent.mkdir(parents=True)
            path.write_text("linuxpel-verify")
            path.chmod(0o755)
        if edit:
            edit(platform, kit)
        manifest(kit, [p for p in kit.rglob("*") if p.is_file()], kit / "SHA256SUMS")
        archive_tools(kit, work / ("pel-tools-" + platform + "-arm64.tar.gz"))
    files = {str(p.relative_to(work)): p for p in work.rglob("*") if p.is_file() and source not in p.parents}
    hashes = {k: sha(p) for k, p in files.items()}
    return files, hashes, {"sources": hashes["source.sha256"]}


class Packages(unittest.TestCase):
    def test_every_shared_source(self):
        with TemporaryDirectory() as tmp:
            data = package(Path(tmp))
            before = inventory(data)
            rows, shared, summary = before
            self.assertEqual((len(rows), len(shared)), (5, 4))
            self.assertEqual((summary["source_files"], summary["shared_files"]), (5, 4))
            self.assertEqual(changes(before, before)["changes"], {})
            data[0]["source.sha256"].write_text("rewritten manifest")
            with self.assertRaisesRegex(ValueError, "source manifest"):
                inventory(data)

    def test_repacked(self):
        def omit(path):
            path.unlink()
            if not any(path.parent.iterdir()):
                path.parent.rmdir()

        def tamper(path):
            path.write_text("different")

        for name, action, reason in [
            ("share/pel/docs/user.md", omit, "shared files differ"),
            ("share/pel/hol/roundtrip.py", tamper, "installation source"),
            ("share/pel/hol/check.py", omit, "missing verifier"),
            ("share/pel/extra", tamper, "installation source"),
            ("extra", tamper, "installation source"),
            ("bin/alias", tamper, "set of tools"),
            ("bin/pel-prover", omit, "set of tools"),
            (module["GUEST"], tamper, "Linux verifier"),
            ("bin/pel-check", lambda p: p.chmod(0o644), "permissions"),
        ]:
            with self.subTest(name=name), TemporaryDirectory() as tmp:
                data = package(Path(tmp), edit=lambda platform, kit: action(kit / name) if platform == "macos" else None)
                with self.assertRaisesRegex(ValueError, reason):
                    inventory(data)

    def test_archives(self):
        with TemporaryDirectory() as tmp:
            files, hashes, facts = package(Path(tmp))
            key = "pel-tools-linux-arm64.tar.gz"
            item = "pel-tools-linux-arm64/bin/pel"
            for variant, reason in [
                ("duplicate", "duplicate"), ("empty", "incomplete"), ("symlink", "unexpected file"),
                ("corrupt", "content differs"), ("mode", "permissions"), ("extra", "unexpected file")
            ]:
                with self.subTest(variant=variant):
                    with tarfile.open(files[key], "w:gz") as output:
                        if variant != "empty":
                            info = output.gettarinfo(str(files[item]), arcname=item)
                            info.mode = 0o755
                            content = files[item].read_bytes()
                            if variant == "extra":
                                info.name += ".extra"
                            if variant == "symlink":
                                info.type = tarfile.SYMTYPE
                                info.linkname = "pel-prover"
                                info.size = 0
                            if variant == "corrupt":
                                content = b"X" * len(content)
                            if variant == "mode":
                                info.mode = 0o4755
                            output.addfile(info, io.BytesIO(content))
                            if variant == "duplicate":
                                output.addfile(info, io.BytesIO(content))
                    hashes[key] = sha(files[key])
                    with self.assertRaisesRegex(ValueError, reason):
                        inventory((files, hashes, facts))

    def test_change_coverage(self):
        old = {"hol/abi.go": "a", "hol/check.py": "b", "prover/theories/base.thy": "c",
               "hol/roundtrip.py": "d", "unknown": "e"}
        new = dict(old)
        new["hol/abi.go"] = "z"
        del new["prover/theories/base.thy"]
        new["prover/theories/new.thy"] = "e"
        report = changes((old, {"hol/check.py", "hol/roundtrip.py"}, {}),
                         (new, {"hol/check.py", "unknown"}, {}))["changes"]
        self.assertEqual(report["go_checker_and_receiver"]["hol/abi.go"]["previous"], "a")
        self.assertNotIn("python_replay", report)
        self.assertIsNone(report["model_and_theories"]["prover/theories/base.thy"]["candidate"])
        self.assertIsNone(report["model_and_theories"]["prover/theories/new.thy"]["previous"])
        self.assertIs(report["translation_and_delivery"]["hol/roundtrip.py"]["installed_after"], False)
        self.assertIs(report["other"]["unknown"]["installed_before"], False)
        self.assertIs(report["other"]["unknown"]["installed_after"], True)


if __name__ == "__main__":
    unittest.main()
