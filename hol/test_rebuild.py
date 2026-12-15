import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
subject = runpy.run_path(str(HERE / "rebuild.py"))


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


class RetainedBuilds(unittest.TestCase):
    def test_matches_upgrade_and_candidate(self):
        release = HERE.parent / "experiments/release"
        pairs = sorted(tuple(int(m[1:]) for m in p.stem.removeprefix("upgrade-").split("-"))
                       for p in release.glob("upgrade-*.json"))
        self.assertLessEqual({(76, 83), (83, 84), (84, 85), (85, 86), (86, 87)}, set(pairs))
        for old, new in pairs:
            with self.subTest(version=new):
                result = json.loads((release / f"rebuild-m{new}.json").read_bytes())
                trial = json.loads((release / f"upgrade-m{old}-m{new}.json").read_bytes())
                candidate = json.loads((release / f"candidate-m{new}.json").read_bytes())
                known = dict(trial["releases"]["candidate"])
                self.assertEqual(result["schema"], "pel-rebuild-1")
                self.assertIs(result["passed"], True)
                self.assertGreater(result["sources"], 0)
                self.assertEqual(result["release"]["sources"], candidate["candidate"]["sources"])
                self.assertEqual(result["release"]["manifest_sha256"], candidate["manifests"]["candidate"])
                kits = result["kits"]
                for key, expected in known.pop("tools").items():
                    self.assertEqual(kits["macos"]["tools"][key], expected)
                self.assertEqual(kits["linux"]["tools"]["pel-verify"], known.pop("linux_verifier"))
                self.assertEqual(result["release"], known)
                for platform, kit in kits.items():
                    key = "archive_sha256" if platform == "macos" else "linux_archive_sha256"
                    self.assertEqual(known[key], kit["rebuilt"])
                    self.assertEqual(kit["expected"], kit["rebuilt"])
                    self.assertEqual(kit["different"], {})
                    self.assertEqual(result["costs"][platform]["status"], 0)


class Rebuild(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.work = Path(workspace.name).resolve()
        self.src = self.work / "src"
        self.src.mkdir()
        self.file = self.src / "project"
        self.file.write_text("expected")
        self.listing = self.work / "sources"
        self.listing.write_text(digest("expected") + "  project\n")

    def copy(self):
        return subject["snapshot"](self.src, self.listing, self.work / "output")

    def test_fresh_snapshot(self):
        (self.src / "extra").touch()
        self.file.chmod(0o755)
        self.assertEqual(self.copy(), {"project": digest("expected")})
        target = self.work / "output"
        self.assertEqual(list(target.iterdir()), [target / "project"])
        self.assertEqual((target / "project").read_text(), "expected")
        self.assertTrue((target / "project").stat().st_mode & 0o111)

    def test_reject_modified_source(self):
        self.file.write_text("updated")
        with self.assertRaises(ValueError):
            self.copy()

    def test_reject_link(self):
        self.file.rename(self.work / "outside")
        self.file.symlink_to(self.work / "outside")
        with self.assertRaises(ValueError):
            self.copy()

    def test_reject_parent(self):
        self.listing.write_text(digest("expected") + "  ../project\n")
        with self.assertRaises(ValueError):
            self.copy()

    def test_isolated_caches(self):
        with patch.dict("os.environ", {"RUSTC_WRAPPER": "unexpected", "PEL_FAST": "1", "RUSTFLAGS": "extra",
                                      "GOCACHE": "/unknown", "GOFLAGS": "-x"}):
            env = subject["environment"](self.work, 2)
        for key in ("PEL_FAST", "RUSTFLAGS", "RUSTC_WRAPPER"):
            self.assertNotIn(key, env)
        for key in ("CARGO_HOME", "CARGO_TARGET_DIR", "GOCACHE", "GOMODCACHE"):
            self.assertTrue(Path(env[key]).is_relative_to(self.work))
        self.assertEqual(env["CARGO_NET_OFFLINE"], "true")
        self.assertEqual(env["GOPROXY"], "off")
        self.assertEqual(env["GOFLAGS"], "-p=2")

    def evidence(self):
        tools = {k: k for k in subject["VERSIONS"]}
        report = self.work / "report"
        report.write_text(json.dumps({"toolchains": tools}))
        files = {"source.sha256": self.listing, "result.json": report}
        hashes = {}
        facts = {"sources": digest("project")}
        sample = dict(schema="pel-rebuild-1", passed=True, jobs=1, release=dict(facts), sources=1,
                      toolchains=tools, kits={}, costs={})
        for kit, name in subject["KITS"].items():
            package = f"pel-tools-{kit}-arm64.tar.gz"
            files[package] = self.work / package
            files[package].write_bytes(b"file")
            key = "archive_sha256" if kit == "macos" else "linux_archive_sha256"
            facts[key] = digest(kit)
            binary = {k: digest(kit + k) for k in subject["BINARIES"]}
            if kit == "macos":
                binary["pel-cpu"] = digest("cpu")
                hashes[name + "/share/pel/linux-arm64/pel-verify"] = digest("linuxpel-verify")
            hashes[name + "/SHA256SUMS"] = digest(name)
            hashes.update({name + "/bin/" + k: v for k, v in binary.items()})
            sample["kits"][kit] = dict(files=sum(p.startswith(name + "/") for p in hashes), tools=binary,
                                       manifest=digest(name), expected=digest(kit), rebuilt=digest(kit), different={}, bytes=4)
            sample["costs"][kit] = dict(status=0, cpu_s=2, user_s=1.5, system_s=.5, samples=40,
                                        peak_mib=10, group_rss_mib=10, maxrss_mib=8, wall_s=2)
        sample["release"].update(facts)
        return sample, (files, hashes, facts)

    def test_audit(self):
        data, retained = self.evidence()
        audit = subject["audit"]
        audit(data, retained)
        linux = data["kits"]["linux"]
        mac = data["kits"]["macos"]
        for target, key, value in [
            (data, "passed", False),
            (data["release"], "sources", digest("other")),
            (data, "toolchains", {}),
            (data, "sources", 0),
            (data, "sources", True),
            (data, "jobs", 0),
            (data["costs"]["linux"], "status", 1),
            (data["costs"]["macos"], "user_s", 4),
            (data["costs"]["linux"], "user_s", float("nan")),
            (data["costs"]["linux"], "group_rss_mib", -1),
            (data["costs"]["linux"], "system_s", float("inf")),
            (linux, "files", float(linux["files"])),
            (linux, "bytes", 4.0),
            (linux, "manifest", digest("wrong")),
            (linux, "expected", digest("wrong")),
            (linux, "bytes", 7),
            (linux["tools"], "pel-check", digest("changed")),
            (mac["tools"], "pel", digest("updated")),
            (mac, "files", 1),
            (mac, "different", {"file": None}),
            (mac, "rebuilt", digest("wrong")),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                audit(data, retained)


if __name__ == "__main__":
    unittest.main()
