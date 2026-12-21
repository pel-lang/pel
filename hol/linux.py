import argparse
import base64
import ctypes
import errno
import hashlib
import json
import os
from pathlib import Path
import plistlib
import runpy
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CLONE = getattr(ctypes.CDLL(None, use_errno=True), "clonefile", None) if sys.platform == "darwin" else None


def guest_copy(source, destination):
    if CLONE and stat.S_ISREG(os.lstat(source).st_mode):
        if CLONE(os.fsencode(source), os.fsencode(destination), 0) == 0:
            shutil.copystat(source, destination)
            return destination
        reason = ctypes.get_errno()
        if reason not in (errno.EXDEV, errno.ENOTSUP, errno.EOPNOTSUPP, errno.ENOSYS, errno.EINVAL):
            raise OSError(reason, os.strerror(reason), source, None, destination)
    return shutil.copy2(source, destination)


def tools(work):
    boot = work / "boot"
    init = work / "init"
    entitlements = work / "entitlements.plist"
    entitlements.write_bytes(plistlib.dumps({"com.apple.security.virtualization": True}))
    subprocess.run(["swiftc", "-o", boot, ROOT / "linux/boot.swift"], check=True)
    subprocess.run(["codesign", "--force", "--sign", "-", "--entitlements", entitlements, boot],
                   check=True, stderr=subprocess.PIPE)
    subprocess.run(["go", "build", "-trimpath", "-o", init, ROOT / "linux/init.go", ROOT / "linux/endpoints.go"], check=True,
                   env=dict(os.environ, GOOS="linux", GOARCH="arm64", CGO_ENABLED="0"))
    return boot, init


def links_in_guest(result, binaries):
    return dict(result, linked=[dict(item, path="/" + binaries[Path(item["path"])]) for item in result["linked"]])


def link_plan(disk, files, binaries, verifier, libraries, group="libraries"):
    files["pel-verify"] = verifier.read_bytes()
    plan = []
    models = {}
    for i, entry in enumerate(libraries):
        directory = f"{group}-{i}"
        model = None
        if group in ("regions", "atomics"):
            kit, policy, result, model = entry
            files[directory] = kit.read_bytes()
            if model is not None and model not in models:
                models[model] = directory + ".model"
                files[models[model]] = model.read_bytes()
        else:
            kit, policy, result = entry
            shutil.copytree(kit, disk / directory, copy_function=guest_copy)
        files[directory + ".policy"] = policy.read_bytes()
        for link in result["linked"]:
            exe = Path(link["path"])
            name = binaries.setdefault(exe, f"program-{len(binaries)}")
            if name not in files:
                files[name] = exe.read_bytes()
        expected = links_in_guest(result, binaries)
        files[directory + ".json"] = (json.dumps(expected, ensure_ascii=False, indent=2) + "\n").encode()
        plan.append(dict(Kit="/" + directory, Policy="/" + directory + ".policy", Expected="/" + directory + ".json",
                         Symbol=result.get("symbol", ""), Model="/" + models[model] if model else "",
                         Linked=[x["path"] for x in expected["linked"]]))
    files[group + ".json"] = json.dumps(plan).encode()


def service_plan(files, binaries, verifier, services):
    files["pel-verify"] = verifier.read_bytes()
    plan = []
    models = {}
    for i, (exe, bundle, policy, result, model) in enumerate(services):
        name = f"service-{i}"
        files[name + ".pack"] = bundle.read_bytes()
        files[name + ".policy"] = policy.read_bytes()
        files[name + ".json"] = (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode()
        binaries[exe] = "tmp/" + name
        if model and model not in models:
            models[model] = name + ".model"
            files[models[model]] = model.read_bytes()
        plan.append(dict(Kit=f"/{name}.pack", Policy=f"/{name}.policy", Expected=f"/{name}.json",
                         Extract="/" + binaries[exe], Model="/" + models[model] if model else ""))
    files["services.json"] = json.dumps(plan).encode()


def build_plan(disk, files, plan, installation, builds, binaries):
    shutil.copytree(installation, disk / "Linux Pel", copy_function=guest_copy)
    tests = {item["Name"]: item for item in plan}
    requests = []
    checks = {}
    for i, (project, serve, policy, receipt, lock, review, label) in enumerate(builds):
        sample = tests[label]
        if sample["File"] and sample["File"]["Resume"]:
            raise ValueError("Linux producer needs a self-contained file test")
        symbol = receipt.get("symbol", "")
        if symbol:
            receipt = links_in_guest(receipt, binaries)
        expected = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
        image = project if symbol else project + (".serve" if serve else ".linux")
        if image in checks:
            raise ValueError("duplicate Linux build")
        checks[image] = hashlib.sha256(expected).hexdigest()
        files[f"build-{i}.policy"] = policy.read_bytes()
        files[f"build-{i}.json"] = expected
        source = ""
        root = disk / "Linux Pel/share/pel/examples" / project
        if (root / "pel.app.json").is_file() and not symbol:
            spec, inputs, _, _, _ = runpy.run_path(str(ROOT / "application.py"))["read_app"](root)
            if spec["name"] != project or spec["entry"] != "main.pel":
                raise ValueError("unexpected Linux application")
            staged = disk / f"build-{i}.sources"
            staged.mkdir()
            for name, data in inputs.items():
                (staged / name).write_bytes(data)
            source = "/" + staged.name
        requests.append(dict(Project=project, Source=source, Serve=serve, Symbol=symbol, Linked=[x["path"] for x in receipt.get("linked", [])],
                             Policy=f"/build-{i}.policy", Receipt=f"/build-{i}.json",
                             Lock=base64.b64encode(lock).decode(), Review=base64.b64encode(review).decode(), Sample=sample))
    files["builds.json"] = json.dumps(requests).encode()
    return checks


def test(kernel, cases, receiver=None, runner=None, verifier=None, libraries=(), services=(), installation=None, builds=(), regions=(), atomics=()):
    kernel = Path(kernel).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="pel-linux-") as tmp:
        work = Path(tmp)
        boot, init = runner or tools(work)
        files = {"init": init.read_bytes()}
        if receiver:
            for name, path in zip(("pel-verify", "candidate.pack", "policy.json"), receiver):
                files[name] = Path(path).read_bytes()
        plan = []
        binaries = {}
        if libraries or services or regions or atomics:
            if receiver or verifier is None:
                raise ValueError("multi-program tests require a separate Linux verifier")
        if services:
            service_plan(files, binaries, verifier, services)
        checked = set(binaries)

        def binary(exe):
            name = "tmp/checked" if receiver else binaries.setdefault(exe, f"program-{len(binaries)}")
            if not receiver and exe not in checked and name not in files:
                files[name] = Path(exe).read_bytes()
            return name

        for label, exe, source, expected, terminal in cases:
            name = binary(exe)
            pipe = ""
            errors = None
            extra = []
            named = {}
            made = {}
            links = {}
            dirs = []
            args = []
            code = 0
            while isinstance(terminal, tuple) and len(terminal) == 3 and terminal[0] in ("stderr", "files", "named", "made", "args", "links", "dirs", "status"):
                if terminal[0] == "status":
                    code = terminal[2]
                    if not isinstance(code, int) or not 1 <= code <= 125:
                        raise ValueError("invalid exit status")
                elif terminal[0] == "stderr":
                    errors = terminal[2]
                elif terminal[0] == "named":
                    named = dict(terminal[2])
                elif terminal[0] == "made":
                    made = dict(terminal[2])
                elif terminal[0] == "args":
                    args = list(terminal[2])
                elif terminal[0] == "links":
                    links = dict(terminal[2])
                elif terminal[0] == "dirs":
                    dirs = list(terminal[2])
                else:
                    extra = list(terminal[2])
                terminal = terminal[1]
            if isinstance(terminal, tuple):
                if len(terminal) != 2 or terminal[0] != "pipe" or receiver:
                    raise ValueError("invalid pipe test")
                pipe = binary(terminal[1])
            source_file = ""
            partial = isinstance(expected, tuple) and len(expected) == 2 and expected[0] == "fails"
            if partial:
                expected = expected[1]
            if isinstance(expected, tuple) and len(expected) == 2 and expected[0] == "exits":
                code = expected[1]
                if not isinstance(code, int) or not 1 <= code <= 125:
                    raise ValueError("invalid exit status")
                expected = None
            if expected is None:
                source_file = f"input-{len(plan)}"
                files[source_file], source = source, b""
            descriptor = None
            endpoints = []
            control = {}
            if isinstance(terminal, dict) and "endpoints" in terminal:
                endpoints = terminal["endpoints"]
                if not endpoints:
                    raise ValueError("missing endpoints")
                if "control" in terminal:
                    control["Control"] = terminal["control"]
            elif isinstance(terminal, dict):
                before = terminal["before"]
                descriptor = dict(Before=base64.b64encode(before or b"").decode(), Resume=before is None,
                                  After=base64.b64encode(terminal["after"]).decode(), Status=terminal["status"],
                                  Mode=terminal["mode"])
            plan.append(dict(Name=label, Binary=name, InputFile=source_file, Terminal=terminal is True,
                             Socket=terminal == "socket", Quota=terminal == "quota", Rounds=terminal == "rounds",
                             Failure=partial or expected is None, Code=code, Full=terminal == "full", ReadError=terminal == "read-error",
                             Handled=terminal == "handled-error", WouldBlock=terminal == "would-block",
                             WriteError=terminal == "write-error", Rosetta=terminal == "rosetta", Pipe=pipe,
                             Input=base64.b64encode(source).decode(), Output=base64.b64encode(expected or b"").decode(),
                             Profile=terminal == "profile", File=descriptor, Endpoints=endpoints, **control, ErrCheck=errors is not None,
                             Errors=base64.b64encode(errors or b"").decode(),
                             Named={k: base64.b64encode(v).decode() for k, v in named.items()},
                             Made={k: base64.b64encode(v).decode() for k, v in made.items()}, Args=args, Links=links, Dirs=dirs,
                             Extra=[base64.b64encode(x[0] if isinstance(x, tuple) else x).decode() for x in extra],
                             ExtraCheck=[isinstance(x, tuple) for x in extra],
                             ExtraWant=[base64.b64encode(x[1] if isinstance(x, tuple) else b"").decode() for x in extra]))
        if not plan:
            raise ValueError("empty Linux test plan")
        files["tests.json"] = json.dumps(plan).encode()
        disk = work / "guest"
        disk.mkdir()
        for d in ("proc", "dev", "dev/pts", "tmp"):
            (disk / d).mkdir()
        translated = [item["Name"] for item in plan if item["Rosetta"]]
        if translated:
            (disk / "rosetta").mkdir()
        if libraries:
            link_plan(disk, files, binaries, verifier, libraries)
        if regions:
            link_plan(disk, files, binaries, verifier, regions, "regions")
        if atomics:
            link_plan(disk, files, binaries, verifier, atomics, "atomics")
        checks = build_plan(disk, files, plan, installation, builds, binaries) if builds else {}
        for name, contents in files.items():
            item = disk / name
            item.write_bytes(contents)
            item.chmod(0o755)
        try:
            limit = 120 if receiver else max(20, len(plan) // 4) + 60 * (len(libraries) + len(services) + len(regions) + len(atomics))
            if builds:
                limit += 180 + 120 * len(builds)
            proc = subprocess.run([boot, kernel, disk], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=limit)
        except subprocess.TimeoutExpired as e:
            raise SystemExit("Linux guest timed out\n" + (e.output or b"").decode(errors="replace")[:14000])
        text = proc.stdout.decode(errors="replace")
        print(text.rstrip(), flush=True)
        if receiver and "PEL LINUX VERIFIED " not in text:
            raise SystemExit("Linux guest did not verify the delivery")
        if libraries and text.splitlines().count(f"PEL LINUX LIBRARIES {len(libraries)}") != 1:
            raise SystemExit("Linux guest did not verify the libraries")
        if atomics and text.splitlines().count(f"PEL LINUX ATOMICS {len(atomics)}") != 1:
            raise SystemExit("Linux guest did not verify the atomic links")
        if regions and text.splitlines().count(f"PEL LINUX REGIONS {len(regions)}") != 1:
            raise SystemExit("Linux guest did not verify the region links")
        if services and text.splitlines().count(f"PEL LINUX SERVICES {len(services)}") != 1:
            raise SystemExit("Linux guest did not verify the services")
        if any(text.splitlines().count("PEL LINUX ROSETTA " + label) != 1 for label in translated):
            raise SystemExit("Linux guest did not run all x86-64 programs under Rosetta")
        if builds:
            rows = [line.split() for line in text.splitlines() if line.startswith("PEL LINUX PRODUCED ")]
            if (text.splitlines().count(f"PEL LINUX PRODUCERS {len(builds)}") != 1 or len(rows) != len(checks)
                    or {r[3]: r[6] for r in rows if len(r) == 7} != checks):
                raise SystemExit("Linux guest did not reproduce the builds")
        if proc.returncode or "Kernel panic" in text or "PEL LINUX ERROR" in text or text.splitlines().count(f"PEL LINUX PASS {len(plan)}") != 1:
            raise SystemExit("Linux guest tests failed")
        return text


def smoke(upcase):
    for data in [b"", b"hello", b"a\x00z\xff9Z", bytes(range(256)), b"b" * 300000, b"c" * 1048575]:
        yield "upcase-" + str(len(data)), upcase, data, data.upper(), False
    for length in [1048576, 1048577]:
        yield "upcase-limit-" + str(length), upcase, b"d" * length, None, False


def projects(root):
    def binary(name):
        return root / name / "build" / (name + ".linux")
    yield from smoke(binary("upcase"))
    for name, source, expected in [
        ("bare", b"heya", b"Aeya"), ("pieces", b"two pieces", b"two pieces"),
        ("bare", b"b" * 300000, b"b" * 300000), ("bare", b"b" * 1048577, None),
        ("fill", b"one", b""), ("firsttab", b"hello\tworld", b"hello"),
    ]:
        yield name, binary(name), source, expected, False
    for name, source, expected in [
        ("fill", b"one\n\x04two\n", b"two\n"),
        ("reads", b"one\n\x04two\nsix\nten\n", b"two\nsix\nten\n"),
        ("ifread", b"q\n\x04ab\ncd\n", b"ab\n\0cd"),
        ("ifread", b"q\n\x04abc\ncd\n", b"abc\ncd\n"),
        ("ifread", b"q\n\x04\x04", b""),
        ("evmix", b"q\n\x04xy\n", b"xy\n"),
        ("gather", b"q\n\x04ab\ncd\nef\n\x04", b"ab\ncd\nef\n"),
        ("gather", b"q\n\x04abcdefghij\nklmnopqrst\n", b"abcdefghij\nklmno"),
    ]:
        yield name + "-terminal", binary(name), source, expected, True


def main():
    parser = argparse.ArgumentParser(description="Exercise Linux ARM64 ELFs in a disposable guest on Apple silicon.")
    parser.add_argument("--kernel", default=os.environ.get("PEL_LINUX_KERNEL"))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--projects", type=Path)
    group.add_argument("--upcase", type=Path)
    group.add_argument("--receiver", nargs=3, metavar=("LINUX_VERIFIER", "UPCASE_BUNDLE", "POLICY"))
    args = parser.parse_args()
    if not args.kernel:
        parser.error("set PEL_LINUX_KERNEL or supply --kernel with a local uncompressed ARM64 Linux Image")
    test(args.kernel, projects(args.projects) if args.projects else smoke(args.upcase), args.receiver)


if __name__ == "__main__":
    main()
