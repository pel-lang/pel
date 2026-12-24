import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CLIENTS = ROOT / "hol/clients"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def size(folder):
    return sum(x.stat().st_size for x in folder.rglob("*") if x.is_file())


def receiver_path(binaries):
    folder = binaries.resolve()
    share = folder.parent / "share/pel" if folder.name == "bin" else folder
    return share / "linux-arm64/pel-verify"


def clause_times(path):
    costs = []
    if path.is_file():
        for line in path.read_text().splitlines():
            row = line.split("\t")
            if len(row) == 4 and row[3] in {"ok", "no"}:
                costs.append((float(row[0]), row[1], row[2], row[3]))
    if not costs:
        return ""
    total = sum(row[0] for row in costs)
    slow = ", ".join(f"{site}/{part} {cost:.2f}s {status}" for cost, site, part, status in sorted(costs, reverse=True)[:10])
    return f"{len(costs)} completed clause attempts ({total:.2f}s summed), slowest site/clause: {slow}"


class Suite:
    def __init__(self, args, work):
        self.work = work
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        cache = args.cache.resolve() if args.cache else work / "cache"
        self.env.update(PEL_CACHE=str(cache), PEL_JOBS=str(args.jobs))
        limits = {"PEL_CLAUSE_SECS": "200", "PEL_SEP_SECS": "900"}
        self.env.update({name: os.environ.get(name, seconds) for name, seconds in limits.items()})
        self.bin = args.bin.resolve(strict=True)
        self.pel = self.bin / "pel"
        self.verifier = self.bin / "pel-verify"
        self.share = self.bin.parent / "share/pel" if self.bin.name == "bin" else ROOT
        self.timeout = args.timeout
        self.kernel = args.kernel
        self.guests = []
        self.receivers = []
        self.services = []
        self.regions = []
        self.atomics = []
        self.installation = getattr(args, "producer", None)
        self.builds = []
        self.produced = {}
        self.profiles = {}
        self.crosscheck = getattr(args, "receiver", False)
        self.commands = []
        self.clause_times = getattr(args, "clause_times", False)
        self.features = {}
        self.measurement = None
        self.reference = False
        self.rustc = ["rustc"] + (["+" + args.client_toolchain] if getattr(args, "client_toolchain", None) else [])

    def measurements(self, label):
        bench = runpy.run_path(str(ROOT / "hol/devloop.py"))
        trial = self.measurement or bench["Trial"](self.work / (label + "-measurements"), self.bin, int(self.env["PEL_JOBS"]), {})
        trial.env.update(PEL_FAST="1", PEL_OLD="0", PEL_NO_DIAGNOSE="1")
        require(label not in self.features, "duplicate measurement " + label)
        self.features[label] = dict(schema="pel-feature-1", label=label, jobs=trial.jobs,
                                    **(bench["identity"](self.bin, trial.checkers) | {"trials": [trial.rows]}))
        trial.build("bootstrap", bench["fixture"](trial.work / "scalar", "wordlib/width"))
        return trial

    def run(self, *cmd, env=None, reject=None, source=None, name=None, profile=False):
        start = time.monotonic()
        options = dict(cwd=self.work, env=dict(self.env, **(env or {})), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        times = None
        if self.clause_times and cmd[:2] == (self.pel, "build"):
            times = self.work / f"clauses-{len(self.commands)}.tsv"
            options["env"]["PEL_CLAUSE_TIMES"] = str(times)
        peak = 0
        if profile:
            require(source is None, "profiling build commands only")
            sample = runpy.run_path(str(ROOT / "hol/guard.py"))["family_mb"]
            child = subprocess.Popen(cmd, **options, start_new_session=True)
            try:
                while True:
                    peak = max(peak, sample(child.pid))
                    try:
                        out, err = child.communicate(timeout=0.1)
                        break
                    except subprocess.TimeoutExpired:
                        if time.monotonic() - start > self.timeout:
                            raise
            finally:
                if child.poll() is None:
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
            result = subprocess.CompletedProcess(cmd, child.returncode, out, err)
        else:
            result = subprocess.run(cmd, input=source, timeout=self.timeout, **options)
        elapsed = round(time.monotonic() - start, 3)
        if times and (summary := clause_times(times)):
            print(f"{Path(cmd[2]).name} build after {elapsed}s, status {result.returncode}, {summary}", flush=True)
        record = dict(name=name or Path(cmd[0]).name, seconds=elapsed, status=result.returncode)
        if profile:
            record["peak_process_mib"] = peak
        self.commands.append(record)
        if reject is None and result.returncode == 0:
            return result.stdout
        detail = (result.stdout + result.stderr).decode(errors="replace")
        plain = detail
        for place in sorted({str(p) for p in (self.work, self.work.resolve(), *(a for a in cmd if isinstance(a, Path)))}, key=len, reverse=True):
            plain = plain.replace(place, "")
        if reject and result.returncode == 1 and reject in plain:
            record["rejection"] = reject
            return result.stdout
        if len(detail) > 5000:
            detail = detail[:2200] + "\n...\n" + detail[-2800:]
        raise ValueError(f"unexpected status {result.returncode} for {cmd}, expected {reject or 'success'}\n{detail}")

    def link(self, src, kit, name, out, rust=None, flags=(), arch="arm64", rust_flags=()):
        mac = kit / ("macos-" + arch)
        linux = kit / ("linux-" + arch)
        cpu, machine, mode = ("x86_64", "elf_x86_64", "rosetta") if arch == "x86_64" else ("aarch64", "aarch64elf", False)
        archive = f"lib{name}.a"
        directory = self.work / out
        directory.mkdir()
        native = directory / "native"
        guest = directory / "guest"
        obj = directory / "guest.o"
        common = ["-std=c17", "-Wall", "-Wextra", "-Werror", "-O2", "-I", kit, "-I", self.share / "lib", *flags]
        self.run("cc", "-arch", arch, *common, src, mac / archive, "-o", native)
        self.run(native)
        hosts = [native]
        if rust:
            binary = directory / "rust"
            self.run(*self.rustc, "--edition", "2021", "-D", "warnings", "-O", *rust_flags, "--target", cpu + "-apple-darwin",
                     "-L", mac, rust, "-o", binary,
                     env={"PEL_BINDINGS": str(kit / (name + ".rs"))})
            self.run(binary)
            hosts.append(binary)
        sysroot = Path(self.run(*self.rustc, "--print", "sysroot").decode().strip())
        linker = sysroot / "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
        self.run("cc", "-target", cpu + "-linux-gnu", *common, "-DPEL_FREESTANDING", "-ffreestanding",
                 "-fno-stack-protector", "-c",
                 src, "-o", obj)
        link_flags = ["--no-relax"] if arch == "x86_64" else []
        self.run(linker, "-flavor", "gnu", "-m", machine, "-static", *link_flags, "--fatal-warnings", "-o", guest, obj,
                 linux / archive, env={"DYLD_LIBRARY_PATH": str(sysroot / "lib")})
        hosts.append(guest)
        self.guests.append((out, guest, b"", b"", mode))
        if rust:
            binary = directory / "rust-linux"
            self.run(*self.rustc, "--edition", "2021", "-D", "warnings", "-O", *rust_flags, "--target", cpu + "-unknown-linux-musl",
                     "-C", f"linker={linker}", "-L", linux, rust, "-o", binary,
                     env={"PEL_BINDINGS": str(kit / (name + ".rs")), "DYLD_LIBRARY_PATH": str(sysroot / "lib")})
            hosts.append(binary)
            self.guests.append((out + "-rust", binary, b"", b"", mode))
        return hosts

    def verify(self, kit, policy, hosts=(), reject=None):
        flags = [arg for exe in hosts for arg in ("--linked", exe)]
        result = json.loads(self.run(self.verifier, "--library", kit, "--policy", policy, *flags, "--json",
                                     env={"PATH": "/no-tools"}, reject=reject, name="replay"))
        require(result["verified"] == (reject is None), "unexpected verification result")
        if not reject:
            require(result["policy_sha256"] == sha(policy), "reviewed policy changed")
            require([x["sha256"] for x in result.get("linked", [])] == list(map(sha, hosts)), "linked image digest")
            if hosts and self.crosscheck:
                self.receivers.append((kit, policy, result))
        return result

    def component(self, name, library, policy=None, tag=None, source=None, env=None):
        tag = tag or name
        app = self.work / tag
        shutil.copytree(source or self.share / "examples" / name, app, ignore=shutil.ignore_patterns("build"))
        kit = self.work / (tag + ".kit")
        result = {}
        if not policy:
            policy = self.work / (tag + ".policy")
            result["draft"] = json.loads(self.run(self.pel, "policy", "--lib", app, "-o", policy,
                                                  "--jobs", "4", "--json", env=env, name=f"policy {tag}"))
            require(result["draft"]["policy_sha256"] == sha(policy), "draft digest mismatch")
        built = json.loads(self.run(self.pel, "build", "--lib", app, "--policy", policy, "-o", kit,
                                    "--jobs", "4", "--json", env=env, name=f"build {tag}"))
        require(built["verified"] and built["name"] == library and built["policy_sha256"] == sha(policy),
                "component build mismatch")
        result.update(policy_sha256=sha(policy), bytes=size(kit), code=built["body_sha256"],
                      dependencies=built["dependencies"], build_seconds=built["elapsed_seconds"],
                      export_seconds=built["build_seconds"])
        return app, kit, policy, result

    def check_laws(self, result, kit, policy, hosts):
        checked = self.verify(kit, policy, hosts)
        require(checked["body_sha256"] == result["code"], "unexpected component body")
        entries = json.loads(policy.read_bytes())["exports"]
        require(set(entries) == set(checked["exports"]), "unexpected number of exports")
        for k, replay in checked["exports"].items():
            require(replay["function_sha256"] == checked["body_sha256"][k] and entries[k]["law"]
                    and "pel_public_law" in replay["checked_theorems"], f"unverified law for {k}")
        result.update(laws=len(entries), linked=[x["sha256"] for x in checked["linked"]])
        if "protocol_export" in checked:
            anchor = checked["protocol_export"]
            ports = checked["protocol_contracts_sha256"]
            require(set(ports) == set(entries) and "pel_protocol" in checked["exports"][anchor]["checked_theorems"]
                    and entries[anchor]["protocol"], "incomplete protocol replay")
            result.update(protocol_export=anchor, protocol_contracts_sha256=ports)
        if "representation_sha256" in checked:
            result["representation_sha256"] = checked["representation_sha256"]
            require(all(x["representation_sha256"] == result["representation_sha256"]
                        for x in checked["exports"].values()), "inconsistent private representation")

    def example(self, name, local=None):
        dest = self.work / (local or name)
        if not dest.exists():
            shutil.copytree(self.share / "examples" / name, dest, ignore=shutil.ignore_patterns("build"))
        return dest

    def reproduce(self, project, serve, policy, receipt, label):
        if self.installation:
            self.builds.append((project.name, serve, policy, receipt, (project / "approved.lock").read_bytes(),
                                (project / "approved.text").read_bytes(), label))

    def finish_phase(self):
        used = set()

        def keep(items):
            if isinstance(items, Path):
                used.add(items.resolve())
            elif isinstance(items, dict):
                for key, value in items.items():
                    if key == "path" and isinstance(value, str):
                        keep(Path(value))
                    else:
                        keep(value)
            elif isinstance(items, (list, tuple)):
                for value in items:
                    keep(value)

        keep((self.guests, self.receivers, self.services, self.regions, self.atomics, self.builds))
        for folder, children, _ in os.walk(self.work, topdown=True):
            for name in children.copy():
                path = Path(folder) / name
                resolved = path.resolve()
                if resolved in used:
                    children.remove(name)
                elif not path.is_symlink() and not any(p.is_relative_to(resolved) for p in used):
                    children.remove(name)
                    shutil.rmtree(path)

    def linux(self, runner=None):
        if self.kernel and self.guests:
            vm = runpy.run_path(str(ROOT / "hol/linux.py"))
            receiver = receiver_path(self.bin)
            text = vm["test"](self.kernel, self.guests, runner=runner, verifier=receiver, libraries=self.receivers, services=self.services,
                              installation=self.installation, builds=self.builds, regions=self.regions, atomics=self.atomics)
            for line in text.splitlines():
                if line.startswith("PEL LINUX PROFILE "):
                    _, _, _, name, elapsed, cpu, peak = line.split()
                    require(name not in self.profiles, "duplicate Linux profile " + name)
                    self.profiles[name] = dict(wall_ns=int(elapsed), cpu_ns=int(cpu), peak_kib=int(peak))
                if line.startswith("PEL LINUX PRODUCED "):
                    _, _, _, name, first, warm, digest = line.split()
                    self.produced[name] = dict(build_ms=int(first), rebuild_ms=int(warm), receipt_sha256=digest)
            return [case[0] for case in self.guests]
        return []


def library(s):
    app = s.work / "byteslib"
    shutil.copytree(s.share / "examples/byteslib", app, ignore=shutil.ignore_patterns("build"))
    policy = s.work / "policy.json"
    draft = json.loads(s.run(s.pel, "policy", "--lib", app, "-o", policy, "--json", name="policy"))
    require(draft["policy_sha256"] == sha(policy), "unexpected draft digest")
    require(draft["exports"] == ["bytekit_mirror", "bytekit_upper"], "expected two named exports")
    results = []
    for index in range(2):
        if index:
            for source in (s.share / "examples/wordcopy").glob("copy.*"):
                shutil.copyfile(source, app / source.name)
        kit = s.work / f"kit{index}"
        result = json.loads(s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", kit, "--json",
                                  name="build"))
        require(result["verified"] and result["policy_sha256"] == draft["policy_sha256"], "library build")
        hosts = s.link(CLIENTS / "bytekit.c", kit, "bytekit", f"bytekit{index}", CLIENTS / "bytekit.rs")
        checked = s.verify(kit, policy, hosts)
        require(checked["body_sha256"] == result["body_sha256"], "body digest")
        require([x["platform"] for x in checked["linked"]] == ["macos-arm64", "macos-arm64", "linux-arm64", "linux-arm64"],
                "unexpected client platforms")
        results.append(dict(code=checked["body_sha256"], bytes=size(kit), build_seconds=result["build_seconds"],
                            linked=[x["sha256"] for x in checked["linked"]]))
    require(results[0]["code"]["bytekit_mirror"] != results[1]["code"]["bytekit_mirror"], "expected a replacement")
    require(results[0]["code"]["bytekit_upper"] == results[1]["code"]["bytekit_upper"], "unexpected code change")
    s.verify(kit, policy, [s.work / "bytekit0/native"], "linked bytes differ for bytekit_mirror")
    badlink = s.work / "mislinked"
    stub = s.work / "override.c"
    stub.write_text('#include "bytekit.h"\nsize_t bytekit_upper(const uint8_t *a, size_t n, uint8_t *b, size_t c)'
                    ' { return 0; }\n')
    s.run("cc", "-I", kit, "-I", s.share / "lib", CLIENTS / "bytekit.c", stub, kit / "macos-arm64/libbytekit.a", "-o", badlink)
    s.verify(kit, policy, [badlink], "linked bytes differ for bytekit_upper")
    for rel in ["bytekit.h", "bytekit.rs", "linux-arm64/libbytekit.a", "macos-arm64/libbytekit.a"]:
        file = kit / rel
        original = file.read_bytes()
        file.write_bytes(original + b" ")
        s.verify(kit, policy, reject="library artifact differs: " + rel)
        file.write_bytes(original)
    upper = app / "upper.pel"
    upper.write_text(upper.read_text().replace("97 <= c", "98 <= c"))
    out = s.work / "wrong"
    s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", out, "--json", reject="contract differs from policy")
    require(not out.exists(), "rejected library published an output")
    s.run(s.pel, "policy", "--lib", app, "-o", policy, reject="output path already exists")
    require(sha(policy) == draft["policy_sha256"] and not list(app.glob("approved.*")), "project approvals changed")
    return dict(policy=draft, implementations=results, calls_per_host=4142)


def registers(s):
    app, kit, policy, result = s.component("wordlib", "words")
    hosts = s.link(CLIENTS / "words.c", kit, "words", "words", CLIENTS / "words.rs")
    checked = s.verify(kit, policy, hosts)
    params = {name: entry["parameters"] for name, entry in json.loads(policy.read_bytes())["exports"].items()}
    require(params == {
        "words_width": [],
        "words_room": ["usize"] * 3,
        "words_get": ["&[u64]", "usize", "usize"],
        "words_exchange": ["&mut [u64]", "usize", "usize"],
        "words_put": ["&mut [u64]", "&mut [u8]", "usize", "usize"],
        "words_lookup": ["usize", "&[u8]", "&[u64]", "&[u64]", "usize"],
    } and checked["abi"] == "arm64-registers-1", "unexpected function signatures")
    require({"pel_main_unique_values", "pel_main_unique_present"} <=
            set(checked["exports"]["words_put"]["checked_theorems"]), "missing output uniqueness proofs")
    require([x["platform"] for x in checked["linked"]] == ["macos-arm64", "macos-arm64", "linux-arm64", "linux-arm64"],
            "incomplete typed clients")
    for filename, old, new in [("words.h", "uint64_t *a0", "uint8_t *a0"), ("words.rs", "*mut u64", "*const u64")]:
        source = kit / filename
        data = source.read_text()
        require(old in data, "unexpected binding")
        source.write_text(data.replace(old, new, 1))
        s.verify(kit, policy, reject="library artifact differs: " + filename)
        source.write_text(data)
    claims = s.work / "claims"
    claims.mkdir()
    (claims / "proofs").symlink_to(kit / "proofs")
    wrong = s.work / "wrong.policy"
    for name, field, value, reason in [
        ("exchange", "parameters", ["&mut [u8]", "usize", "usize"], "function parameters differ from policy"),
        ("get", "parameters", ["usize", "&[u64]", "usize"], "function parameters differ from policy"),
        ("put", "output", "values", "function output count differs from proved ABI"),
        ("put", "output", "present,values", "unexpected uniqueness claim for pel_main_unique_present"),
        ("lookup", "parameters", ["usize"] * 9, "unsupported function register layout"),
    ]:
        altered = json.loads(policy.read_bytes())
        altered["exports"]["words_" + name][field] = value
        wrong.write_text(json.dumps(altered, indent=2, ensure_ascii=False) + "\n")
        s.run(s.verifier, "--assemble-library", claims, "--policy", wrong, reject=reason, name="wrong " + name)
        require(sorted(p.name for p in claims.iterdir()) == ["proofs"], "rejected signature left outputs")
    bad = s.work / "invalid"
    bad.mkdir()
    (bad / "pel.toml").write_text('path = "driver"\ntarget = "function"\n')
    for args, reason in [
        ("data: &[u8], " + ", ".join(f"a{i}: usize" for i in range(7)), "eight argument registers"),
        (", ".join(f"a{i}: &mut [u8]" for i in range(5)), "eight argument registers"),
        ("a: u8", "takes usize or i32 values"),
    ]:
        (bad / "main.pel").write_text(f"pub fn main({args}) -> (r: usize) ensures r == 1 {{ return 1; }}\n")
        s.run(s.pel, "review", bad, reject=reason)
    (bad / "main.pel").write_text(
        "pub fn main(a: &[u8], i: usize) -> (r: usize) ensures r <= 1 {\n"
        "    if i < a.len() && a[i] != 0 { return 1; }\n    return 0;\n}\n")
    s.run(s.pel, "build", bad, reject="inside the slice", name="eager boolean operand")
    require(not (bad / "build/report.json").exists(), "invalid access left build evidence")
    require(sha(policy) == result["policy_sha256"] and not list(app.glob("approved.*")), "register approval changed")
    contracts = {k: v["contract_sha256"] for k, v in json.loads(policy.read_bytes())["exports"].items()}
    result.update(parameters=params, contracts=contracts, abi=checked["abi"], linked=[x["sha256"] for x in checked["linked"]],
                  c_table_cases=11 ** 3 * 16, rust_table_cases=65536)
    return result


def portability(s):
    s.example("wordlib")
    s.example("netword")
    app, kit, policy, result = s.component("portlib", "portable")
    entries = json.loads(policy.read_bytes())["exports"]
    contracts = {k: v["contract_sha256"] for k, v in entries.items()}
    platforms = ["macos-arm64", "linux-arm64", "macos-x86_64", "linux-x86_64"]
    required = {"program_machine_code", "xprogram_machine_code", "xprogram_sized", "pel_main_unique"}
    require(len(entries) == 17 and all(p["model_sha256"] != p["x86_64_model_sha256"] for p in entries.values()),
            "expected two distinct machine models per contract")

    def clients(folder, tag):
        hosts = [path for arch in ("arm64", "x86_64")
                 for path in s.link(CLIENTS / "portable.c", folder, "portable", tag + arch,
                                    CLIENTS / "portable.rs", arch=arch)]
        checked = s.verify(folder, policy, hosts)
        require(checked["abi"] == "arm64-x86_64-registers-1" and
                [x["platform"] for x in checked["linked"]] == [p for p in platforms for _ in range(2)],
                "unexpected set of portable clients")
        require(set(checked["exports"]) == set(entries), "missing portable export")
        shared = [e["shared_model_proofs"] for e in checked["exports"].values()]
        require(shared.count(0) == 1 and min(shared[1:]) >= 23, "expected a shared x86-64 machine proof")
        for name, entry in checked["exports"].items():
            require(required <= set(entry["checked_theorems"])
                    and entry["function_sha256"] == checked["body_sha256"][name]
                    and entry["x86_64_sha256"] == checked["x86_64_body_sha256"][name],
                    f"missing machine proof for {name}")
        for name in ("portable_put16", "portable_put32"):
            require(entries[name]["parameters"] == ["&mut [u8]", "usize", "usize"]
                    and entries[name]["output"] == "b"
                    and "pel_main_unique_b" in checked["exports"][name]["checked_theorems"],
                    f"missing mutable slice claim for {name}")
        require(entries["portable_replace"]["parameters"] == ["&[u8]", "usize", "&mut [u8]", "usize"]
                and "pel_main_unique_b" in checked["exports"]["portable_replace"]["checked_theorems"],
                "missing input and output slice claim")
        return checked, hosts

    checked, hosts = clients(kit, "portable-")
    require(checked["body_sha256"] == result["code"], "portable build mismatch")
    result.update(contracts=contracts, abi=checked["abi"], x86_64=checked["x86_64_body_sha256"],
                  linked=list(map(sha, hosts)), c_cases=131801, rust_cases=131072,
                  exhaustive_u16=65536, c_stores=329138, rust_stores=262144)
    for system in ("linux-", "macos-"):
        rel = system + "x86_64/libportable.a"
        archive = kit / rel
        original = archive.read_bytes()
        archive.write_bytes((kit / (system + "arm64/libportable.a")).read_bytes())
        s.verify(kit, policy, reject="library artifact differs: " + rel)
        archive.write_bytes(original)
    for symbol in ("portable_window", "portable_put32"):
        with zipfile.ZipFile(kit / f"proofs/{symbol}.pack") as proof:
            codes = [proof.read("program." + arch) for arch in ("arm64", "x86_64")]
        for index in range(0, len(hosts), 2):
            image = hosts[index].read_bytes()
            code = codes[index // 4]
            require(image.count(code) == 1, "ambiguous linked bytes")
            altered = s.work / "wrong-image"
            altered.write_bytes(image.replace(code, bytes([code[0] ^ 1]) + code[1:]))
            s.verify(kit, policy, [altered], "linked bytes differ for " + symbol)
    wrong = s.work / "wrong.policy"
    wrong.write_text(policy.read_text().replace(entries["portable_max"]["x86_64_model_sha256"], "0" * 64))
    s.verify(kit, wrong, reject="x86-64 model differs from policy")
    claims = s.work / "claims"
    proofs = claims / "proofs"
    claims.mkdir()
    proofs.symlink_to(kit / "proofs")
    altered = json.loads(policy.read_bytes())
    altered["exports"]["portable_put32"]["parameters"][0] = "&[u8]"
    wrong.write_text(json.dumps(altered, indent=2, ensure_ascii=False) + "\n")
    s.run(s.verifier, "--assemble-library", claims, "--policy", wrong,
          reject="function parameters differ from policy", name="read-only portable_put32")
    require(list(claims.iterdir()) == [proofs], "rejected mutability left library outputs")
    proofs.unlink()
    proofs.mkdir()
    for file in (kit / "proofs").iterdir():
        if file.name != "portable_max.pack":
            (proofs / file.name).symlink_to(file)
    for omit, reason in [(True, "x86-64 target differs from policy"), (False, "function bytes differ from xprogram_machine")]:
        with zipfile.ZipFile(kit / "proofs/portable_max.pack") as src, zipfile.ZipFile(proofs / "portable_max.pack", "w") as dst:
            for member in src.infolist():
                data = src.read(member)
                if member.filename == "program.x86_64":
                    if omit:
                        continue
                    data = bytes([data[0] ^ 1]) + data[1:]
                dst.writestr(member, data)
        s.run(s.verifier, "--assemble-library", claims, "--policy", policy, reject=reason)
        require(list(claims.iterdir()) == [proofs], "rejected proofs left library outputs")
    bad = s.work / "unsupported"
    bad.mkdir()
    (bad / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    for args in (", ".join(f"a{i}: usize" for i in range(7)), "a: &mut [u64], b: &mut [u8], c: &[u8], n: usize",
                 "a: &mut [u8], b: &mut [u8], c: &[u64], d: &[u64]"):
        (bad / "main.pel").write_text(f"pub fn main({args}) -> (r: usize) ensures r == 1 {{ return 1; }}\n")
        s.run(s.pel, "review", bad, reject="up to six registers")
    source = app / "max.pel"
    source.write_text(source.read_text().replace("if a < b {\n        return b;\n    }\n    return a;",
                                                 "if b < a {\n        return a;\n    }\n    return b;"))
    other = s.work / "alternate.kit"
    s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", other, "--json", "--jobs", "4",
          name="replace portable_max")
    alternate, linked = clients(other, "portable-alt-")
    for field in ("body_sha256", "x86_64_body_sha256"):
        require({k for k in entries if alternate[field][k] != checked[field][k]} == {"portable_max"},
                "unexpected replacement body")
    for host in (hosts[0], hosts[6]):
        s.verify(other, policy, [host], "linked bytes differ for portable_max")
    require(sha(policy) == result["policy_sha256"] and not list(app.glob("approved.*")), "portable approval changed")
    result["replacement"] = dict(linked=list(map(sha, linked)), code=alternate["body_sha256"],
                                 x86_64=alternate["x86_64_body_sha256"])
    return result


def conversion_call(s, width):
    ty = f"u{width}"
    limit = 1 << width
    app = s.work / ty
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\n')
    main = app / "main.pel"
    helper = app / "widen.pel"
    sig = f"pub fn widen(c: {ty}) -> (r: usize)"
    helper.write_text(f"{sig} requires c < {limit // 2} ensures r == c {{ return c as usize; }}\n")
    rejection = "invalid " + ty + " "
    for claim, expr, reason in [("x", f"(x as {ty}) as usize", "postcondition does not follow"),
                                (f"x % {limit}", f"widen(x as {ty})", "what widen requires does not follow")]:
        main.write_text(f"pub fn main(x: usize) -> (r: usize) ensures r == {claim} {{ return {expr}; }}\n")
        s.run(s.pel, "build", app, reject=reason, env={"PEL_FAST": "1"}, name=rejection + expr)
        require(not (app / "build/report.json").exists(), "invalid cast left a receipt")
    helper.write_text(f"{sig} ensures r == c {{ return c as usize; }}\n")
    (app / "low.pel").write_text(f"pub fn low(x: usize) -> (r: {ty})\n"
                                 f"    ensures r == x as {ty}\n"
                                 f"{{\n    return x as {ty};\n}}\n")
    main.write_text(f"""pub fn main(x: usize, y: usize) -> (r: usize)
    ensures
        x < y ==> r == x as {ty},
        y <= x ==> r == y % {limit}
{{
    let n = low(x) as usize;
    if x < y {{
        return widen(n as {ty});
    }}
    let mut m = n;
    m = y;
    return widen(m as {ty});
}}
""")
    s.run(s.pel, "build", app)
    if width in (16, 32):
        code = (app / "build/main_code.thy").read_text()
        require(code.count("(Low ") == 1, f"expected one remaining truncation in {ty} caller")
    s.run(s.pel, "approve", app)
    s.run(s.pel, "build", app, env={"PEL_APPROVED": "1"})
    policy = s.work / (ty + ".policy")
    bundle = s.work / (ty + ".pack")
    s.run(s.pel, "policy", app, "-o", policy)
    spec = json.loads(policy.read_bytes())["review"]["pel_main_ensures"]
    require(spec.count("MOD") == 2 and str(limit) in spec, f"lost {ty} in the contract")
    s.run(s.pel, "pack", app, "-o", bundle)
    checked = json.loads(s.run(s.verifier, bundle, "--policy", policy, "--json", env={"PATH": "/no-tools"}))
    require(checked["verified"] and checked["function_sha256"] == sha(app / "build" / ty), f"unverified {ty}")
    return checked


def conversions(s):
    app, kit, policy, result = s.component("netword", "netword", tag="netword-src")
    hosts = s.link(CLIENTS / "netword.c", kit, "netword", "netword", CLIENTS / "netword.rs")
    checked = s.verify(kit, policy, hosts)
    entries = json.loads(policy.read_bytes())["exports"]
    swap = entries["netword_swap"]["review"]["pel_main_ensures"]
    put = entries["netword_put32"]["review"]["pel_main_ensures"]
    require(len(checked["exports"]) == 8 and swap.count("MOD") == 2 and put.count("MOD") == 4
            and "spec_be32" in put and checked["body_sha256"] == result["code"], "lost a byte conversion")
    altered = s.work / "wrong.policy"
    altered.write_text(policy.read_text().replace("(MOD x0 256)", "x0"))
    s.verify(kit, altered, reject="policy details or axiom set differ")
    result["narrowing"] = {f"u{width}": conversion_call(s, width) for width in (8, 16, 32)}
    bad = s.work / "invalid"
    bad.mkdir()
    (bad / "pel.toml").write_text('path = "driver"\ntarget = "function"\n')
    (bad / "main.pel").write_text(
        "pub fn main(x: usize) -> (r: usize)\n"
        "    ensures (x as u8) == 0 ==> r == 1, (x as u8) != 0 ==> r == 0\n"
        "{\n    let c = x as u8;\n    if c == 0 { return 1; }\n    return 0;\n}\n")
    s.run(s.pel, "build", bad)
    s.run(s.pel, "approve", bad)
    s.run(s.pel, "build", bad, env={"PEL_APPROVED": "1"})
    guard = s.work / "guard.policy"
    s.run(s.pel, "policy", bad, "-o", guard)
    require("MOD" in json.loads(guard.read_bytes())["review"]["pel_main_ensures"], "cast in specification")
    require(sha(policy) == result["policy_sha256"] and not list(app.glob("approved.*")), "conversion policy changed")
    result.update(linked=list(map(sha, hosts)), contracts={k: v["contract_sha256"] for k, v in entries.items()},
                  c_cases=33 * 35 * 9 * 2 + 65536 * 2, rust_cases=131072,
                  exhaustive_u16=65536)
    return result


def signed_cases(s, library):
    app = s.work / "signed-cases"
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\n')
    main = app / "main.pel"
    invalid = [
        ("upper", "let b = a + 1;", "range of i32 addition"),
        ("lower", "let b = a - 1;", "range of i32 subtraction"),
        ("negate", "let b = -a;", "range of i32 negation"),
        ("intermediate", "let b = (a + 1) - 1;", "range of i32 addition and subtraction"),
        ("branch", "if a < 0 { let b = a - 1; }", "range of i32 subtraction"),
        ("literal", "let b: i32 = 2147483648;", "i32 literal must be between"),
        ("mix", "let b = a + x;", "require an explicit conversion"),
        ("widen", "let b = a as usize;", "two's complement bits of an i32"),
    ]
    for label, stmt, reason in invalid:
        main.write_text("pub fn main(x: usize) -> (r: usize) ensures r == 0 {\n"
                        "    let a = x as i32;\n    " + stmt + "\n    return 0;\n}\n")
        if reason.startswith("range"):
            reason = "line 3: could not prove the assertion here. Check the " + reason
        s.run(s.pel, "build", app, env={"PEL_FAST": "1"}, reject=reason, name="invalid signed " + label)
        require(not (app / "build/report.json").exists(), "unproved signed arithmetic left a receipt")
    conditional = """spec fn safe(x: nat) -> bool { (x as i32) < 2147483647 }

pub fn main(x: usize) -> (r: usize)
    ensures safe(x) ==> r == 0%s
{
    let a = x as i32;
    let y = a + 1;
    return 0;
}
"""
    for name, claim in [("conditional", "\n    free r"), ("partition", ", !safe(x) ==> r == 0")]:
        main.write_text(conditional % claim)
        s.run(s.pel, "build", app, reject="range of i32 addition", name="invalid signed " + name)
        require(not (app / "build/report.json").exists(), "postcondition bypassed signed arithmetic")
    main.write_text("""pub fn main(x: usize) -> (r: usize) ensures r == 0 {
    let a = x as i32;
    if a > 0 { let y = a - 1; }
    if a < 0 { let y = a + 1; }
    return 0;
}
""")
    s.run(s.pel, "build", app)
    proof = app / "build/main_body.thy"
    require('"check_asserts"' in proof.read_text(), "signed checks were treated as proof hints")
    main.write_text(main.read_text().replace("a > 0", "a < 0"))
    s.run(s.pel, "build", app, env={"PEL_FAST": "1"}, reject="range of i32 subtraction",
          name="invalid signed rebuild")
    require(not (app / "build/report.json").exists(), "reused an earlier signed range check")
    main.write_text("""spec fn lower(x: i32, y: i32) -> bool { x < y }

pub fn main(x: usize) -> (r: usize)
    ensures lower(x as i32, -1) ==> r == 1, !lower(x as i32, -1) ==> r == 0
{
    let a = keep(x as i32);
    if a < -1 { return 1; }
    return 0;
}
""")
    (app / "keep.pel").write_text("pub fn keep(v: i32) -> (r: i32) ensures r == v { return v; }\n")
    s.run(s.pel, "build", app)
    joins = s.work / "signed-branches"
    joins.mkdir()
    shutil.copyfile(app / "pel.toml", joins / "pel.toml")
    entry = (library / "checked_add.pel").read_text().replace("fn checked_add(", "fn main(")
    finish = "    return ((a + b) as u32) as usize;"
    require(entry.count(finish) == 2, "expected both addition paths")
    (joins / "main.pel").write_text(entry.split("    if b > 0")[0] + """    if b > 0 {
        if a > 2147483647 - b { return 4294967296; }
    }
    if b < 0 {
        if a < -2147483648 - b { return 4294967296; }
    }
    return ((a + b) as u32) as usize;
}
""")
    s.run(s.pel, "build", joins)
    wire = s.work / "signed-entry"
    wire.mkdir()
    source = wire / "main.pel"
    entry = "pub fn main(x: i32) -> (r: i32)\n    requires x < 2147483647\n    ensures r == x + 1\n{\n    return x + 1;\n}\n"
    source.write_text(entry)
    s.run(s.pel, "build", wire, reject='need target = "function"', name="invalid signed target")
    (wire / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    s.run(s.pel, "build", wire)
    s.run(s.pel, "approve", wire)
    s.run(s.pel, "build", wire, env={"PEL_APPROVED": "1"})
    policy, pack = s.work / "entry.policy", s.work / "entry.pack"
    s.run(s.pel, "policy", wire, "-o", policy)
    s.run(s.pel, "pack", wire, "-o", pack)
    replay = json.loads(s.run(s.verifier, pack, "--policy", policy, "--json", env={"PATH": "/no-tools"}))
    require(replay["verified"] and {"program_machine_code", "program_i32", "xprogram_machine_code"} <=
            set(replay["checked_theorems"]), "missing i32 bounds across the function boundary")
    exports = sorted(p.parent for p in library.glob("build/library-1/*/*/main.pel"))
    require(len(exports) == 12, "unexpected signed library project count")
    pairs = [path for d in (app, joins, wire, *exports) for path in (d, d / "build")]
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", "--quiet"]
    read = s.run(*checker, *pairs).decode()
    attack = s.run(*checker, "--attack", *pairs).decode()
    count = int(attack.split("under attack: ")[1].split()[0])
    require("0 differences" in read and "0 not caught" in attack and count >= 2000, "signed contract comparison")
    source.write_text(entry.replace("    requires x < 2147483647\n", ""))
    s.run(s.pel, "build", wire, reject="requires (pel_main_requires) changed", name="invalid signed approval")
    require(not (wire / "build/report.json").exists(), "reused a changed signed contract")
    unguarded = s.work / "unguarded"
    unguarded.mkdir()
    for filename in ("main.pel", "pel.toml"):
        shutil.copyfile(wire / filename, unguarded / filename)
    s.run(s.pel, "build", unguarded, env={"PEL_FAST": "1"}, reject="range of i32 addition",
          name="invalid signed entry")
    require(not (unguarded / "build/report.json").exists(), "unproved signed increment")
    return count


def signed(s):
    app, kit, policy, result = s.component("signedlib", "signed32")
    hosts = [p for arch in ("arm64", "x86_64")
             for p in s.link(CLIENTS / "signed32.c", kit, "signed32", "signed-" + arch,
                             CLIENTS / "signed32.rs", arch=arch)]
    verified = s.verify(kit, policy, hosts)
    entries = json.loads(policy.read_bytes())["exports"]
    proofs = {"program_machine_code", "program_sized", "pel_main_unique", "xprogram_machine_code", "xprogram_sized"}
    typed = {"signed32_" + name: (args, ret) for name, args, ret in [
        ("choose", ["usize", "i32", "usize"], "usize"),
        ("minimum", ["i32", "i32"], "i32"),
        ("get_i32", ["&[u64]", "usize", "i32"], "i32"),
        ("store_sign", ["i32", "&mut [u8]"], "i32"),
        ("sign_i32", ["i32"], "i32"),
        ("saturating_inc", ["i32"], "i32"),
        ("saturating_neg", ["i32"], "i32"),
    ]}
    require(len(entries) == 12 and verified["body_sha256"] == result["code"] and
            all(proofs <= set(verified["exports"][symbol]["checked_theorems"])
                and "2147483648" in entry["review"]["pel_main_ensures"] for symbol, entry in entries.items()),
            "incomplete signed arithmetic proof")
    require({k: (entries[k]["parameters"], entries[k].get("result", "usize"))
             for k, v in verified["exports"].items() if "program_i32" in v["checked_theorems"]} == typed
            and "pel_main_unique_b" in verified["exports"]["signed32_store_sign"]["checked_theorems"],
            "missing typed argument, result or output proof")
    bad = s.work / "changed.policy"
    bad.write_text(policy.read_text().replace("2147483648", "2147483647", 1))
    s.verify(kit, bad, reject="policy details or axiom set differ")
    claims = s.work / "claims"
    claims.mkdir()
    (claims / "proofs").symlink_to(kit / "proofs")
    for field, reason in [("parameters", "function parameters differ from policy"),
                          ("result", "function result type differs from policy")]:
        data = json.loads(policy.read_bytes())
        if field == "parameters":
            data["exports"]["signed32_choose"][field] = ["usize", "usize", "usize"]
        else:
            del data["exports"]["signed32_get_i32"][field]
        bad.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        s.run(s.verifier, "--assemble-library", claims, "--policy", bad, reject=reason, name="wrong signed " + field)
        require(sorted(p.name for p in claims.iterdir()) == ["proofs"], "wrong signed declaration left outputs")
    for filename, old, changed in [("signed32.h", "int32_t signed32_minimum", "size_t signed32_minimum"),
                                   ("signed32.rs", "signed32_minimum(a0: i32", "signed32_minimum(a0: usize")]:
        binding = kit / filename
        original = binding.read_text()
        require(old in original, "missing signed declaration")
        binding.write_text(original.replace(old, changed))
        s.verify(kit, policy, reject="library artifact differs: " + filename)
        binding.write_text(original)
    result.update(contracts={k: v["contract_sha256"] for k, v in entries.items()}, typed=typed,
                  linked=list(map(sha, hosts)), c_pairs=16 * (65536 + 16), rust_pairs=131072,
                  rejected_translations=signed_cases(s, app))
    return result


def dual_translations(s, library, expected, *extra):
    exports = sorted(p.parent for p in library.glob("build/library-1/*/*/main.pel"))
    require(len(exports) == expected, "unexpected dual library project count")
    pairs = [path for d in (*extra, *exports) for path in (d, d / "build")]
    checker = [sys.executable, "-I", "-B", s.share / "hol/roundtrip.py", "--quiet"]
    read = s.run(*checker, *pairs).decode()
    attack = s.run(*checker, "--attack", *pairs).decode()
    count = int(attack.split("under attack: ")[1].split()[0])
    require("0 differences" in read and "0 not caught" in attack and count > 0, "dual contract comparison")
    return count


def loop_cases(s, library):
    app = s.work / "loop-cases"
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    main = app / "main.pel"
    main.write_text("""pub fn main(n: usize) -> (r: usize)
    ensures r == n
{
    let mut i: usize = n;
    let mut count: usize = 0;
    while i != 0
        invariant
            i + count == n
        decreases i
    {
        i = i - 1;
        count = count + 1;
    }
    return count;
}
""")
    s.run(s.pel, "build", app)
    info = json.loads((app / "build/report.json").read_bytes())
    require(info["result_fixed"] and len(info["targets"]) == 2, "missing decreasing loop proof")
    count = dual_translations(s, library, 7, app)
    counter = """pub fn main(n: usize) -> (r: usize)
    ensures r == n
{
    let mut i: usize = 0;
    while i < n
        invariant i <= n
    {
        i = i + 1;
    }
    return i;
}
"""
    main.write_text(counter)
    s.run(s.pel, "build", app)
    require(len(json.loads((app / "build/report.json").read_bytes())["targets"]) == 2,
            "missing inferred loop proof")
    find = (library / "find_byte.pel").read_text().replace("fn find_byte(", "fn main(")
    total = (library / "sum_bytes.pel").read_text().replace("fn sum_bytes(", "fn main(")
    nested = counter.replace("i = i + 1;", "while i < n invariant i <= n decreases n - i { i = i; }")
    invalid = [
        ("stalled", counter.replace("i = i + 1;", "i = i;"), "measure of the loop is not shown to go down"),
        ("search", find.replace("as usize == target", "as usize != target"),
         "could not prove the postcondition on return from the loop"),
        ("sum", total.replace("    requires xs.len() <= 4294967296\n", ""),
         "loop invariant is not shown again after the body"),
        ("nested", nested, "measure of the loop is not shown to go down"),
    ]
    for label, text, reason in invalid:
        main.write_text(text)
        s.run(s.pel, "build", app, env={"PEL_FAST": "1", "PEL_OLD": "0"},
              reject=reason, name="invalid loop " + label)
        require(not (app / "build/report.json").exists(), "reused a loop proof after a rejected edit")
    return count


def dual_kit(s, folder, name, exports, mutable, jumps=None, max_stack=96):
    app, kit, policy, result = s.component(folder, name)
    hosts = [p for arch in ("arm64", "x86_64")
             for p in s.link(CLIENTS / (name + ".c"), kit, name, name + "-" + arch,
                             CLIENTS / (name + ".rs"), arch=arch)]
    verified = s.verify(kit, policy, hosts)
    entries = json.loads(policy.read_bytes())["exports"]
    needed = {"program_machine_code", "program_sized", "pel_main_unique", "xprogram_machine_code", "xprogram_sized"}
    require(set(entries) == {name + "_" + x for x in exports} and verified["body_sha256"] == result["code"],
            "missing dual code")
    sizes = {}
    for symbol, entry in entries.items():
        proved = set(verified["exports"][symbol]["checked_theorems"])
        require(needed <= proved and entry["stack_bytes"] <= max_stack,
                "incomplete function proof or stack regression for " + symbol)
        export = symbol.removeprefix(name + "_")
        outputs = entry["output"].split(",") if entry["output"] else []
        require(bool(outputs) == (export in mutable) and
                all("pel_main_unique_" + output in proved for output in outputs),
                "missing dual output proof for " + symbol)
        with zipfile.ZipFile(kit / "proofs" / (symbol + ".pack")) as src:
            data = src.read("program.x86_64")
        sizes[symbol] = len(data)
        require(len(backwards(data)) == (jumps or {}).get(export, 1),
                "unexpected backwards short jumps for " + symbol)
    proofs = {name + "_" + p.parents[1].name: p.stat().st_size
              for p in app.glob("build/library-1/*/*/build/xprogram.holproof")}
    require(proofs.keys() == entries.keys() and all(proofs.values()), "missing dual proof exports")
    result.update(contracts={k: v["contract_sha256"] for k, v in entries.items()},
                  linked=list(map(sha, hosts)), x86_bytes=sizes, x86_proof_bytes=proofs,
                  stack_bytes={k: v["stack_bytes"] for k, v in entries.items()})
    return app, kit, policy, result, verified, hosts


def backwards(data):
    return [i for i, op in enumerate(data[:-1]) if op == 0xeb and 0 <= i + 2 + data[i + 1] - 256 < i]


def changed_loop(s, kit, policy, target, position, label, mask=1):
    claims = s.work / "changed-code"
    proofs = claims / "proofs"
    proofs.mkdir(parents=True)
    for file in (kit / "proofs").iterdir():
        if file.name != target:
            (proofs / file.name).symlink_to(file)
    with zipfile.ZipFile(kit / "proofs" / target) as src, zipfile.ZipFile(proofs / target, "w") as dst:
        for member in src.infolist():
            data = src.read(member)
            if member.filename == "program.x86_64":
                at = position(data)
                data = data[:at] + bytes([data[at] ^ mask]) + data[at + 1:]
            dst.writestr(member, data)
    s.run(s.verifier, "--assemble-library", claims, "--policy", policy,
          reject="function bytes differ from xprogram_machine", name="invalid loop " + label)
    require(list(claims.iterdir()) == [proofs], "changed loop left library outputs")


def loops(s):
    exports = {"find_byte", "find_word", "find_from", "first_zero", "first_ge", "common_prefix", "sum_bytes"}
    app, kit, policy, result, _, _ = dual_kit(s, "scanlib", "scan", exports, ())
    changed_loop(s, kit, policy, "scan_find_byte.pack", lambda data: backwards(data)[0] + 1, "jump")
    result.update(c_cases=257 * 256 + 18, rust_cases=65536, rejected_translations=loop_cases(s, app))
    return result


def buffer_cases(s, library, kind, invalid, diagnose=False):
    app = s.work / (kind + "-cases")
    app.mkdir()
    (app / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    main = app / "main.pel"
    for label, function, old, new, reason in invalid:
        source = (library / (function + ".pel")).read_text()
        require(source.count(old) == 1, "expected a single edit in " + function)
        main.write_text(source.replace("fn " + function + "(", "fn main(").replace(old, new))
        env = {"PEL_FAST": "1", "PEL_OLD": "0"}
        if not diagnose:
            env["PEL_NO_DIAGNOSE"] = "1"
        s.run(s.pel, "build", app, env=env, reject=reason, name=f"invalid {kind} {label}")
        require(not (app / "build/report.json").exists(), "unexpected buffer proof after a rejected edit")


def buffers(s):
    exports = {"clear", "fill", "fill_prefix", "copy", "copy_prefix", "copy_until", "clear_until", "drop_prefix"}
    app, kit, policy, result, verified, originals = dual_kit(s, "bufferlib", "buffers", exports, exports)
    changed_loop(s, kit, policy, "buffers_fill.pack", lambda data: data.index(b"\x40\x88") + 2, "store")
    result.update(c_cases=257 * 257, rust_cases=65536, rejected_translations=dual_translations(s, app, 8),
                  x86_code=verified["x86_64_body_sha256"])
    buffer_cases(s, app, "buffer", [
        ("capacity", "copy", "    requires src.len() <= dst.len()\n", "", "a condition is not provable"),
        ("value", "fill", "out[i] = value as u8;", "out[i] = 0;", "loop invariant is not shown again"),
        ("position", "fill_prefix", "out[i] = value as u8;", "out[0] = value as u8;", "this invariant after the body"),
        ("source", "drop_prefix", "buf[i] = buf[i + start];", "buf[i] = buf[i];", "loop invariant is not shown again"),
    ], diagnose=True)
    before = (app / "drop_prefix.pel").read_text()
    source = before.split("    while i <")[0] + """    let mut pos = start;
    while pos < buf.len()
        invariant
            pos == i + start,
            pos <= buf.len(),
            forall j in 0..i: buf[j] == old(buf)[j + start],
            forall j in i..buf.len(): buf[j] == old(buf)[j]
        decreases buf.len() - pos
    {
        buf[i] = buf[pos];
        pos = pos + 1;
        i = i + 1;
    }
    return i;
}
"""
    (app / "drop_prefix.pel").write_text(source)
    other = s.work / "replacement.kit"
    s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", other, "--json", "--jobs", "4",
          name="replace buffers_drop_prefix")
    hosts = [p for arch in ("arm64", "x86_64")
             for p in s.link(CLIENTS / "buffers.c", other, "buffers", "buffers-alt-" + arch,
                             CLIENTS / "buffers.rs", arch=arch)]
    replacement = s.verify(other, policy, hosts)
    for field in ("body_sha256", "x86_64_body_sha256"):
        require({k for k, v in replacement[field].items() if verified[field][k] != v} == {"buffers_drop_prefix"},
                "unexpected change to the buffer library")
    s.verify(other, policy, [originals[0]], "linked bytes differ for buffers_drop_prefix")
    s.verify(other, policy, [originals[6]], "expected an ELF function of the proved size: buffers_drop_prefix")
    require(sha(policy) == result["policy_sha256"], "buffer policy changed")
    result["replacement"] = dict(linked=list(map(sha, hosts)), code=replacement["body_sha256"],
                                 x86_code=replacement["x86_64_body_sha256"])
    return result


def wordbuf(s):
    args = {
        "exchange": ["&mut [u64]", "usize", "usize"],
        "swap": ["&mut [u64]", "usize", "usize"],
        "fill": ["&mut [u64]", "usize"],
        "copy_prefix": ["&[u64]", "&mut [u64]"],
        "drop_prefix": ["&mut [u64]", "usize"],
        "widen": ["&[u8]", "&mut [u64]"],
        "copy_until": ["&[u64]", "&mut [u64]", "usize"],
        "reverse": ["&mut [u64]"],
    }
    app, kit, policy, result, verified, _ = dual_kit(s, "wordbuf", "wordbuf", args, args, {"exchange": 0, "swap": 0})
    review = json.loads(policy.read_bytes())
    entries = review["exports"]
    require(all(entries["wordbuf_" + name]["parameters"] == params for name, params in args.items()),
            "unexpected word buffer argument types")
    changed_loop(s, kit, policy, "wordbuf_fill.pack", lambda data: data.index(b"\x48\x89\x14\xc7") + 3,
                 "word scale", mask=0x40)
    claims = s.work / "wrong-width"
    claims.mkdir()
    (claims / "proofs").symlink_to(kit / "proofs")
    entries["wordbuf_copy_prefix"]["parameters"][1] = "&mut [u8]"
    wrong = s.work / "wrong.policy"
    wrong.write_text(json.dumps(review, indent=2, ensure_ascii=False) + "\n")
    s.run(s.verifier, "--assemble-library", claims, "--policy", wrong,
          reject="function parameters differ from policy", name="invalid wordbuf width")
    require(list(claims.iterdir()) == [claims / "proofs"], "rejected width left library outputs")
    buffer_cases(s, app, "wordbuf", [
        ("capacity", "widen", "    requires src.len() <= dst.len()\n", "", "a condition is not provable"),
        ("swap", "swap", "buf[j] = x;", "buf[j] = buf[i];", "the postcondition does not follow"),
        ("shift", "drop_prefix", "buf[i] = buf[i + start];", "buf[i] = buf[i];", "loop invariant is not shown again"),
        ("stop", "copy_until", "v as usize == stop", "v as usize != stop", "could not prove the postcondition"),
        ("reverse", "reverse", "buf[j] = x;", "buf[j] = buf[i];", "loop invariant is not shown again"),
        ("exchange", "exchange", "values[i] = value as u64;", "values[i] = previous;", "the postcondition does not follow"),
    ])
    result.update(c_cases=257 * 257, rust_cases=65536, rejected_translations=dual_translations(s, app, len(args)),
                  x86_code=verified["x86_64_body_sha256"], abi=verified["abi"])
    return result


def slices(s):
    exports = {"first_repeat", "first_of", "clear_blocks", "init_record", "write_field", "copy_pad", "concat"}
    writes = exports - {"first_repeat", "first_of"}
    jumps = {k: 2 for k in exports if k != "init_record"}
    app, kit, policy, result, verified, _ = dual_kit(s, "slicelib", "slices", exports, writes, jumps)
    changed_loop(s, kit, policy, "slices_first_of.pack", lambda data: backwards(data)[0] + 1, "inner jump")
    buffer_cases(s, app, "slice", [
        ("nested", "first_repeat", "t = t + 1;", "t = t;", "measure of the loop is not shown to go down"),
        ("step", "clear_blocks", "    requires block > 0\n", "", "measure of the loop is not shown to go down"),
        ("capacity", "write_field", "requires src.len() < dst.len()", "requires src.len() <= dst.len()",
         "a condition is not provable"),
        ("header", "init_record", "out[0] = header as u64;", "out[0] = 0;", "loop invariant is not shown where"),
        ("offset", "concat", "out[a.len() + i] = b[i];", "out[i] = b[i];", "loop invariant is not shown again"),
        ("gap", "concat", "forall k in 0..b.len(): out[a.len()", "forall k in 1..b.len(): out[a.len()",
         "exact mode: uniqueness unproved"),
        ("tail", "copy_pad", "dst[i] = 0;", "dst[i] = 1;", "loop invariant is not shown again"),
    ])
    result.update(c_cases=129 * 129, rust_cases=32768, rejected_translations=dual_translations(s, app, len(exports)),
                  x86_code=verified["x86_64_body_sha256"], abi=verified["abi"])
    return result


def paired(s):
    exports = {"put", "erase", "swap_at", "swap_all", "mirror", "split", "unzip", "byte_planes"}
    jumps = {"put": 0, "erase": 0, "swap_at": 0, "split": 2}
    app, kit, policy, result, verified, _ = dual_kit(s, "pairbuf", "paired", exports, exports, jumps)
    entries = json.loads(policy.read_bytes())["exports"]
    outputs = {k: e["output"].split(",") for k, e in entries.items()}
    require(all(len(names) == len(set(names)) == 2 for names in outputs.values()), "expected two separate output claims")
    changed_loop(s, kit, policy, "paired_mirror.pack", lambda data: data.index(b"\x45\x88\x14\x00"),
                 "second store", mask=1)
    claims = s.work / "changed-outputs"
    claims.mkdir()
    (claims / "proofs").symlink_to(kit / "proofs")
    wrong = s.work / "wrong.policy"
    for label, field, value, reason in [
        ("missing", "output", "lo", "function output count differs from proved ABI"),
        ("order", "output", "hi,lo", "unexpected uniqueness claim for pel_main_unique_hi"),
        ("access", "parameters", ["&[u64]", "&mut [u8]", "&[u8]"], "function parameters differ from policy"),
    ]:
        altered = json.loads(policy.read_bytes())
        altered["exports"]["paired_byte_planes"][field] = value
        wrong.write_text(json.dumps(altered, indent=2, ensure_ascii=False) + "\n")
        s.run(s.verifier, "--assemble-library", claims, "--policy", wrong, reject=reason, name="paired policy " + label)
        require(list(claims.iterdir()) == [claims / "proofs"], "rejected output policy left artifacts")
    buffer_cases(s, app, "paired", [
        ("missing", "put", "present[i] = 1;", "present[i] = 0;", "the postcondition does not follow"),
        ("erase", "erase", "values[i] = 0;", "values[i] = 1;", "the postcondition does not follow"),
        ("swap", "swap_at", "b[j] = x;", "b[j] = a[i];", "the postcondition does not follow"),
        ("size", "mirror", ", src.len() <= b.len()", "", "a condition is not provable"),
        ("gap", "mirror", "forall j in src.len()..b.len(): b[j] == old(b)[j]\n{",
         "forall j in src.len() + 1..b.len(): b[j] == old(b)[j]\n{", "exact mode: uniqueness unproved"),
        ("order", "split", "b[j] = src[a.len() + j];", "b[j] = src[j];", "loop invariant is not shown again"),
        ("odd", "unzip", "b[i] = src[i + i + 1];", "b[i] = src[i + i];", "loop invariant is not shown again"),
        ("high", "byte_planes", "hi[i] = (x >> 8) as u8;", "hi[i] = x as u8;", "loop invariant is not shown again"),
    ])
    result.update(c_cases=129 * 129, rust_cases=32768, rejected_translations=dual_translations(s, app, len(exports)),
                  x86_code=verified["x86_64_body_sha256"], abi=verified["abi"], outputs=outputs)
    return result


def packet(s):
    lib = s.example("netword")
    exports = {"get16", "get32", "unpack16", "unpack32", "octet", "swap"}
    writes = {"unpack16", "unpack32"}
    jumps = dict.fromkeys(exports - writes, 0)
    app, _, _, result, verified, _ = dual_kit(s, "packetlib", "packet", exports, writes, jumps, max_stack=384)
    require(set(result["dependencies"]) == {"netword"}, "missing package dependency")
    bad = s.work / "invalid"
    bad.mkdir()
    (bad / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    (bad / "main.pel").write_text((app / "get16.pel").read_text().replace("fn get16(", "fn main("))
    for name in ("pair.pel", "be16.peli"):
        shutil.copyfile(lib / name, bad / name)
    helper = (app / "half.pel").read_text()
    for label, old, new, reason in [
        ("result", "pair(b[i], b[i + 1])", "pair(b[i + 1], b[i])", "the postcondition does not follow"),
        ("requires", "i + 2 <=", "i + 3 <=", "what half requires does not follow"),
        ("cycle", "pair(b[i], b[i + 1])", "half(b, i)", "cannot inline recursive call to half"),
        ("mutable", "b: &[u8]", "b: &mut [u8]", "half needs a writable slice for b"),
        ("width", "b: &[u8]", "b: &[u64]", "half expects b to be a slice of u64"),
    ]:
        require(helper.count(old) == 1, "expected one helper edit")
        (bad / "half.pel").write_text(helper.replace(old, new))
        s.run(s.pel, "build", bad, env={"PEL_FAST": "1", "PEL_OLD": "0", "PEL_NO_DIAGNOSE": "1"},
              reject=reason, name="invalid helper " + label)
        require(not (bad / "build/report.json").exists(), "unexpected certificate for rejected helper")
    result.update(c_cases=65536, rust_cases=129 * 16, rejected_translations=dual_translations(s, app, len(exports)),
                  x86_code=verified["x86_64_body_sha256"], abi=verified["abi"])
    return result


def modules(s, native=False):
    package = s.example("delta")
    scan = s.example("scanwire")
    names = ["deltaencode", "deltadecode"]
    jobs = s.env["PEL_JOBS"]
    flags = ["--json", "--jobs", jobs, "--fast"]
    policies = {}
    initial = {}
    original = (package / "delta.pel").read_text()
    symbols = {"program_serves", "pel_public_law", "program_machine_code", "pel_main_unique_state"}
    common = {"public_lossless", "public_bytes", "public_encode", "public_decode", "spec_initial", "spec_initial_raw",
              "spec_frames_raw", "spec_frames", "spec_difference", "spec_integrate", "spec_transform", "spec_remember"}
    stages = {}
    raw = bytes(v for i in range(256) for j in range(256) for v in (i, j))
    data = raw * 8 + b"Pel\x00\xff\n"
    encoded = bytes((v - (data[i-1] if i else 0)) % 256 for i, v in enumerate(data))
    require(len(data) > 1048576, "expected more than one service read")

    def build(name, change):
        tag = name + ("-changed" if change else "")
        folder = s.work / (tag + ".kit")
        policy = policies[name]
        info = json.loads(s.run(s.pel, "build", "--app", s.work / name, "--policies", policy.parent,
                                "-o", folder, *flags, name="program " + tag))
        receipt = info["verification"]
        exe = folder / "linux-arm64" / name
        bundle = folder / (name + ".pack")
        require(info["verified"] and receipt["verified"] and receipt["target"] == "pel-linux-arm64-serve-state-1" and
                receipt["policy_sha256"] == info["policy_sha256"] == initial[name]["policy_sha256"] == sha(policy)
                and symbols <= set(receipt["checked_theorems"]) and receipt["elf_sha256"] == sha(exe)
                and info["executables"] == {"linux-arm64": sha(exe)}, "incomplete Pel program replay")
        work = info["proof_work"]
        missing = {"law", "main_body", "main_code", "delta_face"} - set(work["reused"])
        require(not missing, f"{tag} did not retain {sorted(missing)} from the caller")
        if change:
            old = stages[name]
            require({"delta_body", "program", "traces"} <= set(work["regenerated"])
                    and info["executables"] != old["executables"]
                    and info["packages"]["delta"]["sha256"] != old["packages"]["delta"]["sha256"]
                    and info["packages"]["scanwire"] == old["packages"]["scanwire"],
                    "edited package was not propagated")
        else:
            require(not work["regenerated"] and info["packages"] == initial[name]["packages"], "unchanged program work")
        stages[tag] = info
        source, answer = (data, encoded) if name == names[0] else (encoded, data)
        if native:
            require(s.run(exe, source=source) == answer, "native Pel stream differs")
        else:
            if s.crosscheck:
                s.services.append((exe, bundle, policy, receipt, None))
            s.guests.extend([(tag + "-stream", exe, source, answer, False),
                             (tag + "-bytes", exe, source[:1024], answer[:1024], "rounds"),
                             (tag + "-eof", exe, b"", b"", False),
                             (tag + "-full", exe, source[:8193], answer[:4096], "full"),
                             (tag + "-read-error", exe, b"", b"", "read-error")])
        return exe, bundle

    for name in names:
        app = s.example(name)
        folder = s.work / (name + ".policies")
        initial[name] = json.loads(s.run(s.pel, "policy", "--app", app, "-o", folder, *flags, name="draft " + name))
        policy = folder / (name + ".json")
        policies[name] = policy
        p = json.loads(policy.read_bytes())
        term = "public_" + name.removeprefix("delta")
        require(term in p["law"] and "public_lossless" in p["law"] and common <= p["review"].keys(),
                "missing executable inversion proof or definitions")
    left, right = (json.loads(p.read_bytes()) for p in policies.values())
    require(all(left["review"][k] == right["review"][k] for k in common)
            and left["contract_sha256"] != right["contract_sha256"]
            and initial[names[0]]["packages"] == initial[names[1]]["packages"]
            and set(initial[names[0]]["packages"]) == {"delta", "scanwire"}, "incompatible codec specifications")
    for change in (False, True):
        if change:
            altered = original.replace("if b < a {\n            return b + 256 - a;\n        }\n        return b - a;",
                                       "if a <= b {\n            return b - a;\n        }\n        return b + 256 - a;")
            require(altered != original, "expected the initial delta implementation")
            (package / "delta.pel").write_text(altered)
        (enc, bundle), (dec, _) = (build(name, change) for name in names)
        if not native:
            tag = "delta-changed" if change else "delta"
            s.guests.extend([(tag + "-roundtrip", enc, data, data, ("pipe", dec)),
                             (tag + "-reverse", dec, data, data, ("pipe", enc))])
    s.run(s.verifier, bundle, "--policy", policies[names[1]], reject="contract differs from policy")
    bad = s.work / "bad-output"

    def reject(path, content, reason):
        saved = path.read_bytes() if path.exists() else None
        path.write_text(content)
        s.run(s.pel, "build", "--app", s.work / names[0], "--policies", policies[names[0]].parent,
              "-o", bad, *flags, reject=reason, name="invalid program " + path.name)
        require(not bad.exists(), "invalid application left a published program")
        if saved is None:
            path.unlink()
        else:
            path.write_bytes(saved)

    manifest = scan / "pel.pkg.json"
    reject(manifest, manifest.read_text().replace("1.0.0", "2.0.0"), "package name or version mismatch for scanwire")
    cyclic = json.loads(manifest.read_bytes())
    cyclic["dependencies"] = [{"name": "delta", "version": "1.0.0", "path": "../delta"}]
    reject(manifest, json.dumps(cyclic), "dependency cycle")
    reject(s.work / names[0] / "delta.pel", original, "duplicate package source")
    reject(package / "delta.pel", original.replace("b + 256 - a", "b + 255 - a"), "does not follow")
    theorem = package / "inverse.thy"
    reject(theorem, theorem.read_text().replace("public_decode (public_encode a) = a",
                                                "public_decode (public_encode a) = SNil"), "main.law:")
    require(all(sha(policies[k]) == initial[k]["policy_sha256"] for k in names) and
            all(not list((s.work / k).glob("approved.*")) for k in [*names, "delta", "scanwire"]),
            "shared source or retained policies modified")
    return dict(programs=stages, bytes_per_stream=len(data), adjacent_pairs=65536, common_definitions=sorted(common))


def ownership(s):
    app, kit, policy, result = s.component("slotpool", "pool")
    hosts = s.link(CLIENTS / "slotpool.c", kit, "pool", "shared-pool")
    s.check_laws(result, kit, policy, hosts)
    require(result["laws"] == 5, "missing pool operations")
    data = json.loads(policy.read_bytes())
    entry = data["exports"]["pool_fetch"]
    require(entry["stack_bytes"] > 0, "stack check needs nonzero stack")
    entry["stack_bytes"] -= 16
    small = s.work / "stack.policy"
    small.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    s.verify(kit, small, reject="stack requirement differs from policy")
    law = app / "fetch.law"
    text = law.read_text()
    law.write_text(text.replace("r = 256", "r = 0"))
    bad = s.work / "invalid-pool"
    s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", bad, "--json", reject="main.law:")
    require(not bad.exists(), "published component with an unproved law")
    law.write_text(text)
    result.update(capacities=[0, 1, 2, 7, 15, 64, 127, 128, 254, 255], mixed_operations_per_host=327680,
                  retired_generations=255)
    return result


def abstraction(s):
    s.example("mapapi")
    original, hashed, policy, first = s.component("hashmap", "ledger")
    _, ordered, other, second = s.component("orderedmap", "ledger")
    require(policy.read_bytes() == other.read_bytes() and first["dependencies"] == second["dependencies"],
            "map policies or public sources differ")
    entries = json.loads(policy.read_bytes())["exports"]
    require(all("private_rep" not in x["review"] and "ledger_sound" in x["review"]
                and x["format"] == "pel-arm64-abstract-1" for x in entries.values()), "missing public review")
    require(first["code"]["ledger_lookup"] != second["code"]["ledger_lookup"], "expected distinct lookup code")
    for tag, kit, flags, result in [("hashed", hashed, [], first), ("ordered", ordered, ["-DORDERED"], second)]:
        hosts = s.link(CLIENTS / "ledger.c", kit, "ledger", tag, flags=flags)
        s.check_laws(result, kit, policy, hosts)
        require(result["laws"] == 5, "missing ledger operations")
    require(first["representation_sha256"] != second["representation_sha256"], "identical representations")
    mixed = s.work / "mixed"
    proofs = mixed / "proofs"
    shutil.copytree(hashed / "proofs", proofs)
    shutil.copyfile(ordered / "proofs/ledger_erase.pack", proofs / "ledger_erase.pack")
    s.run(s.verifier, "--assemble-library", mixed, "--policy", policy, "--json",
          reject="mixed private representations in library", name="mix two separately proved maps")
    require(not (mixed / "ledger.h").exists(), "published a mixed map")
    reduced = s.work / "small-map.policy"
    data = json.loads(policy.read_bytes())
    data["exports"]["ledger_change"]["stack_bytes"] -= 16
    reduced.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    s.verify(ordered, reduced, reject="stack requirement differs from policy")
    lookup = original / "lookup.pel"
    source = lookup.read_text()
    lookup.write_text(source.replace(" + old(h)[cell(q, old(h))]", " + 0").replace(" + h[513 + i] as usize", " + 0"))
    bad = s.work / "wrong-map"
    s.run(s.pel, "build", "--lib", original, "--policy", policy, "-o", bad, "--json",
          name="wrong value under matching private spec", reject="main.law:")
    require(not bad.exists(), "published an incorrect lookup")
    lookup.write_text(source)
    change = original / "change.pel"
    source = change.read_text()
    change.write_text(source.replace(" || h[257 + k] != q[1]", ""))
    s.run(s.pel, "build", "--lib", original, "--policy", policy, "-o", bad, "--json",
          name="stale handle accepted", reject="no proof")
    require(not bad.exists(), "published stale handle mutation")
    change.write_text(source)
    return dict(hashed=first, ordered=second, mixed_operations_per_implementation_per_host=131072,
                full_capacity=255, retired_generations=255)


def streams(s):
    app, kit, policy, result = s.component("stream", "stream")
    hosts = s.link(CLIENTS / "channel.c", kit, "stream", "channel")
    s.check_laws(result, kit, policy, hosts)
    require(result["laws"] == 7, "missing stream operations")
    for name, before, after in [("feed", "sq_cat (public_data h) q", "public_data h"),
                                ("sent", "sq_len (public_pending t) + sq_at q 0", "sq_len (public_pending t)")]:
        law = app / (name + ".law")
        original = law.read_text()
        require(before in original, f"missing {name} law")
        law.write_text(original.replace(before, after))
        bad = s.work / ("bad-" + name)
        s.run(s.pel, "build", "--lib", app, "--policy", policy, "-o", bad, "--json",
              name=f"drop bytes in {name}", reject="main.law:")
        require(not bad.exists(), "published false stream claim")
        law.write_text(original)
    result.update(payload_lengths=256, split_positions=32896, coalesced_frames=40, file_read_limits=[1, 4, 16, 64, 256, 1024],
                  transports=["file", "unix socketpair"], backpressure=True)
    return result


def commands():
    pairs = [
        ("put 42 70", "ok 1"), ("get 42", "value 1 70"), ("del 42 1", "gone"),
        ("get 42", "missing"), ("put 42 255", "ok 2"), ("cas 42 1 1", "stale"),
        ("get 42", "value 2 255"), ("del 42 1", "stale"), ("cas 42 2 0", "ok 2"),
        ("get 42", "value 2 0"), ("put 42 99", "ok 2"), ("put 256 1", "invalid"),
        ("get -2", "invalid"), ("", "invalid"), ("get 42 ", "invalid"),
        ("get 42", "value 2 99"), ("del 42 2", "gone"),
    ]
    for i in range(255):
        pairs.append((f"put {i} {255 - i}", "ok 3" if i == 42 else "ok 1"))
    pairs.extend([("put 255 1", "full"), ("get 255", "missing"), ("del 0 1", "gone"),
                  ("put 255 0", "ok 1"), ("get 255", "value 1 0"), ("get 42", "value 3 213")])
    return [(a.encode(), b.encode()) for a, b in pairs]


def frames(rows):
    return b"".join(bytes([len(row)]) + row for row in rows)


def service_run(exe, source):
    local, server = socket.socketpair()
    with local, server:
        local.settimeout(5)
        child = subprocess.Popen([exe], stdin=server, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        server.close()
        try:
            for i in range(0, len(source), 117):
                local.sendall(source[i:i + 117])
            local.shutdown(socket.SHUT_WR)
            with local.makefile("rb") as replies:
                reply = replies.read()
            out, err = child.communicate(timeout=5)
            require(child.returncode == 0 and not out and not err, f"service failed with {child.returncode}")
            return reply
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()


def application_test(s, kit, app, label, platform="macos-arm64"):
    requests, answers = zip(*commands())
    exe = kit / platform / app
    if app == "ledgerservice":
        source, expected = frames(requests), frames(answers)
        actual = service_run(exe, source)
        mode = "socket"
    else:
        source, expected = b"\n".join(requests), b"\n".join(answers) + b"\n"
        actual = s.run(exe, source=source, name=label)
        mode = False
    require(actual == expected, f"{label} command responses differ")
    if platform == "macos-arm64":
        s.guests.append((label, kit / "linux-arm64" / app, source, expected, mode))
    return len(requests)


def packages(s):
    api = s.example("mapapi")
    ledger = s.example("hashmap")
    s.example("stream")
    cli = s.example("ledgercli")
    service = s.example("ledgerservice")
    policy = s.work / "apps-policy"
    result = {}
    frozen = {}

    def snapshot():
        return {(p.parent.parent.name + "/" + p.stem): (p.stat().st_ino, p.stat().st_mtime_ns, p.stat().st_size)
                for p in (ledger / "build/library-1").glob("*/*/build/*.holproof")}

    def measure(label, project, reject=None):
        target = s.work / (label + ".app")
        action = "policy" if label == "initial" else "build"
        if action == "policy":
            target = policy
        flags = ["--policies", policy] if action == "build" else []
        before = snapshot()
        payload = s.run(s.pel, action, "--app", project, *flags, "-o", target, "--json", "--fast",
                        "--jobs", "8", name=label, reject=reject, profile=True)
        data = json.loads(payload)
        require(all(sha(p) == h for p, h in frozen.items()), "app policy was modified")
        record = result[label] = dict(s.commands[-1])
        require(record["peak_process_mib"] > 0, "missing process memory measurement")
        after = snapshot()
        record["updated_proofs"] = sorted(k for k in after if before.get(k) != after[k])
        record["removed_proofs"] = sorted(set(before) - set(after))
        if reject:
            require(not target.exists() and data["verified"] is False, "published a rejected application")
            return data
        packages = record["packages"] = data["packages"]
        if action == "policy":
            frozen.update({p: sha(p) for p in policy.glob("*.json")})
        else:
            require(not data["verified_host"] and data["verified_libraries"] == sorted(packages), "app boundary")
            for platform, value in data["executables"].items():
                require(value == sha(target / platform / project.name), "linked application changed")
            application_test(s, target, project.name, label)
        return packages["ledger"]

    first = measure("initial", service)
    cli_run = measure("cli", cli)
    svc_run = measure("service", service)
    require(first["sha256"] == cli_run["sha256"] == svc_run["sha256"] and cli_run["code"] == svc_run["code"]
            and cli_run["policy_sha256"] == svc_run["policy_sha256"], "different imports for CLI and service")
    for app in (cli_run, svc_run):
        require(all(not data["regenerated"] and data["reused"] for data in app["proof_work"].values()),
                "unchanged package was reproved")
    lookup = ledger / "lookup.pel"
    old = lookup.read_text()
    replacement = old.replace("return g as usize * 256 + h[513 + i] as usize;",
                              "let x = h[513 + i];\n    return x as usize + g as usize * 256;")
    lookup.write_text(replacement)
    compatible = measure("compatible", cli)
    require(compatible["policy_sha256"] == first["policy_sha256"] and compatible["sha256"] != first["sha256"]
            and compatible["code"]["ledger_lookup"] != cli_run["code"]["ledger_lookup"], "missed implementation edit")
    changed = {k for k, data in compatible["proof_work"].items() if data["regenerated"]}
    require(changed == {"ledger_lookup"} and "main_body" in compatible["proof_work"]["ledger_lookup"]["regenerated"],
            f"unexpected proof work for compatible change {changed}")
    lookup.write_text(old.replace("h[513 + i] as usize", "q[0] as usize"))
    invalid = measure("incorrect", cli, "no proof")
    require("lookup.pel:19" in invalid["error"], "missing diagnostic in package source")
    result["incorrect"]["location"] = "lookup.pel:19"
    lookup.write_text(replacement)
    restored = measure("restored", service)
    require(restored["code"] == compatible["code"], "service missed the restored implementation")
    law = ledger / "lookup.law"
    theory = api / "lookup.public.thy"
    statement, proof = theory.read_text(), law.read_text()
    theory.write_text(statement.replace("~ledger_live v (sq_at q 0) ==> r = 0", "~ledger_live v (sq_at q 0) ==> r <= 1"))
    law.write_text(proof.replace("    { assumption }\n    { assumption }\n    { assumption }",
                                  "    { assumption }\n    { intro; use h12; arith }\n    { assumption }"))
    measure("public-edit", cli, "contract differs from policy")
    require(result["public-edit"]["updated_proofs"] == ["lookup/law"], "unrelated law regenerated")
    theory.write_text(statement)
    law.write_text(proof)
    lookup.write_text(old)
    spec = cli / "pel.app.json"
    original = spec.read_bytes()
    bad = json.loads(original)
    bad["dependencies"][0]["version"] = "1.0.1"
    spec.write_text(json.dumps(bad))
    s.run(s.pel, "policy", "--app", cli, "-o", s.work / "bad-version",
          reject="package name or version mismatch", name="version mismatch")
    spec.write_bytes(original)
    manifest = api / "pel.pkg.json"
    original = manifest.read_bytes()
    bad = json.loads(original)
    bad["dependencies"] = [dict(name="ledger", version="1.0.0", path="../hashmap")]
    manifest.write_text(json.dumps(bad))
    s.run(s.pel, "policy", "--app", cli, "-o", s.work / "cycle", reject="dependency cycle", name="dependency cycle")
    manifest.write_bytes(original)
    collision = ledger / "public.thy"
    collision.write_text(statement)
    s.run(s.pel, "policy", "--app", cli, "-o", s.work / "collision",
          reject="duplicate package source", name="duplicate source")
    collision.unlink()
    result.update(commands_per_host=len(commands()), policy_sha256=sha(policy / "ledger.json"))
    return result


def replay(records):
    items = {}
    for i in range(0, len(records) - 2, 3):
        key, value, tag = records[i:i + 3]
        if tag == 1:
            items[key] = value
        elif tag == 0 and value == 0:
            items.pop(key, None)
        else:
            raise ValueError("invalid test record")
    return bytes(x for k in range(256) for x in (k in items, items.get(k, 0)))


def recovery(s, native, guest):
    def test(label, source, expected=b""):
        got = s.run(native, source=source, name=label)
        require(got == expected, f"recovery mismatch at {label}")
        s.guests.append((label, guest, source, expected, False))

    rows = [(0, 0), (1, 2), (255, 255), (1, 99), (1, None), (1, None), (255, None),
            (255, 0), (7, 255), (0, 211), (0, None), (1, 0), (23, 11), (23, 8), (255, 1), (1, 255)]
    data = bytes(x for key, value in rows for x in (key, value or 0, value is not None))
    suffix = bytes([23, 254, 1])
    for cut in range(len(data) + 1):
        prefix = data[:cut]
        request = cut.to_bytes(2, "little") + data
        expected = replay(prefix)
        test(f"interrupt-{cut}", b"W" + request)
        require((s.work / "recovery.log").read_bytes() == prefix, f"unexpected bytes at {cut}")
        test(f"recover-{cut}", b"R" + suffix, expected)
        repaired = prefix[:cut - cut % 3] + suffix
        require((s.work / "recovery.log").read_bytes() == repaired, f"unexpected repair at {cut}")
        test(f"reopen-{cut}", b"R", replay(repaired))
        if cut < len(data):
            test(f"failed-write-{cut}", b"Z" + request, expected)
            test(f"failed-reopen-{cut}", b"R", expected)
    for cut in range(3):
        test(f"cancel-{cut}", b"T" + (6 + cut).to_bytes(2, "little") + data)
        test(f"cancel-reopen-{cut}", b"R", replay(data[:6]))
    large = bytes(x for i in range(1200) for x in (i % 256, i // 7, 1))
    test("cross-buffer", b"W" + (len(large) - 1).to_bytes(2, "little") + large)
    test("cross-buffer-repair", b"R" + suffix, replay(large[:-1]))
    test("cross-buffer-reopen", b"R", replay(large[:-3] + suffix))
    s.guests.append(("filesystem-full", guest, b"L", b"", "quota"))
    return dict(interruption_points=len(data) + 1, zero_progress=len(data), cancel_positions=3,
                keys_per_comparison=256, malformed_tags=255, linux_tmpfs_quota_bytes=4096,
                injected=["zero progress", "invalid descriptor on sync", "invalid descriptor on close"],
                file_errors=["open", "read", "write", "truncate"], large_log_bytes=len(large) - 1)


def protocol_app(s, program, project, library, clients):
    sources, app = s.example(project), s.example(program)
    policies, product = s.work / "app-policies", s.work / "product"
    draft = json.loads(s.run(s.pel, "policy", "--app", app, "-o", policies, "--json", "--jobs", "8",
                             name=f"{program} policy"))
    policy = policies / (library + ".json")
    built = json.loads(s.run(s.pel, "build", "--app", app, "--policies", policies, "-o", product, "--json",
                             "--jobs", "8", name=f"{program} build"))
    dep = built["packages"][library]
    require(dep["policy_sha256"] == draft["packages"][library]["policy_sha256"] == sha(policy)
            and built["verified_libraries"] == [library] and not built["verified_host"], f"wrong {program} library")
    kit = product / "libraries" / library
    tests = [exe for name in clients for exe in s.link(CLIENTS / (name + ".c"), kit, library, name + "-test")]
    mac, guest = [product / platform / program for platform in ("macos-arm64", "linux-arm64")]
    result = dict(code=dep["code"], bytes=size(kit), proof_bundle_bytes=dep["proof_bundle_bytes"],
                  build_seconds=built["elapsed_seconds"], policy_sha256=sha(policy))
    s.check_laws(result, kit, policy, [*tests, mac, guest])
    return sources, kit, policy, tests, mac, guest, result


def storage(s):
    journal, kit, policy, clients, mac, guest, result = protocol_app(s, "kv", "journal", "journal", ["storage"])
    require(result["laws"] == 8 and result.get("protocol_export") == "journal_get", "missing journal protocol")
    cases = [
        (b"get 0\nput 0 0\nput 255 255\nput 42 2\nget 0\nsync\nclose\nput 9 9\n",
         b"missing\nok\nok\nok\nvalue 0\nok\nclosed\n"),
        (b"get 255\nget 9\nput 42 7\nget 42\ndel 0\nget 0\ndel 0", b"value 255\nmissing\nok\nvalue 7\nok\nmissing\nok\n"),
        (b"get 0\nget 42\nget 255\nput 7 256\nget 4 \n" + b"z" * 4096 + b"\nclose\n",
         b"missing\nvalue 7\nvalue 255\ninvalid\ninvalid\ninvalid\nclosed\n"),
    ]
    for i, (source, expected) in enumerate(cases):
        require(s.run(mac, source=source, name=f"kv-{i}") == expected, f"database case {i} failed")
        s.guests.append((f"kv-{i}", guest, source, expected, False))
    result.update(recovery(s, *clients))
    for name, before, after in [("written", "r = 2 /\\ public_fault t s", "r = 2 /\\ public_ready t s"),
                                ("resume", "sq_at t 5 = 0", "sq_at t 5 = 1")]:
        law = journal / (name + ".law")
        original = law.read_text()
        require(before in original, f"missing {name} law")
        law.write_text(original.replace(before, after))
        bad = s.work / ("bad-" + name)
        s.run(s.pel, "build", "--lib", journal, "--policy", policy, "-o", bad, "--json",
              name=f"false {name} claim", reject="main.law:")
        require(not bad.exists(), "published a false storage claim")
        law.write_text(original)
    close = journal / "close.pel"
    source = close.read_text()
    close.write_text(source.replace("q[0] <= 1", "q[0] < 2"))
    revised = s.work / "revised.policy"
    s.run(s.pel, "policy", "--lib", journal, "-o", revised, "--jobs", "8", name="revised close condition")
    same = json.loads(policy.read_bytes())
    changed = json.loads(revised.read_bytes())
    require(same["exports"]["journal_get"] != changed["exports"]["journal_get"], "stale protocol in new draft")
    same["exports"]["journal_close"] = changed["exports"]["journal_close"]
    mixed = s.work / "mixed-storage"
    mismatch = s.work / "mixed.policy"
    mismatch.write_text(json.dumps(same, ensure_ascii=False, indent=2) + "\n")
    shutil.copytree(kit / "proofs", mixed / "proofs")
    pack = mixed / "proofs/journal_close.pack"
    pack.unlink()
    (rechecked,) = (journal / "build/library-1").glob("*/close")
    s.run(s.pel, "pack", rechecked, "-o", pack, "--model", mixed / "proofs/shared.model")
    s.run(s.verifier, "--assemble-library", mixed, "--policy", mismatch, "--json",
          reject="protocol contract mismatch for journal_close", name="protocol with a different close contract")
    require(not (mixed / "journal.h").exists(), "published a protocol with the wrong close operation")
    close.write_text(source)
    return result


def actors(s):
    sources, _, policy, _, mac, guest, result = protocol_app(s, "mailrelay", "mailbox", "mail", ["mailbox", "broker"])
    require(result["laws"] == 6 and result.get("protocol_export") == "mail_seal", "missing mailbox protocol")
    lengths = [0, 1, 255, 256, 257, 4096, 16384]
    for length in lengths:
        data = bytes((i * i + 37 * i + i // 256) % 256 for i in range(length))
        label = f"relay-{length}"
        require(s.run(mac, source=data, name=label) == data, f"lost or reordered messages for {label}")
        s.guests.append((label, guest, data, data, False))
    for label, file, before, after in [
        ("wrong order", "consume.law", "r = sq_at a (sq_len b)", "r = sq_at a 0"),
        ("duplicate", "seal.protocol.thy", "then sq_push b r else b", "then sq_push (sq_push b r) r else b"),
        ("lost", "seal.protocol.thy", "then sq_push a x else a", "then a else a"),
        ("early EOF", "seal.protocol.thy", "then sq_at h 3 * 2 else 1", "then 2 else 1"),
    ]:
        law = sources / file
        original = law.read_text()
        require(before in original, f"missing {label} condition")
        law.write_text(original.replace(before, after))
        bad = s.work / ("bad-" + label)
        s.run(s.pel, "build", "--lib", sources, "--policy", policy, "-o", bad, "--json",
              "--jobs", "6", name=label, reject="main.law:")
        require(not bad.exists(), "published a false queue claim")
        law.write_text(original)
    result.update(actors=["producer", "broker", "consumer"], capacities=[1, 2, 3, 7, 63, 127, 128, 254, 255],
                  mixed_commands_per_host=65536 * 9, exhaustive_schedules_per_host=2 * (5 ** 8),
                  exhaustive_capacities=[1, 2], schedule_length=8, role_or_disconnect_errors=6,
                  relay_lengths=lengths, backpressure_messages=2048)
    return result


def executable_delivery(s, name, stateful, pin=False, shared=None, file=False, stream=None, command=None):
    service = not (file or stream or command)
    kind = ["--serve"] if service else []
    project = s.example(name)
    for filename in ("approved.lock", "approved.text"):
        (project / filename).unlink(missing_ok=True)
    policy = s.work / f"{name}.policy"
    bundle = s.work / f"{name}.pack"
    model = shared or s.work / f"{name}.model"
    exe = s.work / f"{name}.elf"
    s.run(s.pel, "build", project)
    s.run(s.pel, "pack", project, "-o", bundle, *kind, reject="pel approve")
    scope = ["--all"] if command else []
    review = json.loads(s.run(s.pel, "review", project, *scope, "--json"))
    s.run(s.pel, "approve", project, *scope, "--expect", review["proposed_lock_sha256"])
    s.run(s.pel, "build", project, env={"PEL_APPROVED": "1"})
    s.run(s.pel, "policy", project, "-o", policy, *kind, *(["--pin-steps"] if pin else []))
    if not shared:
        s.run(s.pel, "model", project, "-o", model, *kind)
    s.run(s.pel, "pack", project, "-o", bundle, "--model", model, *kind)
    extension = "serve" if service else "linux"
    original = project / "build" / f"{name}.{extension}"
    flags = ["--policy", policy, "--model", model, "--json"]
    result = json.loads(s.run(s.verifier, bundle, *flags, "--elf", original, "--extract", exe,
                              env={"PATH": "/nonexistent"}, name=f"verify {name}.{extension}"))
    checked = set(result["checked_theorems"])
    if command:
        target = COMMANDS["TARGET"]
        expected = COMMANDS["CLAIMS"]
    elif stream:
        target = "pel-linux-arm64-stream-2"
        expected = {"program_contract", "program_sized", "program_traces", "linux_made", "linux_sized",
                    "pel_main_unique", "pel_main_unique_out"}
    elif file:
        target = "pel-linux-arm64-file-1"
        expected = {"program_machine_code", "program_file", "file_ready", "file_made", "file_sized",
                    "pel_main_unique_state", "pel_main_unique_out"}
    else:
        target = "pel-linux-arm64-serve-state-1" if stateful else "pel-linux-arm64-serve-1"
        expected = {"program_machine_code", "program_again", "program_serves", "served_made", "served_sized"}
        expected.update({"program_first", "program_next", "pel_main_unique_state"} if stateful else {"program_start"})
    spec = json.loads(policy.read_text())
    require(result["verified"] and expected <= checked and ("counted_steps" in spec) == pin
            and result["target"] == spec["format"] == target
            and result["elf_sha256"] == sha(exe) == sha(original) and result["policy_sha256"] == sha(policy)
            and ("state" in spec) == stateful, f"incomplete service verification for {name}")
    if s.crosscheck:
        s.services.append((exe, bundle, policy, result, model))
    if s.installation:
        sample = {"count": "count-sequence", "upcase": "upcase-stream", "kvwire": "kvwire-bytes-2", "filekv": "filekv-restart"}
        s.reproduce(project, service, policy, result, command or stream or sample[name])
    if service:
        s.guests.append((name + "-eof", exe, b"", b"", False))
    return exe, bundle, policy, model, result


def file_reference(before, commands, capacity=65535, room=None):
    table = {}
    used = 0
    for i in range(0, len(before) - 2, 3):
        key, value, op = before[i:i + 3]
        if used == capacity:
            return b"", before, 2
        if op == 1:
            table[key] = value
        elif op == value == 0:
            table.pop(key, None)
        else:
            return b"", before, 2
        used += 1
    disk = bytearray(before[:3 * used])
    answers = bytearray()
    for i in range(0, len(commands), 3):
        key = commands[i]
        answers.append(int(key in table))
        if i + 1 == len(commands):
            return bytes(answers), bytes(disk), 2
        answers.append(table.get(key, 0))
        if i + 2 == len(commands):
            return bytes(answers), bytes(disk), 2
        value, op = commands[i + 1:i + 3]
        if op == 2 and value == 0:
            answers.append(0)
        elif op == 1 or op == value == 0:
            if used == capacity:
                answers.append(2)
                continue
            if room is not None and len(disk) + 3 > room:
                disk.extend(commands[i:i + room - len(disk)])
                return bytes(answers), bytes(disk), 2
            disk.extend(commands[i:i + 3])
            if op:
                table[key] = value
            else:
                table.pop(key, None)
            answers.append(0)
            used += 1
        else:
            answers.append(1)
    return bytes(answers), bytes(disk), 0


def file_cases(exe):
    tests = []
    last = None

    def add(label, source, before, mode="", force=None):
        nonlocal last
        old = last if before is None else before
        expected, after, status = force or file_reference(old, source, room=4096 if mode == "quota" else None)
        if mode == "interrupt":
            require(status == 0 and expected[-1] == 0, "interrupt must follow a successful operation")
            status = -1
        tests.append(("filekv-" + label, exe, source, expected,
                      dict(before=before, after=after, status=status, mode=mode)))
        last = after

    record = bytes([21, 255, 1])
    read = bytes([21, 0, 2])
    delete = bytes([21, 0, 0])
    add("empty", b"", b"")
    add("insert-kill", record, b"", "interrupt")
    add("after-kill", read, None)
    add("delete-kill", delete, None, "interrupt")
    add("deleted", read, None)
    add("restart", record + read + delete + read, record + b"\xff\xff", "rounds")
    queries = bytes(x for k in range(256) for x in (k, 0, 2))
    fixture = bytes(x for k in range(16) for x in (k % 6, 0 if k % 3 == 0 else 17 * k, int(k % 3 != 0)))
    for n in range(len(fixture) + 1):
        add(f"tear-{n}", queries + record + queries, fixture[:n])
        add(f"reopen-{n}", queries, None)
    for b in range(2, 256):
        add(f"bad-tag-{b}", read, record + bytes([0, 0, b]) + delete)
    for value in range(1, 256):
        add(f"bad-delete-{value}", read, record + bytes([255, value, 0]))
    mixed = bytes(x for key in range(256) for operation in [
        (key, key, 1), (key, 0, 2), (key, 1, 0), (key, 255 - key, 1), (key, 254, 2),
        (key, 0, key), (key, 0, 0), (key, 0, 2)] for x in operation)
    add("all-opcodes", mixed, b"", "rounds")
    add("all-keys", bytes(x for k in range(256) for x in (k, k, 1)), b"")
    add("all-values", queries, None)
    for tail in [1, 2]:
        add(f"command-{tail}", delete + record[:tail], record)
        add(f"resume-{tail}", read, None)
    for boundary in [255, 256, 257, 65534, 65535, 65536]:
        add(f"length-{boundary}", read + delete + record + read, record * boundary + b"\xff\xff")
        add(f"at-{boundary}", read, None)
    for mode in ["missing", "sync-error", "write-only", "read-error", "output-error"]:
        add(mode, read, record, mode, (b"", record, 2))
    add("no-truncate", read, record + b"!", "read-only", (b"", record + b"!", 2))
    add("no-append", delete, record, "read-only", (bytes([1, 255]), record, 2))
    add("no-space", record, record * 1365, "quota")
    add("repair-space", delete, tests[-1][4]["after"])
    add("restart-space", read, None)
    return tests


def reject_law(s, project, expected, altered, label):
    law = project / "main.law"
    before = law.read_text()
    prefix, match, suffix = before.rpartition(expected)
    require(match, f"missing {label} condition")
    law.write_text(prefix + altered + suffix)
    change = json.loads(s.run(s.pel, "review", project, "--json"))
    require(any(x["key"] == "main.law" and x["change"] != "same" for x in change["items"]), "unnoticed trace claim")
    s.run(s.pel, "build", project, reject="main.law")
    s.run(s.pel, "approve", project, "--expect", change["proposed_lock_sha256"])
    s.run(s.pel, "build", project, reject="main.law:", name=label)
    law.write_text(before)


def files(s):
    exe, bundle, policy, model, result = executable_delivery(s, "filekv", True, file=True)
    project = s.work / "filekv"
    spec = json.loads(policy.read_text())
    require("pel_public_law" in result["checked_theorems"] and
            all(term in spec["law"] for term in ("fd_reaches", "public_store", "fd_safe", "public_issue",
                                                 "public_restart", "public_recovery")) and
            {"public_store", "public_state", "public_issue", "public_operation", "public_move", "public_step",
             "public_apply", "public_fail", "public_record", "public_status", "public_accept", "public_restart",
             "public_reopen", "public_saved", "public_select", "public_fold", "public_last", "public_synced",
             "public_initial", "public_work", "public_fresh", "public_log", "public_values", "public_trim",
             "public_prefix", "public_anchor"} <= spec["review"].keys(),
            "missing file trace guarantee")
    report = json.loads(s.run(s.pel, "report", project, "--json"))
    require(report["shape"] == "file" and report["stack_bytes"] == 192 and len(report["targets"]) == 1
            and report["targets"][0]["entry_theorem"] == "program_file"
            and not any((project / "build" / n).exists() for n in ("filekv", "filekv.serve")),
            "file target did not produce an exclusive Linux entry point")
    s.run(s.pel, "pack", project, "-o", s.work / "invalid.pack", "--serve", reject="service delivery requires")
    forged = s.work / "forged.pack"
    output = s.work / "forged.elf"
    with zipfile.ZipFile(bundle) as src, zipfile.ZipFile(forged, "w") as dst:
        for item in src.infolist():
            data = bytearray(src.read(item))
            if item.filename == "file.elf":
                data[256 + 236] ^= 1
            dst.writestr(item, data)
    s.run(s.verifier, forged, "--policy", policy, "--model", model, "--extract", output, reject="ELF code differs")
    require(not output.exists(), "a modified file operation was extracted")
    plan = file_cases(exe)
    s.guests.extend(plan)
    config = project / "pel.toml"
    original = config.read_text()
    config.write_text(original.replace('target = "file"', 'target = "executable"'))
    s.run(s.pel, "build", project, reject="main.target")
    config.write_text(original)
    reject_law(s, project, "else CommitRecord k v tag", "else ReplyStatus 0", "acknowledgement without sync")
    cut = "public_state u = if sq_len (public_initial u) = sq_len (public_synced t) + "
    reject_law(s, project, cut + "3", cut + "2", "recovery of an incomplete record")
    for name in ["approved.lock", "approved.text"]:
        (project / name).unlink()
    main = project / "main.pel"
    main.write_text(main.read_text().replace("input.len() <= 1", "input.len() == 1"))
    s.run(s.pel, "build", project, reject="the file target gives")
    return dict(verification=result, executions=len(plan), byte_cuts=49, invalid_records=509,
                records_limit=65535, kill_after_ack=2, quota_bytes=4096)


def wire_reply(source):
    table = {}
    answers = bytearray()
    for i in range(0, len(source), 3):
        key = source[i]
        answers.append(int(key in table))
        if i + 1 == len(source):
            break
        answers.append(table.get(key, 0))
        if i + 2 == len(source):
            break
        value, tag = source[i+1:i+3]
        if tag == 1:
            table[key] = value
        elif tag == 0 and not value:
            table.pop(key, None)
        elif tag != 2 or value:
            answers.append(1)
            continue
        answers.append(0)
    return bytes(answers)


def wire_service(s):
    exe, _, policy, _, checked = executable_delivery(s, "kvwire", True)
    spec = json.loads(policy.read_text())
    require("pel_public_law" in checked["checked_theorems"] and "treaches" in spec["law"] and
            {"public_prefix", "public_read", "public_sent", "public_reply"} <= spec["review"].keys(),
            "missing service trace guarantee")
    source = bytes(x for key in range(256) for record in [
        (key, key, 1), (key, 0, 2), (key, 1, 0), (key, 255 - key, 1), (key, 254, 2),
        (key, 0, key), (key, 0, 0), (key, 0, 2)] for x in record)
    large = source * 172
    answer = wire_reply(large)
    require(s.run(exe.parent / "kvwire/build/kvwire", source=source) == answer[:len(source)], "native wire result")
    for tail in range(3):
        data = source + b"\xff\x00"[:tail]
        s.guests.append((f"kvwire-bytes-{tail}", exe, data, wire_reply(data), "rounds"))
    s.guests.extend([("kvwire-bulk", exe, large, answer, False),
                     ("kvwire-full", exe, source, answer[:4096], "full"),
                     ("kvwire-read-error", exe, b"", b"", "read-error")])
    reject_law(s, s.work / "kvwire", "public_sent t = public_reply (public_read t)",
               "public_sent t = public_read t", "false wire trace")
    return dict(verification=checked, bulk_bytes=len(large), one_byte_rounds=[len(source)+i for i in range(3)],
                device_full_prefix=4096, all_byte_keys=True, all_operation_tags=True)


def services(s):
    count, bundle, policy, model, stateful = executable_delivery(s, "count", True, pin=True)
    upcase, normal, stateless, shared, split = executable_delivery(s, "upcase", False, shared=model)
    wire = wire_service(s)
    source = bytes(range(256)) * 4
    s.guests.extend([("count-sequence", count, source, bytes(48 + i % 10 for i in range(len(source))), "rounds"),
                     ("count-restart", count, b"again", b"01234", "rounds"),
                     ("upcase-sequence", upcase, source, source.upper(), "rounds"),
                     ("upcase-stream", upcase, source * 1025, source.upper() * 1025, False)])
    batch = s.work / "batch.pack"
    s.run(s.pel, "pack", s.work / "count", "-o", batch, reject="split batch build")
    s.run(s.pel, "pack", s.work / "upcase", "-o", batch, "--model", shared)
    if s.installation:
        app = s.work / "upcase"
        approved = s.work / "batch.policy"
        s.run(s.pel, "policy", app, "-o", approved)
        elf = app / "build/upcase.linux"
        receipt = json.loads(s.run(s.verifier, batch, "--policy", approved, "--model", shared, "--elf", elf, "--json"))
        s.guests.append(("upcase-batch", elf, source, source.upper(), False))
        s.reproduce(app, False, approved, receipt, "upcase-batch")
    s.run(s.verifier, batch, "--policy", stateless, "--model", shared, reject="bundle target differs")
    s.run(s.verifier, normal, "--policy", stateless, "--model", shared, "--elf", s.work / "upcase/build/upcase.linux",
          reject="supplied ELF differs")
    altered = s.work / "changed.policy"
    altered.write_text(policy.read_text().replace('"state": "state"', '"state": "out"'))
    s.run(s.verifier, bundle, "--policy", altered, "--model", model, reject="invalid state slice")
    output = s.work / "not-verified"
    for offset, reason in ((162, "ELF header"), (256, "ELF code")):
        corrupt = s.work / f"changed-{offset}.pack"
        with zipfile.ZipFile(bundle) as source_zip, zipfile.ZipFile(corrupt, "w") as modified:
            for item in source_zip.infolist():
                data = bytearray(source_zip.read(item))
                if item.filename == "service.elf":
                    data[offset] ^= 1
                modified.writestr(item, data)
        s.run(s.verifier, corrupt, "--policy", policy, "--model", model, "--extract", output, reject=reason)
        require(not output.exists(), "failed service verification wrote an executable")
    return dict(count=stateful, upcase=split, kvwire=wire, exchanges_per_process=len(source), stream_bytes=len(source) * 1025)


PHASES = {"library": library, "registers": registers, "portability": portability, "conversions": conversions,
          "signed": signed, "loops": loops, "buffers": buffers, "wordbuf": wordbuf, "slices": slices, "paired": paired,
          "packet": packet, "ownership": ownership,
          "abstraction": abstraction, "streams": streams,
          "packages": packages, "modules": modules, "storage": storage, "actors": actors, "services": services, "files": files}
LANGUAGE = runpy.run_path(str(ROOT / "hol/language.py"), init_globals={
    "sha": sha, "require": require, "dual_kit": dual_kit, "dual_translations": dual_translations,
    "changed_loop": changed_loop, "executable_delivery": executable_delivery
})
PHASES.update(LANGUAGE["PHASES"])
COMMANDS = runpy.run_path(str(ROOT / "hol/commandcheck.py"), init_globals={
    "require": require, "executable_delivery": executable_delivery, "translations": LANGUAGE["translations"],
    "entry_checks": LANGUAGE["entry_checks"]
})
PHASES["utilities"] = COMMANDS["utilities"]
PHASES["endpoints"] = COMMANDS["endpoints"]
ENTRY_TESTS = {
    "translations": LANGUAGE["translations"],
    "sha": sha, "require": require, "build": LANGUAGE["build"], "entry_checks": LANGUAGE["entry_checks"],
    "check_replay": runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"]
}
REGIONS = runpy.run_path(str(ROOT / "hol/regions.py"), init_globals=ENTRY_TESTS)
PHASES["regions"] = REGIONS["regions"]
CALLS = runpy.run_path(str(ROOT / "hol/calls.py"), init_globals={
    "sha": sha, "require": require, "build": LANGUAGE["build"], "dual_translations": dual_translations,
    "check_replay": runpy.run_path(str(ROOT / "hol/loopbudget.py"))["check_replay"],
    "CLIENTS": CLIENTS
})
PHASES["calls"] = CALLS["calls"]
ATOMICS = runpy.run_path(str(ROOT / "hol/atomics.py"), init_globals=ENTRY_TESTS)
PHASES["atomics"] = ATOMICS["atomics"]
CODEGEN = runpy.run_path(str(ROOT / "hol/codegen.py"), init_globals={
    **ENTRY_TESTS, "CLIENTS": CLIENTS, "dual_translations": dual_translations, "application": CALLS["application"]
})
PHASES["codegen"] = CODEGEN["codegen"]
PHASES["integer"] = CODEGEN["integer"]
PHASES["loop"] = CODEGEN["rotation"]
PHASES["compose"] = CODEGEN["composition"]
PHASES["packed"] = CODEGEN["packed"]
PHASES["stores"] = CODEGEN["stores"]
PHASES["ranges"] = CODEGEN["ranges"]
PHASES["bulk"] = CODEGEN["bulk"]
PHASES["resize"] = CODEGEN["resize"]
PHASES["vector"] = CODEGEN["vector"]
PHASES["sequence"] = CODEGEN["sequence"]
PHASES["reserve"] = CODEGEN["reserve"]
PHASES["batch"] = CODEGEN["batch"]
PHASES["within"] = CODEGEN["within"]
PHASES["homes"] = CODEGEN["homes"]
PHASES["handoff"] = CODEGEN["handoff"]
RECORDS = runpy.run_path(str(ROOT / "hol/fieldcheck.py"), init_globals={
    "dual_translations": dual_translations, "proof_sets": CODEGEN["proof_sets"],
    "check_replay": ENTRY_TESTS["check_replay"], "CLIENTS": CLIENTS
})
PHASES["fields"] = RECORDS["fields"]
PHASES["arenas"] = runpy.run_path(str(ROOT / "hol/arenacheck.py"), init_globals={
    "record_library": RECORDS["record_library"]
})["arenas"]
VECTORS = runpy.run_path(str(ROOT / "hol/veccheck.py"), init_globals={"record_library": RECORDS["record_library"]})
PHASES.update({k: VECTORS[k] for k in VECTORS["CALLS"]})
PARTITIONS = runpy.run_path(str(ROOT / "hol/modulecheck.py"), init_globals={
    "dual_translations": dual_translations, "proof_sets": CODEGEN["proof_sets"]
})
PHASES["partitions"] = PARTITIONS["partitions"]
PHASES["units"] = runpy.run_path(str(ROOT / "hol/unitcheck.py"))["units"]
PHASES["windows"] = runpy.run_path(str(ROOT / "hol/readcheck.py"), init_globals={
    "record_library": RECORDS["record_library"]
})["windows"]
PHASES["nested"] = runpy.run_path(str(ROOT / "hol/nestedcheck.py"), init_globals={
    "record_library": RECORDS["record_library"], "record_project": RECORDS["record_project"]
})["nested"]
PHASES["variants"] = runpy.run_path(str(ROOT / "hol/variantcheck.py"), init_globals={
    "record_library": RECORDS["record_library"]
})["variants"]
PHASES["lean"] = runpy.run_path(str(ROOT / "hol/leancheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["lean"]
PHASES["guidance"] = runpy.run_path(str(ROOT / "hol/guidancecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["guidance"]
PHASES["spans"] = runpy.run_path(str(ROOT / "hol/windowcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["spans"]
PHASES["mutable"] = runpy.run_path(str(ROOT / "hol/mutablecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["mutable"]
PHASES["lanes"] = runpy.run_path(str(ROOT / "hol/lanecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["lanes"]
PHASES["returns"] = runpy.run_path(str(ROOT / "hol/returncheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["returns"]
PHASES["slots"] = runpy.run_path(str(ROOT / "hol/slotcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["slots"]
PHASES["remap"] = runpy.run_path(str(ROOT / "hol/mapcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["remap"]
PHASES["narrow"] = runpy.run_path(str(ROOT / "hol/conversioncheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["conversions"]
PHASES["samples"] = runpy.run_path(str(ROOT / "hol/samplecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["samples"]
PHASES["decisions"] = runpy.run_path(str(ROOT / "hol/decisioncheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["decisions"]
PHASES["forwarding"] = runpy.run_path(str(ROOT / "hol/forwardcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["forwarding"]
PHASES["transfers"] = runpy.run_path(str(ROOT / "hol/transfercheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["transfers"]
PHASES["grouped"] = runpy.run_path(str(ROOT / "hol/groupcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["grouped"]
PHASES["equations"] = runpy.run_path(str(ROOT / "hol/equationcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["equations"]
PHASES["views"] = runpy.run_path(str(ROOT / "hol/viewcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["views"]
PHASES["fieldviews"] = runpy.run_path(str(ROOT / "hol/fieldviewcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["fieldviews"]
PHASES["outcomes"] = runpy.run_path(str(ROOT / "hol/outcomecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["outcomes"]
PHASES["scoped"] = runpy.run_path(str(ROOT / "hol/scopedcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["scoped"]
PHASES["dispatch"] = runpy.run_path(str(ROOT / "hol/dispatchcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["dispatch"]
PHASES["heap"] = runpy.run_path(str(ROOT / "hol/heapcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["heap"]
PHASES["gvec"] = runpy.run_path(str(ROOT / "hol/gveccheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["gvec"]
PHASES["utext"] = runpy.run_path(str(ROOT / "hol/utextcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["utext"]
PHASES["collections"] = runpy.run_path(str(ROOT / "hol/collectionscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["collections"]
PHASES["propagate"] = runpy.run_path(str(ROOT / "hol/propagatecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["propagate"]
PHASES["tableview"] = runpy.run_path(str(ROOT / "hol/tableviewcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["tableview"]
PHASES["wordvalues"] = runpy.run_path(str(ROOT / "hol/wordvaluescheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["wordvalues"]
PHASES["placement"] = runpy.run_path(str(ROOT / "hol/placementcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["placement"]
PHASES["cursors"] = runpy.run_path(str(ROOT / "hol/cursorscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["cursors"]
PHASES["guards"] = runpy.run_path(str(ROOT / "hol/guardscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["guards"]
PHASES["extents"] = runpy.run_path(str(ROOT / "hol/extentscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["extents"]
PHASES["ownedslots"] = runpy.run_path(str(ROOT / "hol/ownedslotscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["ownedslots"]
PHASES["results"] = runpy.run_path(str(ROOT / "hol/resultscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["results"]
PHASES["trycollect"] = runpy.run_path(str(ROOT / "hol/trycollectcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["trycollect"]
PHASES["limitlib"] = runpy.run_path(str(ROOT / "hol/limitcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["limitlib"]
PHASES["rangelib"] = runpy.run_path(str(ROOT / "hol/rangecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["rangelib"]
PHASES["lendlib"] = runpy.run_path(str(ROOT / "hol/lendcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["lendlib"]
PHASES["pairlib"] = runpy.run_path(str(ROOT / "hol/paircheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["pairlib"]
PHASES["stackgate"] = runpy.run_path(str(ROOT / "hol/stackgatecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["stackgate"]
PHASES["stackargs"] = runpy.run_path(str(ROOT / "hol/stackargscheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["stackargs"]
PHASES["bloblib"] = runpy.run_path(str(ROOT / "hol/bloblibcheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["bloblib"]
PHASES["fifo"] = runpy.run_path(str(ROOT / "hol/fifocheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["fifo"]
PHASES["windowsafe"] = runpy.run_path(str(ROOT / "hol/windowsafecheck.py"), init_globals={
    "record_project": RECORDS["record_project"]
})["windowsafe"]
PHASES["mapped"] = runpy.run_path(str(ROOT / "hol/mappedcheck.py"))["mapped"]
PHASES["scopemap"] = runpy.run_path(str(ROOT / "hol/scopecheck.py"))["scopemap"]
PHASES["queue"] = runpy.run_path(str(ROOT / "hol/queuecheck.py"))["queue"]
FEATURES = dict(LANGUAGE["FEATURES"], region=REGIONS["region_loop"], calls=CALLS["call_loop"],
                transitions=ATOMICS["transitions"], atomic=ATOMICS["atomic_loop"], codegen=CODEGEN["codegen_loop"],
                integer=CODEGEN["integer_loop"], loop=CODEGEN["rotation_loop"], compose=CODEGEN["composition_loop"],
                packed=CODEGEN["packed_loop"], stores=CODEGEN["stores_loop"], ranges=CODEGEN["ranges_loop"],
                bulk=CODEGEN["bulk_loop"], resize=CODEGEN["resize_loop"], vector=CODEGEN["vector_loop"],
                sequence=CODEGEN["sequence_loop"], reserve=CODEGEN["reserve_loop"], batch=CODEGEN["batch_loop"],
                within=CODEGEN["within_edit_loop"])


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--phase", choices=PHASES, action="append")
    cli.add_argument("--kernel", default=os.environ.get("PEL_LINUX_KERNEL"))
    cli.add_argument("--receiver", action="store_true", help="repeat verification with the Linux receiver")
    cli.add_argument("--producer", type=Path, help="rebuild services, file, stream, command, region and atomic programs with this Linux ARM64 installation")
    installation = ROOT.parents[1] / "bin" if ROOT.parent.name == "share" else ROOT / "target/release"
    cli.add_argument("--bin", type=Path, default=installation)
    cli.add_argument("--client-toolchain", help="rustup toolchain for the C and Rust link tests")
    cli.add_argument("--cache", type=Path)
    cli.add_argument("--report", type=Path)
    cli.add_argument("--clause-times", action="store_true", help="show slow proof clauses for each build")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--workers", type=int, default=1)
    cli.add_argument("--timeout", type=int, default=900)
    args = cli.parse_args()
    if args.receiver and not args.kernel:
        cli.error("--receiver requires an ARM64 Linux kernel")
    if args.receiver:
        verifier = receiver_path(args.bin)
        if not verifier.is_file():
            cli.error(f"--receiver needs the Linux ARM64 verifier at {verifier}")
        if not Path(args.kernel).is_file():
            cli.error(f"Linux kernel file missing at {args.kernel}")
    if args.producer and (not args.receiver or not (args.producer / "bin/pel").is_file()
                          or args.phase and not set(args.phase).intersection({"services", "files", "readers", "utilities", "endpoints", "regions", "atomics"})):
        cli.error("--producer needs a Linux installation, --receiver and services, files, readers, utilities, endpoints, regions or atomics")
    start = time.monotonic()
    report = {}
    with tempfile.TemporaryDirectory(prefix="pel systems ") as tmp:
        root = Path(tmp)
        names = list(args.phase or PHASES)
        require(args.workers > 0 and args.jobs > 0, "expected positive worker and job counts")
        require(len(set(names)) == len(names), "duplicate phase")
        if args.workers > 1 and not args.phase:
            names.remove("abstraction")
            names.insert(0, "abstraction")
        args.cache = args.cache or root / "cache"
        suite = Suite(args, root)
        runner = runpy.run_path(str(ROOT / "hol/linux.py"))["tools"](root) if args.kernel else None

        def phase(name):
            work = root / name
            work.mkdir()
            local = Suite(args, work)
            then = time.monotonic()
            print(f"Testing {name}", flush=True)
            try:
                data = PHASES[name](local)
            except Exception as exc:
                print(f"Failed {name} after {time.monotonic() - then:.3f}s\n{str(exc)[:1200]}", file=sys.stderr, flush=True)
                raise
            elapsed = round(time.monotonic() - then, 3)
            local.finish_phase()
            data["elapsed_seconds"] = elapsed
            print(f"Passed {name} in {elapsed}s", flush=True)
            return name, data, local

        receiver_phases = []
        with ThreadPoolExecutor(max_workers=min(args.workers, len(names))) as pool:
            for name, data, local in pool.map(phase, names):
                report[name] = data
                suite.guests.extend(local.guests)
                suite.receivers.extend(local.receivers)
                receiver_phases.extend([name] * len(local.receivers))
                suite.services.extend(local.services)
                suite.regions.extend(local.regions)
                suite.atomics.extend(local.atomics)
                suite.builds.extend(local.builds)
                suite.commands.extend(dict(c, phase=name) for c in local.commands)
                require(suite.features.keys().isdisjoint(local.features), "duplicate feature measurements")
                suite.features.update(local.features)
        for feature in suite.features.values():
            feature["passed"] = True
        report["features"] = suite.features
        report["linux"] = suite.linux(runner)
        report["linux_builds"] = suite.produced
        report["linux_profiles"] = suite.profiles
        report["linux_atomics"] = [r for _, _, r, _ in suite.atomics]
        report["linux_regions"] = [REGIONS["reported_receipt"](r) for _, _, r, _ in suite.regions]
        report["linux_services"] = [r for _, _, _, r, _ in suite.services]
        report["linux_receivers"] = [dict(name=r["name"], phase=p, policy_sha256=r["policy_sha256"],
                                           exports=len(r["exports"]), linked=len(r["linked"]),
                                           images=[x["sha256"] for x in r["linked"]])
                                    for p, (_, _, r) in zip(receiver_phases, suite.receivers, strict=True)]
        if suite.guests and not suite.kernel:
            print("Linux binaries linked only. Supply PEL_LINUX_KERNEL to run them.")
        report["commands"] = suite.commands
        report["seconds"] = round(time.monotonic() - start, 3)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Systems checks passed in {report['seconds']}s")


if __name__ == "__main__":
    main()
