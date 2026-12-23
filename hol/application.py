import argparse
import copy
import fcntl
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import runpy
import shlex
import signal
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
L = runpy.run_path(str(HERE / "library.py"))
require = L["require"]
digest = L["digest"]
encode = L["json_bytes"]
parse = L["parse"]


def program_sources(root, spec):
    required = {"name", "entry", "dependencies", "target"}
    require(required <= set(spec) <= required | {"theories", "providers"}
            and spec["target"] in ("batch", "serve", "file", "command", "region", "region64", "scope", "scope64"),
            "expected a Pel application target of batch, serve, file, command, region, region64, scope or scope64")
    require(not any((root / name).exists() for name in ("pel.lib.json", "pel.pkg.json")),
            "ambiguous application manifests")
    theories = spec.get("theories", [])
    require(isinstance(theories, list) and all(isinstance(k, str) and k.endswith(".thy") and Path(k).name == k
                                               for k in theories) and len(theories) == len(set(theories)),
            "expected distinct local theory filenames")
    local = {}
    for path in sorted(root.iterdir()):
        if path.name == "pel.toml" or path.suffix in L["SOURCE"]:
            require(path.is_file() and not path.is_symlink(), f"expected local file {path}")
            local[path.name] = path.read_bytes()
    require("main.pel" in local, "missing main.pel")
    require(not theories or "main.law" in local, "shared theories require main.law")
    _, files, graph = L["collect"](root, (spec, local))
    require(spec["name"] not in graph, "application name conflicts with a dependency")
    for k in theories:
        require(k in files, f"missing theory {k}")
    require(set(theories) == {k for k in files if k.endswith(".thy")}, "unlisted application theory")
    require(all(k == "main.law" or not k.endswith(".law") for k in files), "unexpected application law")
    if theories:
        files["main.law"] = b"\n".join([files.pop(k) for k in theories] + [files["main.law"]])
    return files, graph


def read_app(root):
    path = root / "pel.app.json"
    require(path.is_file() and not path.is_symlink(), "expected a local pel.app.json")
    data = path.read_bytes()
    spec = parse(data)
    require(isinstance(spec, dict) and {"name", "entry", "dependencies"} <= set(spec)
            and L["identifier"](spec["name"]), "expected an application name, entry and dependencies")
    entry = spec["entry"]
    deps = spec["dependencies"]
    require(isinstance(deps, list) and len(deps) <= 32, "expected up to 32 dependencies")
    if entry == "main.pel":
        files, graph = program_sources(root, spec)
        return spec, files, digest(data), None, graph
    require(set(spec) == {"name", "entry", "dependencies"}, "unexpected C application setting")
    require(isinstance(entry, str) and Path(entry).name == entry and entry.endswith(".c"),
            "expected a C entry file in the project directory")
    host = root / entry
    require(host.is_file() and not host.is_symlink(), f"missing local C entry {entry}")
    require(deps, "expected one to 32 library dependencies")
    locations = {}
    packages = {}
    declared = {}
    for dep in deps:
        L["dependency"](dep, spec["name"])
        name = dep["name"]
        require(name not in locations, f"duplicate dependency {name}")
        folder = (root / dep["path"]).resolve(strict=True)
        require(folder not in locations.values(), f"duplicate library path for {name}")
        lib, sources, manifest = L["manifest"](folder, True)
        require((lib["name"], lib.get("version")) == (name, dep["version"]),
                f"package name or version mismatch for {name}")
        _, _, _, _, graph = L["inputs"](folder)
        contents = dict(manifest=manifest, files={k: digest(v) for k, v in sources.items()},
                        dependencies={k: graph[k]["sha256"] for k in sorted(graph)})
        packages[name] = dict(version=dep["version"], sha256=digest(encode(contents)), dependencies=graph)
        for k, ref in [*graph.items(), (name, packages[name])]:
            identity = (ref["version"], ref["sha256"])
            require(declared.setdefault(k, identity) == identity, f"conflicting dependency {k}")
        locations[name] = folder
    return spec, host.read_bytes(), digest(data), locations, packages


def run(command, cwd, timeout, env):
    child = subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        out, err = child.communicate(timeout=timeout)
    finally:
        if child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
    if child.returncode:
        try:
            detail = parse(out)["error"]
        except (ValueError, KeyError, TypeError):
            detail = (out + err).decode(errors="replace")[-5000:]
        raise ValueError(str(detail).strip())
    return out


def link(work, result, entry, name, libraries, timeout, env):
    paths = libraries.values()
    flags = ["-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "-I", HERE.parent / "lib"]
    for lib in paths:
        flags.extend(["-I", lib])
    binaries = {}
    native = sys.platform == "linux"
    if native:
        require(os.uname().machine in ("aarch64", "arm64"), "native Linux application builds require ARM64")
    for platform in (("linux-arm64",) if native else ("macos-arm64", "linux-arm64")):
        exe = result / platform / name
        exe.parent.mkdir()
        archives = [path / platform / f"lib{k}.a" for k, path in libraries.items()]
        if native:
            compiler = shlex.split(env.get("CC", "cc"))
            require(compiler, "empty CC")
            run([*compiler, *flags, "-DPEL_FREESTANDING", "-ffreestanding", "-fno-stack-protector",
                 "-nostdlib", "-static", entry, *archives, "-o", exe], work, timeout, env)
        elif platform == "macos-arm64":
            run(["cc", *flags, entry, *archives, "-o", exe], work, timeout, env)
        else:
            sysroot = Path(run(["rustc", "--print", "sysroot"], work, timeout, env).decode().strip())
            linker = sysroot / "lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
            obj = work / "host.o"
            run(["cc", "-target", "aarch64-linux-gnu", *flags, "-DPEL_FREESTANDING", "-ffreestanding",
                 "-fno-stack-protector", "-c", entry, "-o", obj], work, timeout, env)
            run([linker, "-flavor", "gnu", "-m", "aarch64elf", "-static", "-o", exe, obj, *archives],
                work, timeout, dict(env, DYLD_LIBRARY_PATH=str(sysroot / "lib")))
        binaries[platform] = exe
    return binaries


def program(args, root, expected, out, start):
    spec, files, manifest, _, graph = expected
    name = spec["name"]
    target = spec["target"]
    formats = {"batch": ["pel-linux-arm64-split-1"], "file": ["pel-linux-arm64-file-1"],
               "command": ["pel-linux-arm64-command-1"],
               "region": ["pel-linux-arm64-region-1"], "region64": ["pel-linux-arm64-region64-1"],
               "scope": ["pel-linux-arm64-scope-1"], "scope64": ["pel-linux-arm64-scope64-1"],
               "serve": ["pel-linux-arm64-serve-1", "pel-linux-arm64-serve-state-1"]}
    region = target in ("region", "region64", "scope", "scope64")
    serve = ["--serve"] if target == "serve" else []
    filename = name + ".json"
    drafting = args.action == "policy"
    if not drafting:
        source = args.policies / filename
        retained = source.read_bytes()
        policy = parse(retained)
        require(isinstance(policy, dict) and policy.get("format") in formats[target], "application target differs from policy")
    work = root / "build/program-1"
    require(not work.is_symlink() and not work.parent.is_symlink(), "use a local build directory")
    require(not out.resolve().is_relative_to(work), "output must be outside the program cache")
    work.mkdir(parents=True, exist_ok=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    source_env = os.environ if region else {k: v for k, v in os.environ.items()
                                            if not k.startswith("PEL_") or k in ("PEL_CACHE", "PEL_JOBS", "PEL_CLAUSE_SECS", "PEL_SEP_SECS")}
    env = L["build_environment"](source_env, args.fast)
    env["PEL_JOBS"] = str(args.jobs)
    require(not (work / ".lock").is_symlink(), "use a local program lock")
    with (work / ".lock").open("a") as lock, tempfile.TemporaryDirectory(prefix=".pel-program-", dir=out.parent) as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        result = Path(tmp) / "result"
        result.mkdir()
        file = (result if drafting else Path(tmp)) / filename
        staged = L["stage"](work, name, files)
        before = L["proof_files"](staged)

        def call(command, *options):
            return run([args.pel, command, staged, *options], work, args.timeout, env)

        call("build")
        scope = ["--all"] if target == "command" else []
        proposal = parse(call("review", *scope, "--json"))
        call("approve", *scope, "--expect", proposal["proposed_lock_sha256"])
        env["PEL_APPROVED"] = "1"
        call("build")
        receipt = parse(call("report", "--json"))
        require(receipt["exact"] and not receipt["assumptions"] and not receipt["open"], "expected an exact Pel application")
        if target == "command":
            require(receipt["shape"] == "command" and receipt["approval"] == "all"
                    and receipt["lock_sha256"] == proposal["proposed_lock_sha256"]
                    and receipt["contract_theorem"] == "program_contract",
                    "expected a command with full contract review")
        else:
            require(receipt["main_fixed"] and not receipt["free"], "expected an exact Pel application")
        report = dict(name=name, target=target, entry=spec["entry"], manifest_sha256=manifest,
                      sources={k: digest(v) for k, v in sorted(files.items())}, packages=graph,
                      proof_work=L["proof_work"](before, staged))
        if target == "command":
            report.update(free=receipt["free"], result_fixed=receipt["result_fixed"], bytes_fixed=receipt["bytes_fixed"],
                          lock_sha256=receipt["lock_sha256"])
        if drafting:
            call("policy", "-o", file, *serve)
            require(parse(file.read_bytes())["format"] in formats[target], "unexpected Pel application policy")
        else:
            file.write_bytes(retained)
            bundle = result / (name + ".pack")
            output = result / "linux-arm64" / (name + ".o" if region else name)
            output.parent.mkdir()
            suffix = "" if region else ".serve" if serve else ".linux"
            image = staged / "build" / (name + suffix)
            call("pack", "-o", bundle, *serve)
            command = [args.pel.with_name("pel-verify"), bundle, "--policy", file, "--json"]
            if region:
                command.extend(["--symbol", "pel_" + name, "--object", output])
            else:
                command.extend(["--elf", image, "--extract", output])
            checked = parse(run(command, work, args.timeout, dict(env, PATH="/no-tools")))
            require(checked["verified"] and checked["target"] in formats[target]
                    and checked["policy_sha256"] == digest(retained)
                    and ("pel_public_law" in checked["checked_theorems"]) == ("main.law" in files),
                    "program replay differs from build")
            actual = digest(output.read_bytes())
            if region:
                require(checked["symbol"] == "pel_" + name and checked["function_sha256"] == digest(image.read_bytes())
                        and checked["object_sha256"] == actual, "region object differs from build")
                report["objects"] = {"linux-arm64": actual}
            else:
                require(checked["elf_sha256"] == actual == digest(image.read_bytes()), "ELF differs from build")
                report["executables"] = {"linux-arm64": actual}
            require(source.read_bytes() == retained, "application policy changed during build")
            report.update(verified=True, verification=checked, proof_bundle_bytes=bundle.stat().st_size)
        report.update(policy_sha256=digest(file.read_bytes()), elapsed_seconds=round(time.monotonic() - start, 3))
        require(read_app(root) == expected, "application inputs changed during build")
        require(not os.path.lexists(out), "output path already exists")
        result.rename(out)
        return report


def build(args):
    start = time.monotonic()
    root = args.project.resolve(strict=True)
    out = args.output.absolute()
    require(not os.path.lexists(out), "output path already exists")
    require(args.timeout > 0 and args.jobs > 0, "jobs and timeout must be positive")
    expected = read_app(root)
    spec, host, _, locations, dependencies = expected
    if locations is None:
        return program(args, root, expected, out, start)
    packages = copy.deepcopy(dependencies)
    name = spec["name"]
    drafting = args.action == "policy"
    retained = {}
    if not drafting:
        for k in locations:
            retained[k] = (args.policies / (k + ".json")).read_bytes()
    for k, folder in locations.items():
        require(not out.resolve().is_relative_to(folder / "build"), f"output path inside {k} build cache")
    workers = min(4, args.jobs, len(locations))
    jobs = max(1, args.jobs // workers)
    env = os.environ.copy()
    out.parent.mkdir(parents=True, exist_ok=True)
    report = dict(name=name, entry=spec["entry"], entry_sha256=digest(host), packages=packages)
    with tempfile.TemporaryDirectory(prefix=".pel-application-", dir=out.parent) as tmp:
        work = Path(tmp)
        result = work / "result"
        result.mkdir()
        policies = result if drafting else work / "policies"
        if not drafting:
            policies.mkdir()
            for k, data in retained.items():
                (policies / (k + ".json")).write_bytes(data)
        libraries = {k: result / "libraries" / k for k in locations}

        def component(k):
            file = policies / (k + ".json")
            flags = ["--json", "--jobs", str(jobs), "--timeout", str(args.timeout)]
            if args.fast:
                flags.append("--fast")
            flags.extend(["-o", file] if drafting else ["--policy", file, "-o", libraries[k]])
            cmd = [args.pel, args.action, "--lib", locations[k], *flags]
            try:
                info = parse(run(cmd, work, args.timeout, env))
            except ValueError as error:
                raise ValueError(f"{k} at {locations[k]}\n{error}") from error
            require(info["name"] == k and info["policy_sha256"] == digest(file.read_bytes())
                    and info["dependencies"] == packages[k]["dependencies"], f"unexpected build of {k}")
            if not drafting:
                require(info["verified"], f"{k} was not verified")
                packages[k]["code"] = info["body_sha256"]
                packages[k]["artifacts"] = info["files_sha256"]
                packages[k]["proof_bundle_bytes"] = sum(p.stat().st_size for p in (libraries[k] / "proofs").iterdir())
            for field in ("proof_work", "elapsed_seconds", "policy_sha256"):
                packages[k][field] = info[field]

        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(component, locations))
            if not drafting:
                entry = work / "entry.c"
                entry.write_bytes(host)
                binaries = link(work, result, entry, name, libraries, args.timeout, env)
                report["executables"] = {platform: digest(path.read_bytes()) for platform, path in binaries.items()}

                def check(k):
                    then = time.monotonic()
                    cmd = [args.pel.with_name("pel-verify"), "--inspect-links", libraries[k], "--policy",
                           policies / (k + ".json"), "--json"]
                    for path in binaries.values():
                        cmd.extend(["--linked", path])
                    links = parse(run(cmd, work, args.timeout, dict(env, PATH="/no-tools")))
                    require(not links["verified"] and links["body_sha256"] == packages[k]["code"]
                            and links["files_sha256"] == packages[k]["artifacts"]
                            and links["policy_sha256"] == digest(retained[k])
                            and {p["platform"]: p["sha256"] for p in links["linked"]} == report["executables"],
                            f"unexpected linked library {k}")
                    packages[k]["linked_check_seconds"] = round(time.monotonic() - then, 3)

                list(pool.map(check, locations))
                report["verified_libraries"] = sorted(locations)
                report["verified_host"] = False
                for k, data in retained.items():
                    require((args.policies / (k + ".json")).read_bytes() == data, f"policy changed for {k}")
        require(read_app(root) == expected, "application inputs changed during build")
        report["elapsed_seconds"] = round(time.monotonic() - start, 3)
        require(not os.path.lexists(out), "output path already exists")
        result.rename(out)
    return report


def main():
    action = sys.argv[2]
    cli = argparse.ArgumentParser(prog="pel " + action + " --app")
    cli.add_argument("project", type=Path)
    cli.add_argument("-o", "--output", type=Path, required=True)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--timeout", type=int, default=900)
    cli.add_argument("--json", action="store_true")
    cli.add_argument("--fast", action="store_true")
    if action == "build":
        cli.add_argument("--policies", type=Path, required=True)
    args = cli.parse_args(sys.argv[3:])
    args.pel, args.action = Path(sys.argv[1]).resolve(strict=True), action
    try:
        report = build(args)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        if args.json:
            sys.stdout.buffer.write(encode(dict(verified=False, error=str(error))))
        else:
            print(f"application: {error}", file=sys.stderr)
        sys.exit(1)
    if args.json:
        sys.stdout.buffer.write(encode(report))
    elif action == "policy":
        print(f"Review and retain the policies in {args.output}")
    elif report.get("verified"):
        print(f"Verified the Linux ARM64 {report['target']} program {report['name']} in {args.output}")
    else:
        platforms = " and ".join(report["executables"])
        print(f"Linked {report['name']} for {platforms} in {args.output}")
        print("Verified the linked Pel libraries. The host is outside their proofs.")


if __name__ == "__main__":
    main()
