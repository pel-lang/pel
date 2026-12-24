import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import time

FORMAT = "pel-library-1"
STAGED_APPROVALS = True
ABIS = ("arm64-results-1", "arm64-stack-1", "arm64-split-u8-1", "arm64-registers-1", "arm64-x86_64-registers-1", "arm64-records-1", "arm64-values-1", "arm64-x86_64-values-1")
SOURCE = {".pel", ".peli", ".steps", ".labels", ".hints", ".proof", ".code", ".lemmas", ".thy", ".tests", ".law"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique(items):
    result = {}
    for k, v in items:
        require(k not in result, f"duplicate key {k}")
        result[k] = v
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique)


def json_bytes(record):
    return (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode()


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def identifier(s):
    return isinstance(s, str) and re.fullmatch("[a-z][a-z0-9_]{0,46}", s) and not s.endswith("_") and "__" not in s


def version(s):
    return isinstance(s, str) and re.fullmatch(r"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)", s)


def dependency(dep, owner):
    require(isinstance(dep, dict) and set(dep) == {"name", "version", "path"} and identifier(dep["name"])
            and version(dep["version"]) and isinstance(dep["path"], str) and dep["path"]
            and not Path(dep["path"]).is_absolute(), f"expected a local name, version and relative path in {owner}")


def source_files(root, selected):
    files = {}
    for name in sorted(selected):
        p = root / name
        require(p.is_file() and not p.is_symlink(), f"expected a local source file at {p}")
        require(p.stem != "main", "use named exports instead of main in a library")
        files[name] = p.read_bytes()
    return files


def manifest(root, library):
    path = root / ("pel.lib.json" if library else "pel.pkg.json")
    require(path.is_file() and not path.is_symlink(), f"expected a local {path.name} at {root}")
    data = path.read_bytes()
    spec = parse(data)
    required = {"name", "exports"} if library else {"name", "files", "version"}
    allowed = required | {"dependencies"}
    if library:
        allowed.update(["version", "abstract", "read_windows", "values", "providers"])
    require(isinstance(spec, dict) and required <= set(spec) <= allowed, f"invalid {path.name} at {root}")
    require(identifier(spec["name"]), "expected a lowercase package or library name")
    if "version" in spec:
        require(version(spec["version"]), f"expected a numeric major.minor.patch version in {path}")
    if library:
        require(isinstance(spec.get("abstract", False), bool), "abstract must be a boolean")
        exports = spec["exports"]
        require(isinstance(exports, list) and 1 <= len(exports) <= 64 and all(identifier(x) for x in exports),
                "expected one to 64 lowercase export names")
        require("main" not in exports and len(set(exports)) == len(exports), "duplicate or reserved export")
        if "values" in spec:
            interface = spec["values"]
            require(not spec.get("abstract") and isinstance(interface, dict) and set(interface) <= {"callbacks"},
                    "values needs a concrete library and optional callbacks")
            if "callbacks" in interface:
                tables = interface["callbacks"]
                require(isinstance(tables, dict) and tables and all(
                    isinstance(ids, list) and ids and all(isinstance(k, str) and k in exports for k in ids)
                    and len(set(ids)) == len(ids) for ids in tables.values()), "invalid callback target list")
        if "read_windows" in spec:
            windows = spec["read_windows"]
            require(not spec.get("abstract") and isinstance(windows, dict) and set(windows) == set(exports),
                    "read_windows requires an entry for each concrete export")
            for export, rules in windows.items():
                require(isinstance(rules, list) and all(isinstance(r, str) and "." in r and not r.startswith("main.")
                        and re.fullmatch(r"[a-zA-Z0-9_+.():, \[\]]+", r) for r in rules),
                        f"invalid read window rules for {export}")
        selected = [p.name for p in root.iterdir() if p.name == "pel.toml" or p.suffix in SOURCE]
    else:
        selected = spec["files"]
        require(isinstance(selected, list) and selected and
                all(isinstance(x, str) and Path(x).name == x and Path(x).suffix in SOURCE for x in selected) and
                len(selected) == len(set(selected)), f"expected local sources in {path}")
    require(isinstance(spec.get("dependencies", []), list), f"expected a dependency list in {path}")
    return spec, source_files(root, selected), digest(data)


def collect(root, program=None):
    files = {}
    graph = {}
    locations = {}
    visiting = set()
    providers = {}

    def visit(folder, ref=None):
        require(folder not in visiting, f"dependency cycle at {folder}")
        if ref and ref["name"] in graph:
            name = ref["name"]
            require(locations[name] == folder and graph[name]["version"] == ref["version"],
                    f"conflicting dependency {name}")
            return
        if program and ref is None:
            spec, own = program
        else:
            library = ref is None or (folder / "pel.lib.json").exists()
            require(not (library and (folder / "pel.pkg.json").exists()), f"ambiguous manifests at {folder}")
            spec, own, manifest_sha = manifest(folder, library)
        name = spec["name"]
        if "providers" in spec:
            selected = spec["providers"]
            require(ref is None and isinstance(selected, list) and 1 <= len(selected) <= 64,
                    "providers must be a nonempty list at the project root")
            for provider in selected:
                dependency(provider, name)
                key = provider["name"]
                require(key != name and key not in providers, f"invalid or duplicate provider {key}")
                providers[key] = provider
        if ref:
            require((name, spec.get("version")) == (ref["name"], ref["version"]),
                    f"package name or version mismatch for {ref['name']}")
            require(name not in locations, f"conflicting dependency {name}")
            locations[name] = folder
            require(len(locations) <= 64, "too many local dependencies")
            own.pop("pel.toml", None)
        visiting.add(folder)
        edges = []
        for dep in spec.get("dependencies", []):
            dependency(dep, name)
            require(dep["name"] not in edges, f"duplicate dependency {dep['name']}")
            edges.append(dep["name"])
            choice = providers.get(dep["name"])
            if choice:
                require(choice["version"] == dep["version"], f"provider version mismatch for {dep['name']}")
                target = (root / choice["path"]).resolve(strict=True)
                require((target / "pel.pkg.json").is_file(), f"expected a package provider for {dep['name']}")
            else:
                target = (folder / dep["path"]).resolve(strict=True)
            visit(target, dep)
        visiting.remove(folder)
        for filename, blob in own.items():
            require(filename not in files, f"duplicate package source {filename}")
            files[filename] = blob
        if ref:
            contents = dict(manifest=manifest_sha, files={k: digest(v) for k, v in own.items()},
                            dependencies={k: graph[k]["sha256"] for k in sorted(edges)})
            graph[name] = dict(version=spec["version"], sha256=digest(json_bytes(contents)),
                               dependencies=sorted(edges), files=contents["files"])
        return spec

    spec = visit(root)
    require(providers.keys() <= graph.keys(), "unused package provider")
    return spec, files, graph


def inputs(root):
    return library_inputs(root)[:5]


def value_interface(files, exports, options):
    if options is None:
        return None
    reader = runpy.run_path(str(Path(__file__).with_name("roundtrip.py")))
    try:
        fns, structs, _ = reader["read_source"]([blob.decode() for k, blob in files.items() if k.endswith((".pel", ".peli"))])
    except reader["No"] as exc:
        raise ValueError(f"cannot read value interface: {exc}") from exc
    types, functions = {}, {}

    def entry(ty, result):
        if ty in structs:
            fields = structs[ty]
            require(fields and all(t in (("u8", "u16", "u32", "u64", "usize") if result else ("usize",))
                                   for _, t in fields), "value inputs use word fields and results use unsigned fields")
            types[ty] = [dict(name=k, type=t) for k, t in fields]
            return ty
        if result and ty == "u64":
            return "usize"
        if ty in ("usize", "i32"):
            return ty
        form = ty.replace(" ", "").replace("&mut[", "&mut [")
        require(not result and form in ("&[u8]", "&mut [u8]", "&[u64]", "&mut [u64]"),
                "unsupported value interface type " + ty)
        return form

    for export in exports:
        f = fns.get(export)
        require(f and not f.get("error") and f.get("result") and "pub" in f.get("kinds", []),
                "missing public signature of " + export)
        functions[export] = dict(parameters=[entry(t, False) for _, t in f["params"]],
                                 result=entry(f["result"][1], True))
    require(types, "expected a structure in the value interface")
    for entries in options.get("callbacks", {}).values():
        require(all(functions[k] == functions[entries[0]] for k in entries), "incompatible callback signatures")
    return dict(types=types, functions=functions, **options)


def library_inputs(root):
    spec, files, graph = collect(root)
    exports = sorted(spec["exports"])
    abstract = spec.get("abstract", False)
    for export in exports:
        require(f"{export}.pel" in files, f"missing {export}.pel")
    for filename in files:
        if filename.endswith(".law"):
            require(Path(filename).stem in exports, f"no export for {filename}")
        if filename.endswith(".public.thy"):
            export = filename.removesuffix(".public.thy")
            require(export in exports and export + ".law" in files, f"no checked export for {filename}")
    if "laws.thy" in files or "public.thy" in files or abstract:
        require(all(x + ".law" in files for x in exports), "shared or abstract laws require a .law per export")
    return spec["name"], exports, files, abstract, graph, spec.get("read_windows"), value_interface(files, exports, spec.get("values"))


def proof_files(app):
    snapshot = {}
    for p in (app / "build").glob("*.holproof"):
        stat = p.stat()
        snapshot[p.stem] = (stat.st_ino, stat.st_mtime_ns, stat.st_size)
    return snapshot


def proof_work(before, app):
    after = proof_files(app)
    return dict(regenerated=sorted(k for k in after if before.get(k) != after[k]),
                reused=sorted(k for k in after if before.get(k) == after[k]),
                bytes=sum(x[2] for x in after.values()))


def project_files(files, export, windows=None):
    result = {}
    for filename, blob in files.items():
        path = Path(filename)
        if filename.endswith(".protocol.thy"):
            continue
        if path.suffix == ".law" or filename in {"laws.thy", "public.thy"} or filename.endswith(".public.thy"):
            if filename == export + ".law":
                sources = ["public.thy", export + ".public.thy", "laws.thy", filename]
                result["main.law"] = b"\n".join(files[k] for k in sources if k in files)
            continue
        if path.stem == export and path.suffix in {".pel", ".peli", ".hints", ".steps", ".labels", ".tests"}:
            if path.suffix in {".pel", ".peli"}:
                pattern = rf"^([ \t]*pub\s+(?:trust\s+)?fn\s+){export}(\s*\()"
                source, count = re.subn(pattern, r"\g<1>main\2", blob.decode(), flags=re.M)
                require(count == 1, f"{filename} must define pub fn {export} on its own line")
                blob = source.encode()
            filename = "main" + path.suffix
        result[filename] = blob
    result["pel.toml"] = result.get("pel.toml", b"") + b'\ntarget = "function"\n'
    if windows is not None:
        rules = ["main." + r[len(export) + 1:] if r.startswith(export + ".") else r for r in windows[export]]
        result["pel.toml"] += ("read_windows = " + json.dumps(rules) + "\n").encode()
    return result


def protocol_source(files, export, projects):
    parts = []
    for filename in ("public.thy", "laws.thy"):
        if filename in files:
            parts.append(files[filename])
    for name, (project, _) in sorted(projects.items()):
        face = (project / "build/main_face.thy").read_bytes()
        for what in ("requires", "ensures"):
            head = f"define pel_main_{what} ".encode()
            found = re.search(rb"^" + head + rb"[^;]+;", face, re.M)
            require(found, f"missing {name} {what}")
            parts.append(found[0].replace(head, f"define port_{name}_{what} ".encode(), 1))
        law = files[name + ".law"].decode()
        law = re.sub(r"\bpel_main_(requires|ensures)(_def)?\b", rf"port_{name}_\1\2", law)
        law = re.sub(r"\bpel_public_law\b", f"port_{name}_law", law)
        parts.append(law.encode())
    parts.extend([files[export + ".law"], files[export + ".protocol.thy"]])
    return b"\n".join(parts)


def stage(work, export, files, *, retain=False):
    key = digest(json_bytes(sorted(files)))
    folder = work / key
    require(not folder.is_symlink(), "unexpected library cache directory")
    folder.mkdir(exist_ok=True)
    target = folder / export
    marker = target / ".pel-stage"
    if not target.exists():
        target.mkdir()
        marker.write_text(key)
    require(target.is_dir() and not target.is_symlink(), "unexpected library cache entry")
    require(marker.is_file() and not marker.is_symlink() and marker.read_text() == key, "unrecognized staging directory")
    for path in list(target.iterdir()):
        if path.name == "build" and path.is_dir() and not path.is_symlink():
            continue
        require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                f"unexpected file in library cache {path}")
        if path.name in {"approved.lock", "approved.text"}:
            if not retain:
                path.unlink()
        else:
            require(path == marker or path.name in files, f"unexpected file in library cache {path}")
    entry_changed = False
    for filename, blob in files.items():
        path = target / filename
        if not path.is_file() or path.read_bytes() != blob:
            if filename == "pel.toml" or path.stem == "main":
                entry_changed = True
            path.write_bytes(blob)
    if retain and entry_changed:
        discard_approval(target)
    return target


def discard_approval(app):
    for name in ("approved.lock", "approved.text"):
        (app / name).unlink(missing_ok=True)


def same_review(app, proposal):
    return (proposal["schema"] == "pel-review-1"
            and proposal["mode"] == proposal["previous_mode"] == "main-and-trusted"
            and bool(proposal["items"]) and proposal["changes"] == 0 and not proposal["missing_facts"]
            and not proposal["assumptions"] and all(item["change"] == "same" for item in proposal["items"])
            and proposal["previous_lock_sha256"] == proposal["proposed_lock_sha256"]
            == digest((app / "approved.lock").read_bytes()))


def retained_build(app, pel, call):
    if not (app / "approved.lock").is_file() or not (app / "approved.text").is_file():
        return None
    try:
        proposal = parse(call(pel, "review", app, "--main", "--json"))
        if not same_review(app, proposal):
            return None
        call(pel, "build", app, approved=True)
        report = parse(call(pel, "report", app, "--json", approved=True))
    except ValueError:
        return None
    if (report["approval"] == proposal["mode"] and not report["updated_facts"]
            and report["lock_sha256"] == proposal["proposed_lock_sha256"]):
        return report
    return None


def build_environment(source, fast):
    kept = ("PEL_CACHE", "PEL_JOBS", "PEL_REG_CACHE", "PEL_TRY_ORDER", "PEL_CLAUSE_SECS", "PEL_SEP_SECS")
    env = {k: v for k, v in source.items() if not k.startswith("PEL_") or k in kept}
    if "PEL_CACHE" in env:
        env["PEL_CACHE"] = str(Path(env["PEL_CACHE"]).resolve())
    env.setdefault("PEL_JOBS", "2")
    if "PEL_OPT" in source:
        mode = source["PEL_OPT"]
        require(mode in ("basic", "flow", "integer", "loop", "inline", "packed", "stores", "ranges", "bulk", "copies", "registers", "values", "lean", "guided", "0"), f"unknown library optimization mode {mode!r}")
        env["PEL_OPT"] = mode
        if mode == "guided" and "PEL_FACTS" in source:
            require(source["PEL_FACTS"] in ("0", "1", "memory", "scalar", "lanes", "select", "exports", "forward", "transfer", "auto", "equation"), "unknown PEL_FACTS")
            env["PEL_FACTS"] = source["PEL_FACTS"]
    if fast:
        env["PEL_FAST"] = "1"
    return env


def source_location(source, detail):
    location = re.search(r"^[ \t]*(?:error: )?(?:([^:\n]+): )?line ([1-9][0-9]{0,8}):", detail, re.M)
    if not location or location[1] and Path(location[1]).name != "main.pel":
        return ""
    number = int(location[2])
    start = 0
    for _ in range(number - 1):
        start = source.find(b"\n", start) + 1
        if not start:
            return ""
    if start >= len(source):
        return ""
    line = source[start:start + 321].split(b"\n", 1)[0]
    text = line[:320].decode(errors="ignore").strip()
    return f":{number}\n    {text}" + (" ..." if len(line) > 320 else "")


def execute(args, root, out, work):
    start = time.monotonic()
    name, exports, files, abstract, graph, windows, values = library_inputs(root)
    symbols = [name + "_" + x for x in exports]
    protocols = [k.removesuffix(".protocol.thy") for k in files if k.endswith(".protocol.thy")]
    require(len(protocols) <= 1, "expected at most one library protocol")
    protocol = protocols[0] if protocols else None
    if protocol is not None:
        require(protocol in exports and not abstract and all(x + ".law" in files for x in exports)
                and not any(k.endswith(".public.thy") for k in files), "expected a concrete protocol and a law for each export")
        require(re.search(rb"^theorem pel_protocol:", files[protocol + ".protocol.thy"], re.M),
                "the protocol needs a pel_protocol theorem")
    if args.policy:
        retained = args.policy.read_bytes()
        p = parse(retained)
        require(isinstance(p, dict) and p.get("format") == FORMAT and p.get("abi") in ABIS and p.get("name") == name
                and p.get("values") == values and isinstance(p.get("exports"), dict) and list(p["exports"]) == symbols
                and all(isinstance(e, dict) and (e.get("format") == "pel-arm64-abstract-1") == abstract
                        for e in p["exports"].values()),
                "library name, ABI or export set differs from policy")

    pel = args.pel.resolve(strict=True)
    verifier = pel.with_name("pel-verify")
    env = build_environment(os.environ, args.fast)
    diagnostics = runpy.run_path(str(Path(__file__).with_name("diagnostics.py")))

    def call(*cmd, approved=False):
        cfg = dict(env, PEL_APPROVED="1") if approved else env
        result, error = diagnostics["capture"](cmd, cwd=work, env=cfg, timeout=args.timeout, limit=3500,
                                               output=cmd[:2] != (pel, "build"))
        if error:
            raise ValueError(error)
        return result

    work_by_export = {}
    approvals = {}

    def build(export, dependencies=None):
        then = time.monotonic()
        sources = project_files(files, export, windows)
        if dependencies is not None:
            sources["main.law"] = protocol_source(files, export, dependencies)
        retain = args.action == "build"
        app = stage(work, export, sources, retain=retain)
        before = proof_files(app)
        report = retained_build(app, pel, call) if retain else None
        approvals[name + "_" + export] = "retained" if report is not None else "new"
        if report is None:
            discard_approval(app)
            try:
                call(pel, "build", app)
            except ValueError as error:
                detail = "\n".join(x for x in str(error).splitlines() if not x.startswith("contracts: not under approval"))
                head = detail.partition(diagnostics["OMITTED"].decode())[0]
                source = source_location(files[export + ".pel"], head)
                raise ValueError(f"export {name}_{export} from {export}.pel{source}\n{detail}") from error
            proposal = parse(call(pel, "review", app, "--json"))
            call(pel, "approve", app, "--expect", proposal["proposed_lock_sha256"])
            call(pel, "build", app, approved=True)
            report = parse(call(pel, "report", app, "--json", approved=True))
        require(report["shape"] == "function" and report["exact"] and (report["main_fixed"] or any(x.startswith("main: free ") for x in report.get("owner_spare", []))) and not report["free"]
                and not report["open"] and not report["assumptions"], f"{export} needs an exact function contract")
        work_by_export[name + "_" + export] = proof_work(before, app)
        return app, round(time.monotonic() - then, 3)

    with ThreadPoolExecutor(max_workers=min(len(exports), args.jobs)) as pool:
        independent = [x for x in exports if x != protocol]
        built = dict(zip(independent, pool.map(build, independent)))
        if protocol is not None:
            built[protocol] = build(protocol, built)
        projects = [built[x] for x in exports]
        with tempfile.TemporaryDirectory(prefix=".pel-library-", dir=out.parent) as tmp:
            folder = Path(tmp)

            def stable():
                require(library_inputs(root) == (name, exports, files, abstract, graph, windows, values), "library inputs changed during build")
                require(not os.path.lexists(out), "output path already exists")

            if args.action == "policy":
                def compare(app):
                    call(sys.executable, "-I", "-B", Path(__file__).with_name("roundtrip.py"), app, app / "build")
                    call(pel, "report", app, "--json", approved=True)

                apps = [app for app, _ in projects]
                list(pool.map(compare, apps))
                extra = []
                if values is not None:
                    request = folder / "values.json"
                    request.write_text(json.dumps(values, sort_keys=True))
                    extra = ["--values", request]
                payload = call(verifier, "--draft-abstract" if abstract else "--draft-library", name, *extra, *apps)
                draft = parse(payload)
                require(draft.get("values") == values, "value interface differs from requested declarations")
                entries = draft["exports"]
                require(list(entries) == symbols, "unexpected policy exports")
                require([k for k, entry in entries.items() if entry.get("protocol")] ==
                        ([name + "_" + protocol] if protocol else []), "protocol differs from project")
                file = folder / "reviewed.json"
                file.write_bytes(payload)
                stable()
                os.link(file, out)
                result = dict(name=name, exports=symbols, policy_sha256=digest(payload))
            else:
                delivery = folder / "library"
                proofs = delivery / "proofs"
                delivery.mkdir()
                call(verifier, "--library-proofs", proofs, name, *(app for app, _ in projects))
                policy_path = folder / "policy.json"
                policy_path.write_bytes(retained)
                result = parse(call(verifier, "--assemble-library", delivery, "--policy", policy_path, "--json"))
                require(result["verified"] and result["policy_sha256"] == digest(retained),
                        "verification did not match the retained policy")
                require(result.get("protocol_export") == (name + "_" + protocol if protocol else None),
                        "verified protocol differs from project")
                require(args.policy.read_bytes() == retained, "policy changed during build")
                stable()
                delivery.rename(out)
    result["dependencies"] = graph
    result["staged_approvals"] = dict(sorted(approvals.items()))
    result["proof_work"] = dict(sorted(work_by_export.items()))
    result["build_seconds"] = dict(zip(symbols, [p[1] for p in projects]))
    result["elapsed_seconds"] = round(time.monotonic() - start, 3)
    if args.json:
        sys.stdout.buffer.write(json_bytes(result))
    elif args.action == "policy":
        print(f"Review {out} and retain it separately. SHA256 {result['policy_sha256']}")
    else:
        targets = "ARM64 and x86-64" if result["abi"] in ("arm64-x86_64-registers-1", "arm64-x86_64-values-1") else "ARM64"
        print(f"Verified {len(symbols)} exports for macOS and Linux {targets} in {out}")


def main():
    cli = argparse.ArgumentParser(prog="pel " + sys.argv[2] + " --lib")
    cli.add_argument("project", type=Path)
    cli.add_argument("-o", "--output", type=Path, required=True)
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--timeout", type=int, default=600)
    cli.add_argument("--fast", action="store_true")
    cli.add_argument("--json", action="store_true")
    cli.set_defaults(action=sys.argv[2], pel=Path(sys.argv[1]), policy=None)
    if sys.argv[2] == "build":
        cli.add_argument("--policy", type=Path, required=True)
    args = cli.parse_args(sys.argv[3:])
    try:
        root, out = args.project.resolve(strict=True), args.output.absolute()
        require(args.jobs > 0 and args.timeout > 0, "jobs and timeout must be positive")
        require(not os.path.lexists(out), "output path already exists")
        work = root / "build/library-1"
        require(not work.is_symlink() and not (root / "build").is_symlink(), "use a local build directory")
        work.mkdir(parents=True, exist_ok=True)
        require(not out.resolve().is_relative_to(work), "output must be outside the library cache")
        out.parent.mkdir(parents=True, exist_ok=True)
        require(not (work / ".lock").is_symlink(), "use a local library lock")
        with (work / ".lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            execute(args, root, out, work)
    except (ValueError, OSError, subprocess.TimeoutExpired) as e:
        if args.json:
            sys.stdout.buffer.write(json_bytes(dict(verified=False, error=str(e))))
        else:
            print(f"library: {e}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
