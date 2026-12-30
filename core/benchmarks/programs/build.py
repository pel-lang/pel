from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

from measure import invoke

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PEL = ROOT / "bin/pel"
BIN = ROOT / "target/release"
LINUX = sys.platform == "linux"
COMPILERS = ("clang", "gcc", "rust") if LINUX else ("clang", "rust")
METHODS = {"location": ("scalar", "batch", "directory"), "records": ("scalar", "neon"), "size_diff": ("",)}
FUNCTIONS = {"location": "after", "records": "delimiter", "size_diff": "difference"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def snapshot():
    files = [PEL, BIN / "pel-compiler", *HERE.glob("*.py"), *HERE.glob("*.rs"),
             *HERE.glob("*.c"), *HERE.glob("*.h"), *(ROOT / "core").glob("*.py"),
             *(ROOT / "lib").rglob("*.pel")]
    for program in METHODS:
        files.extend((ROOT / "examples" / program).glob("*.pel"))
    files.extend(path for path in BIN.glob("pel-*") if path.is_file())
    return {str(path.relative_to(ROOT)): digest(path) for path in files}


def tools():
    result = {}
    for name in [*COMPILERS, "size", "pel"]:
        path = PEL if name == "pel" else shutil.which("rustc" if name == "rust" else name)
        if not path or not Path(path).is_file():
            raise ValueError(f"{name} is missing, see the prerequisites in the benchmark README")
        path = Path(path).absolute()
        flag = "-vV" if name == "rust" else "--version"
        if name == "size" and not LINUX:
            result[name] = dict(path=str(path), sha256=digest(path))
            continue
        version = subprocess.run([path, flag], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if version.returncode:
            raise ValueError(f"could not identify {path}\n{version.stdout}")
        result[name] = dict(path=str(path), version=version.stdout.strip(), sha256=digest(path))
    return result


def text_bytes(binary):
    raw = subprocess.check_output(["size", "-A" if LINUX else "-m", binary], text=True)
    pattern = r"^\s*\.text\s+(\d+)" if LINUX else r"(?:Section __text|__text\)):\s*(\d+)"
    match = re.search(pattern, raw, re.MULTILINE)
    if not match:
        raise ValueError(f"cannot read text size of {binary}")
    return int(match[1])


def variants(program, index=False):
    yield "pel"
    for compiler in COMPILERS:
        for method in METHODS[program]:
            if not (index and method == "directory"):
                yield compiler + ("-" + method if method else "")


def call_flags(app, keep_calls):
    return ["--keep-call", FUNCTIONS[app]] if keep_calls else []


def expected_symbol(name, keep_calls):
    return "pel_body_after" if keep_calls and name == "after" else name


def signature(report, name, symbol):
    prefix = f"fn {symbol}"
    text = report.get("declaration")
    if not (report.get("function", symbol) == name and report.get("symbol") == symbol and
            isinstance(text, str) and text.startswith(prefix + "(")):
        raise ValueError(f"expected {name} to declare the symbol {symbol}")
    return text[len(prefix):]


def claim_command(action, app, keep_calls):
    flags = [] if app == "size_diff" else ["--exact-result"]
    return [PEL, action, ROOT / "examples" / app, FUNCTIONS[app], *flags,
            *call_flags(app, keep_calls), "--json"]


def command(app, variant, paths, folder, keep_calls=False):
    compiler, _, method = variant.partition("-")
    path = paths[compiler]["path"]
    if compiler == "pel":
        return [path, "build", ROOT / "examples" / app, *call_flags(app, keep_calls),
                "--objects", folder / "objects"]
    if compiler == "rust":
        flags = ["--cfg", method] if method else []
        return [path, "--edition=2021", "-Copt-level=3", "-Ctarget-cpu=native", "-Clto",
                "-Ccodegen-units=1", "-Cpanic=abort", f"--remap-path-prefix={HERE}=.",
                *flags, HERE / (app + ".rs")]
    return [path, "-std=c11", "-Wall", "-Wextra", "-O3", "-mcpu=native",
            f"-DSCALAR={int(method == 'scalar')}", f"-DDIRECTORY={int(method == 'directory')}",
            HERE / (app + ".c")]


def execute(cmd, folder, timed, stdin=os.devnull):
    stdout, stderr = folder / "stdout", folder / "stderr"
    row = invoke(cmd, stdout, stderr, os.environ, timed, stdin)
    if row["status"]:
        message = stderr.read_text(errors="replace") or stdout.read_text(errors="replace")
        raise ValueError(f"command exited with status {row['status']} in {folder}\n{message[-1000:]}")
    return dict(command=list(map(str, cmd)), **row)


def compile_all(out, paths, timed, keep_calls=False):
    builds = {}
    for app in METHODS:
        print(f"Building {app}", flush=True)
        builds[app] = {}
        for variant in variants(app):
            folder = out / "build" / app / variant
            folder.mkdir(parents=True)
            exe = folder / "run"
            cmd = [*command(app, variant, paths, folder, keep_calls), "-o", exe]
            row = execute(cmd, folder, timed)
            row.update(sha256=digest(exe), text_bytes=text_bytes(exe), file_bytes=exe.stat().st_size)
            if variant == "pel":
                row["object"] = digest(folder / "objects/pel.program.o")
            builds[app][variant] = row
    return builds


def program_objects(out, keep_calls=False):
    source = ROOT / "examples/size_diff"
    objects = []
    for name, flags in [("before", ["--without-search"]), ("after", [])]:
        folder = out / "objects" / name
        folder.mkdir(parents=True)
        if LINUX:
            if flags or keep_calls:
                cmd = [PEL, "build", source, *flags, "--objects", folder / "parts", "-o", folder / "run"]
                execute(cmd, folder, False)
                obj = folder / "parts/pel.program.o"
            else:
                obj = out / "build/size_diff/pel/objects/pel.program.o"
        else:
            cmd = [BIN / "pel-compiler", "project", "linux", source / "main.pel", ROOT / "lib", folder, *flags]
            execute(cmd, folder, False, source / "main.pel")
            obj = folder / "unit.o"
        objects.append(shutil.copyfile(obj, out / "data" / (name + "-program.o")))
    return tuple(objects)


def direct_branches(report, name):
    count = report.get("direct_branches")
    if type(count) is not int or count < 1 or "inlined" in report:
        raise ValueError(f"expected direct branches to {name} with no inlined copies")
    return count


def inspect_calls(out, builds):
    calls = {}
    for app, name in FUNCTIONS.items():
        folder = out / "build" / app / "pel"
        definitions = []
        symbol = expected_symbol(name, True)
        for mode, target in (("default", name), ("keep-calls", symbol)):
            dest = folder / mode
            dest.mkdir()
            execute(claim_command("define", app, mode == "keep-calls"), dest, False)
            report = json.loads((dest / "stdout").read_bytes())
            if not (report.get("status") == "proposed" and report.get("function") == name and
                    report.get("exact_result") is (app != "size_diff") and
                    report.get("object", {}).get("name") == target):
                raise ValueError(f"missing {mode} declaration for {name}")
            definitions.append(report)
        default, kept = definitions
        obj = kept["object"]
        if not (signature(kept, name, symbol) == signature(default, name, name) and
                kept["inputs"] == default["inputs"] and obj["sha256"] == builds[app]["pel"]["object"]):
            raise ValueError(f"changed declaration, sources or object for {name}")
        count = direct_branches(kept, symbol)
        calls[app] = dict(function=name, symbol=symbol, direct_branches=count,
                          object=obj, declaration=kept["declaration"])
        print(f"{app} direct branches to {symbol} in the program object = {count}", flush=True)
    return calls


def check_export(folder, report, pel, name, call=None):
    symbol = expected_symbol(name, call is not None)
    signature(report, name, symbol)
    part = report["component"]
    receipt = part["receipt"]
    if not (report["scope"] == "component" and report["program_status"] == "open" and
            (name == "difference" or report.get("exact_result") is True) and
            receipt["Symbol"] == symbol and part["accepted"] and receipt["OK"] and
            receipt["Platform"] == part["program"]["platform"] and
            receipt["Linked"] == pel["sha256"] and
            sha256(report["declaration"].encode()).hexdigest() == receipt["Interface"]):
        raise ValueError(f"unexpected proof for {name}")
    if call is not None and not (direct_branches(report, symbol) == direct_branches(call, symbol) and
                                 call.get("function") == name and call.get("symbol") == symbol and
                                 call["object"] == part["object"] and
                                 call["declaration"] == report["declaration"]):
        raise ValueError(f"proof differs from the inspected call to {name}")
    for key, path, expected in [("object", folder / "objects/pel.program.o", pel["object"]),
                                ("program", folder / "run", pel["sha256"])]:
        meta = part[key]
        start, size = meta["at"], meta["bytes"]
        data = path.read_bytes()
        if not (meta["name"] == symbol and meta["sha256"] == expected == sha256(data).hexdigest() and
                start >= 0 and size == receipt["Bytes"] > 0 and start + size <= len(data) and
                sha256(data[start:start + size]).hexdigest() == receipt["Image"]):
            raise ValueError(f"proof for {name} does not match the {key}")


def check_functions(out, builds, timed, calls=None):
    results = {}
    for app, name in FUNCTIONS.items():
        print(f"Checking the {app} symbol {expected_symbol(name, calls is not None)}", flush=True)
        folder = out / "proofs" / app
        folder.mkdir(parents=True)
        cmd = claim_command("check", app, calls is not None)
        row = execute(cmd, folder, timed)
        report = json.loads((folder / "stdout").read_bytes())
        check_export(out / "build" / app / "pel", report, builds[app]["pel"], name,
                     calls[app] if calls is not None else None)
        results[app] = dict(row, report=report)
    return results
