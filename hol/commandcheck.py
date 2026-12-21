import hashlib
import json
from pathlib import Path
import re
import runpy
import sys


TARGET = "pel-linux-arm64-command-1"
CLAIMS = {"argv_installed", "argv_sized", "head_made", "head_sized", "linux_made", "linux_sized",
          "program_contract", "program_sized", "program_status", "program_traces", "start_installed", "start_sized"}
SAMPLES = {"filecmp": "filecmp-equal", "filecopy": "filecopy-small", "bytecount": "bytecount-sum", "echoarg": "echoarg-first"}
ENDPOINTS = {"writecursor": "cursor-complete", "recordpair": "records-both", "recordfile": "recordfile-complete",
             "writepair": "pair-short-resume"}
RESOURCES = {"delayed", "observed", "reused", "aliased", "unchecked", "reversed", "unbounded"}


def utility_cases(compare, copy, count, echo):
    def row(label, image, args, before, status=0, *, after=None, out=b"", err=b"",
            mode=False, stdin=b"", dirs=(), links=None, extra=None):
        setup = ("named", mode, before)
        if dirs:
            setup = ("dirs", setup, dirs)
        if links:
            setup = ("links", setup, links)
        if extra is not None:
            setup = ("files", setup, [(extra, extra)])
        if after is not None:
            setup = ("made", setup, after)
        setup = ("args", setup, args)
        setup = ("stderr", setup, err)
        if status:
            setup = ("status", setup, status)
            out = ("fails", out)
        return label, image, stdin, out, setup

    page = bytes(range(256)) * 16
    large = page * 257 + b"!"
    text = b"one\ntwo\nthree\n"
    usage = b"usage: cmp FILE1 FILE2\n"
    pair = ["a", "b"]
    source = {"a": text}
    old = {"a": text, "b": b"old"}
    both = {"a": text, "b": text}
    external = ["/proc/self/fd/3", "b"]
    chunk = page * 16 + b"!"
    return [
        row("filecmp-equal", compare, pair, both, after=both),
        row("filecmp-empty", compare, pair, {"a": b"", "b": b""}),
        row("filecmp-next-block", compare, pair, {"a": page + b"a", "b": page + b"b"}, 1),
        row("filecmp-short-left", compare, pair, {"a": page, "b": page + b"!"}, 1),
        row("filecmp-short-right", compare, pair, {"a": text, "b": text[:-1]}, 1),
        row("filecmp-hard-link", compare, pair, {"a": large}, links={"b": "a"}),
        row("filecmp-short-reads", compare, ["a", "/proc/self/fd/0"], source,
            mode=True, stdin=text + b"\x04"),
        row("filecmp-missing", compare, pair, source, 2),
        row("filecmp-read-error", compare, pair, source, 2, dirs=["b"]),
        row("filecmp-one-arg", compare, ["a"], source, 2, err=usage),
        row("filecmp-extra-arg", compare, ["a", "b", "a"], both, 2, err=usage),
        row("filecmp-empty-name", compare, ["", "a"], source, 2, err=usage),

        row("filecopy-small", copy, pair, source, after=both),
        row("filecopy-truncate", copy, pair, {"a": b"", "b": text}, after={"a": b"", "b": b""}),
        row("filecopy-large", copy, pair, {"a": large, "b": b"old"}, after={"b": large}),
        row("filecopy-alias", copy, ["a", "./a"], source, 1, after=source),
        row("filecopy-hard-link", copy, pair, source, 1, after=both, links={"b": "a"}),
        row("filecopy-one-arg", copy, ["a"], source, 1, after=source),
        row("filecopy-extra-arg", copy, ["a", "b", "a"], old, 1, after=old),
        row("filecopy-missing", copy, ["missing", "b"], old, 1, after=old),
        row("filecopy-open-error", copy, pair, source, 1, dirs=["b"], after=source),
        row("filecopy-read-error", copy, pair, {"b": text}, 1, dirs=["a"], after={"b": text}),
        row("filecopy-created", copy, pair, {}, 1, dirs=["a"], after={"b": b""}),
        row("filecopy-empty-destination", copy, ["a", ""], old, 1, after=old),
        row("filecopy-quota-empty", copy, pair, {"a": page}, 1, mode="quota", after={"a": page, "b": b""}),
        row("filecopy-quota-fits", copy, external, {}, mode="quota", extra=page, after={"b": page}),
        row("filecopy-quota-prefix", copy, external, {}, 1, mode="quota", extra=page + b"!", after={"b": page}),

        row("bytecount-sum", count, pair, {"a": b"hello\n", "b": b"world!\n"}, out=b"13\n"),
        row("bytecount-none", count, [], {}, out=b"0\n"),
        row("bytecount-repeated", count, ["a"] * 17, {"a": chunk}, out=f"{17 * len(chunk)}\n".encode()),
        row("bytecount-released", count, ["a", "/proc/self/fd/3"], source, 1),
        row("bytecount-missing", count, ["a", "missing", "b"], both, 1),
        row("bytecount-long-name", count, ["a", "x" * 4096], source, 1),
        row("bytecount-oversized-argv", count, ["x" * 65535] * 16, {}, 2),
        row("bytecount-read-error", count, pair, source, 1, dirs=["b"]),
        row("bytecount-write-error", count, ["a"], source, 1, mode="write-error"),

        row("echoarg-none", echo, [], {}, out=b"\n"),
        row("echoarg-empty", echo, [""], {}, out=b"\n"),
        row("echoarg-first", echo, ["hello", "ignored"], {}, out=b"hello\n"),
        row("echoarg-empty-first", echo, ["", "ignored"], {}, out=b"\n"),
        row("echoarg-whitespace", echo, [" -n\t\n "], {}, out=b" -n\t\n \n"),
        row("echoarg-utf8", echo, ["é β"], {}, out="é β\n".encode()),
        row("echoarg-long", echo, ["x" * 70000, "ignored"], {}, out=b"x" * 70000 + b"\n"),
        row("echoarg-oversize", echo, ["x" * 120000] * 9, {}, 2),
        row("echoarg-flush-error", echo, ["x"], {}, 2, mode="write-error"),
        row("echoarg-partial-flush", echo, ["x" * 5000], {}, 2, mode="full", out=b"x" * 4096),
    ]


def descriptor_checks(s):
    checks = []
    distinct = """pub fn distinct(a: usize, b: usize) -> (r: usize)
    requires a != b
    ensures r == 0
{
    if a == b {
        return 1;
    }
    return 0;
}
"""
    first = r'let f = fd_open(b"path\0", 0, 0);'
    second = r'let file = fd_open(b"path\0", 0, 0);'
    check = "if f > 18446744073709547520 { return 0; }"
    other = "if file > 18446744073709547520 { return 0; }"
    closed = "let c = fd_close(f);"
    stat = "let id = fd_stat(f, &mut out[0..128]);"
    for name, ok, steps, pair in [
        ("delayed", True, [first, second, check, other], "file, f"),
        ("observed", True, [first, check, stat, second, other], "f, file"),
        ("reused", False, [first, check, closed, second, other], "f, file"),
        ("aliased", False, [first, check, second, other], "f, f"),
        ("unchecked", False, [first, second], "f, file"),
    ]:
        project = s.work / name
        project.mkdir()
        route = '' if name == "delayed" else 'path = "driver"\n'
        (project / "pel.toml").write_text(route + 'target = "stream"\n')
        (project / "distinct.pel").write_text(distinct)
        lines = ["pub fn main(out: &mut [u8]) -> (r: usize)", "    requires out.len() == 1048576",
                 "    ensures r == 0, write.len() == 0", "    free r", "    free out[0..]", "    opens any file as names"]
        if closed in steps:
            lines.append("    closes any file as shut")
        if stat in steps:
            lines.append("    stats any file as ids")
        lines.extend(["{", *("    " + line for line in steps), f"    return distinct({pair});", "}"])
        (project / "main.pel").write_text("\n".join(lines) + "\n")
        s.run(s.pel, "build", project, name="file descriptors " + name, env={"PEL_FAST": "1", "PEL_FURTHEST": "1"},
              reject=None if ok else "main: no proof on the new path")
        if not ok:
            detail = (project / "build/main_body.err").read_text()
            require(re.search(r"(?:ON |STEP GOAL |\|- )(?:~\(k\d+ 0 = k\d+ 0\)|pel_distinct_requires\b)", detail)
                    and not re.search(r"out of time|took longer|budget ran out|panicked|stack overflow", detail, re.I),
                    "expected failure to establish distinct descriptors for " + name)
        checks.append(name)
    legacy = s.work / "unbounded"
    legacy.mkdir()
    for file in ("distinct.pel", "main.pel"):
        (legacy / file).write_bytes((s.work / "delayed" / file).read_bytes())
    (legacy / "pel.toml").write_text('target = "stream"\npath = "old"\n')
    s.run(s.pel, "build", legacy, name="unbounded events on the old path",
          reject="the old proof path requires read bounds for main")
    checks.append("unbounded")
    wrong = s.example("filecopy", "reversed")
    helper = wrong / "fd_replace.pel"
    code = helper.read_text()
    require(code.count("dst.before(cut)") == 1, "missing copy order guarantee")
    helper.write_text(code.replace("dst.before(cut)", "cut.before(dst)"))
    (wrong / "main.pel").write_text("""pub fn main(out: &mut [u8], args: &[u8]) -> (r: usize)
    requires out.len() == 1048576, args.len() <= 1048576
    ensures r == 0 || r == 1048577, write.len() == 0
    free r
    free out[0..]
    reads file 3 as src
    writes file 4 as dst
    truncates file 4 as cut
    may not return
{
    let x = fd_replace(3, 4, &mut out[0..4096]);
    if x == 1 {
        return 1048577;
    }
    return 0;
}
""")
    s.run(s.pel, "build", wrong, name="file descriptors reversed", env={"PEL_FAST": "1"},
          reject="kpre (16 * g + 8) (16 * g + 4)")
    checks.append("reversed")
    return checks


def command_laws(s, build):
    imports = [Path(p) for p in (build / "traces.uses").read_text().splitlines()]
    modules = [p for p in imports if p.name == "command.lib"]
    require(len(modules) == 1, "expected one command model in the entry proof")
    module, = modules
    uses = [*module.with_suffix(".uses").read_text().splitlines(), str(module)]
    folder = s.work / "command-laws"
    folder.mkdir()
    source = folder / "command_model.thy"
    source.write_bytes((s.share / "hol/clients" / source.name).read_bytes())
    source.with_suffix(".uses").write_text("\n".join(uses) + "\n")
    laws = ("review_open_missing_byte", "review_open_empty_nul", "review_open_nonempty_nul",
            "review_open_word_nul", "review_open_last_byte", "review_empty_command", "review_empty_stream",
            "review_zero_success_denied", "review_zero_branch", "review_encoded_prefix_denied",
            "review_encoded_exit_denied", "review_progress")
    s.run(s.bin / "pel-prover", *(arg for dep in uses for arg in ("--use", dep)),
          "--save", source.with_suffix(".lib"), source, *(arg for law in laws for arg in ("--require", law)),
          "--export", source.with_suffix(".holproof"), name="command model laws")
    return folder


def command_replay(s, projects, functions=()):
    builds = []
    images = []
    for project in projects:
        build = project / "build"
        builds.append(build)
        report = json.loads((build / "report.json").read_bytes())
        require(report["shape"] == "command" and report["exact"] and not report["open"]
                and not report["assumptions"] and report["contract_theorem"] == "program_contract",
                "incomplete command proof for " + project.name)
        target, = report["targets"]
        elf = (build / (project.name + ".linux")).read_bytes()
        code = (build / "linux.bin").read_bytes()
        require(target["target"] == "linux-arm64-command" and target["entry_theorem"] == "program_traces"
                and elf[256:] == code and len(code) == 240 + report["linked_bytes"]
                and code[240:] == (build / "program.bin").read_bytes(), "unexpected command layout")
        for unit, stem in (("program", "program"), ("traces", "linux")):
            images.extend(["--image", build / (unit + ".holproof"), stem + "_machine", build / (stem + ".bin")])
    builds.append(command_laws(s, builds[0]))
    for project, expected in functions:
        build = project / "build"
        report = json.loads((build / "report.json").read_bytes())
        require(report["shape"] == "function" and report["exact"] and not report["open"]
                and not report["assumptions"] and digest(build / "program.bin") == expected,
                "incomplete function proof or different code for " + project.name)
        builds.append(build)
        images.extend(["--image", build / "program.holproof", "program_machine", build / "program.bin"])
    log = s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
                "--py", "all", "--jobs", s.env["PEL_JOBS"], "--log", s.work / "command-replay", *builds, *images,
                name="independent command replay")
    summary = log.decode().strip().splitlines()[-1]
    require(consistent(summary), "command checkers disagree")
    return summary


def consistent(summary):
    pattern = r"([1-9]\d* traces, [1-9]\d* inferences, [1-9]\d* bytes)"
    return re.fullmatch(r"checked: " + pattern + r" by check\.go; \1 by check\.py; unchecked: 0", summary) is not None


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources(project):
    if (project / "pel.app.json").is_file():
        _, files, _, _, _ = application_inputs(project)
        return {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    return {p.name: digest(p) for p in sorted(project.iterdir()) if p.suffix in {".pel", ".peli", ".thy", ".toml"}}


def application_inputs(project):
    return runpy.run_path(str(Path(__file__).with_name("application.py")))["read_app"](project)


def assemble_command(s, name):
    project = s.example(name, "source_" + name)
    policies = s.work / (name + "-policies")
    product = s.work / (name + "-product")
    options = ["--app", project, "--jobs", s.env["PEL_JOBS"], "--json"]
    draft = json.loads(s.run(s.pel, "policy", *options, "-o", policies))
    built = json.loads(s.run(s.pel, "build", *options, "--policies", policies, "-o", product))
    spec, files, manifest, _, packages = application_inputs(project)
    require(spec["target"] == built["target"] == "command" and built["verified"]
            and draft["manifest_sha256"] == built["manifest_sha256"] == manifest
            and draft["packages"] == built["packages"] == packages and draft["sources"] == built["sources"] == sources(project)
            and draft["lock_sha256"] == built["lock_sha256"] and draft["free"] == built["free"]
            and draft["policy_sha256"] == built["policy_sha256"] == digest(policies / (name + ".json")),
            "application inputs or policy changed for " + name)
    flat = s.work / name
    flat.mkdir()
    for filename, data in files.items():
        (flat / filename).write_bytes(data)
    return built


def commands(s, samples, tests, mismatch):
    model = None
    images = {}
    receipts = {}
    contracts = {}
    policies = {}
    pairs = []
    bundles = {}
    artifacts = {}
    for name, sample in samples.items():
        exe, bundle, policy, model, result = executable_delivery(s, name, False, shared=model, command=sample)
        project = s.example(name)
        spec = json.loads(policy.read_bytes())
        require(spec["format"] == TARGET and spec["output"] == "workspace" and set(spec["theorem_sha256"]) == CLAIMS
                and set(spec["axioms"]) == {"infinity", "select", "eta"} and spec["stack_bytes"] == result["stack_bytes"] > 0
                and {"program_contract", "command_status", "program_allowed", "program_ensures",
                     "stream_told", "stream_live", "stream_short", "flush_step"} <= spec["review"].keys(),
                "incomplete command policy for " + name)
        require(sorted(CLAIMS) == sorted(result["checked_theorems"]) and result["inference_steps"] > 0,
                "incomplete command receipt for " + name)
        artifacts[name] = dict(sources=sources(project), policy=digest(policy), bundle=digest(bundle),
                               elf=digest(project / "build" / (name + ".linux")))
        images[name], receipts[name], policies[name], bundles[name] = exe, result, policy, bundle
        pairs.extend(["--pair", bundle, policy])
        contracts[name] = translations(s, project)
    require(len({r["elf_sha256"] for r in receipts.values()}) == len(images), "identical command executables")
    group = json.loads(s.run(s.verifier, *pairs, "--model", model, "--json", env={"PATH": "/no-tools"}))
    require(len(group) == len(receipts), "incomplete model replay")
    for i, (name, receipt) in enumerate(receipts.items()):
        shared = group[i]["shared_model_proofs"]
        require((shared > 0 if i else shared == 0) and group[i] == dict(receipt, shared_model_proofs=shared),
                "different command receipt with shared model")
    first, second = list(samples)[:2]
    s.run(s.verifier, bundles[second], "--model", model, "--policy", policies[first],
          reject=mismatch, env={"PATH": "/no-tools"})
    result = command_replay(s, [s.example(n) for n in samples])
    cases = tests(*(images[name] for name in samples))
    s.guests.extend(cases)
    tools = {name: digest(s.bin / name) for name in ("pel", "pel-prover", "pel-check", "pel-verify")}
    data = dict(receipts=receipts, executions=len(cases), independent=result, translations=contracts,
                shared_proofs=[x["shared_model_proofs"] for x in group],
                tools=tools, artifacts=artifacts, model_archive=digest(model))
    return data, images, policies, bundles, model


def utilities(s):
    data, images, policies, bundles, model = commands(s, SAMPLES, utility_cases, "contract differs from policy")
    first = s.example("filecmp")
    standalone = s.work / "standalone.pack"
    s.run(s.pel, "pack", first, "-o", standalone)
    check = s.run(s.verifier, standalone, "--policy", policies["filecmp"], "--elf", images["filecmp"],
                  "--json", env={"PATH": "/no-tools"})
    require(json.loads(check) == data["receipts"]["filecmp"], "different standalone command receipt")
    data["delivery"] = entry_checks(s, first, bundles["filecmp"], policies["filecmp"], model, command_target=True)
    data["resources"] = descriptor_checks(s)
    return data


def endpoint_cases(writecursor, recordpair, recordfile, writepair):
    cases = []

    def row(label, image, modes, status, exchanges, args=()):
        setup = ("args", {"endpoints": modes}, args)
        if status:
            setup = ("status", setup, status)
        (request, reply), *rest = exchanges
        cases.append((label, image, request, reply, ("files", setup, rest)))

    for mode in ("complete", "short", "blocked", "disconnected", "closed"):
        row("cursor-" + mode, writecursor, [mode], int(mode != "complete"), [(b"", b"")], ["alpha", "", "omega"])

    page = 4096

    def pattern(n, base):
        return bytes(base + (i // page) * 8 + i % 7 for i in range(n))

    for name, left, right, first, second in [
        ("both", 113, 97, "pipe", "pipe"),
        ("both-full", 113, 97, "full", "full"),
        ("peer-only", 113, 97, "full", "pipe"),
        ("primary-only", 113, 97, "pipe", "full"),
        ("short-held", 2 * page, 97, "pipe", "pipe"),
        ("short-peer", 113, 2 * page, "pipe", "pipe"),
        ("complete-no-repeat", page, 2 * page, "pipe", "gate"),
        ("again-resume", page, 2 * page, "full", "gate"),
        ("again-short", 2 * page, 2 * page, "full", "gate"),
        ("short-resume", 2 * page, 2 * page, "pipe", "gate"),
        ("short-twice", 3 * page, 2 * page, "pipe", "gate"),
    ]:
        a, b = pattern(left, 65), pattern(right, 97)
        x = b"\xa1" * page if first == "full" else b""
        y = b"\xb2" * page if second == "full" else b""
        sent = a[:page - len(x) + page * (second == "gate")]
        peer = b if second == "gate" else b[:page - len(y)]
        row("pair-" + name, writepair, [first, second], int(sent != a or peer != b),
            [(x, sent), (y, peer)], [a.decode(), b.decode()])
    for name, args in [("none", []), ("one", ["a"]), ("extra", ["a", "b", "c"]),
                       ("empty-first", ["", "b"]), ("empty-second", ["a", ""])]:
        row("pair-" + name, writepair, ["pipe", "pipe"], 1, [(b"", b"")] * 2, args)

    a = (b"\x03\nA\n\n", b"\x02")
    b = (b"\x01\0x\x02\0\0y", b"\x00\x01")
    empty = (b"", b"")
    row("records-both", recordpair, ["eof", "eof"], 0, [a, b])
    row("records-empty", recordpair, ["eof", "eof"], 0, [empty, empty])
    turns = [
        ((a[0] + b"\x03\nA", a[1]), empty),
        ((b"\n\n" + b[0], a[1] + b[1]), empty),
        (empty, (a[0] + b"\x01", a[1])),
        (empty, (b"\0\0", b"\x01")),
        (b, a),
    ]
    row("staggered-left", recordpair, ["staggered"] * 2, 0, [part for pair in turns for part in pair])
    row("staggered-right", recordpair, ["staggered"] * 2, 0, [part for pair in turns for part in reversed(pair)])
    for name, mode, data in [
        ("idle", "idle", empty), ("blocked", "blocked", (a[0], b"")), ("shutdown", "shutdown", (a[0], b"")),
        ("truncated", "eof", (a[0][:-1], b"")), ("selector", "eof", (b"\x01\x01x", b"")),
        ("zero", "eof", (b"\0", b"")), ("large", "eof", (a[0] + b"\x41", a[1])),
    ]:
        row("records-left-" + name, recordpair, [mode, "eof"], 1, [data, b])
        row("records-right-" + name, recordpair, ["eof", mode], 1, [b, data])

    full = b"\x40\n" + b"\n" * 64
    left = (full * 62 + b"\x01\n\n\x03", b"\x40" * 62 + b"\x01")
    right = (full * 62 + b"\x40\0\0x", b"\x40" * 62)
    right_end = (b"\0" * 62 + b"\x01\0x", b"\x3f\0")
    for name, code, left_end in [
        ("complete", 0, (b"\n\nA\n\x01\nx", b"\x02\0")),
        ("truncated", 1, (b"\n\nA\n\x01\n", b"\x02")),
        ("invalid", 1, (b"\x09", b"")),
    ]:
        row("dialog-left-" + name, recordpair, ["dialog"] * 2, code, [left, right, left_end, right_end])
        row("dialog-right-" + name, recordpair, ["dialog"] * 2, code, [right, left, right_end, left_end])
    for name, args, content, status, answer in [
        ("complete", ["in"], a[0] + b[0], 0, a[1] + b[1]),
        ("empty", ["in"], b"", 0, b""),
        ("crossing", ["in"], left[0] + b"\n\nA\n", 0, left[1] + b"\x02"),
        ("truncated", ["in"], left[0] + b"\n\n", 4, left[1]),
        ("invalid", ["in"], a[0] + b"\x03\x09", 3, a[1]),
        ("missing", ["absent"], b"", 1, b""),
        ("usage", [], b"", 2, b""),
    ]:
        files = {"in": content}
        mode = ("args", ("made", ("named", False, files), files), args)
        mode = ("stderr", mode, b"")
        if status:
            mode = ("status", mode, status)
            answer = ("fails", answer)
        cases.append(("recordfile-" + name, recordfile, b"", answer, mode))
    return cases


REFUSALS = {
    "skip": ("writecursor", "fd_flush", "(lo + n) as u64", "hi as u64", "could not show: ensures clause 6"),
    "duplicate": ("writecursor", "fd_flush", "&buf[lo..hi]", "&buf[0..hi]", "could not show: ensures clause 5"),
    "index": ("writecursor", "fd_flush", "let hi = range[1]", "let hi = range[2]", "could not show: 2 < range.len()"),
    "arm": ("writepair", "write_turn", "poll_fd(f, 2,", "poll_fd(f, 1,", "could not show: ensures clause 5"),
    "retry": ("writepair", "write_turn", "if ready == 2 {", "if ready != 2 {", "could not show: ensures clause 8"),
    "request": ("recordpair", "await_input", "poll_word(4, y)", "poll_word(3, y)", "could not show: ensures clause 8"),
    "slot": ("recordpair", "await_input", "poll_pair(a, b,", "poll_pair(b, a,", "could not show: ensures clause 7"),
    "wait": ("recordpair", "rounds", "invariant on break waits_log.count() > 0",
             "invariant on break waits_log.count() > 1", "could not show: part 20 of what the loop keeps"),
    "descriptor": ("recordpair", "rounds", "frame_pump(4, buf, b)", "frame_pump(3, buf, b)",
                   "could not show: part 6 of what the loop keeps"),
    "state": ("recordpair", "rounds", "frame_pump(4, buf, b)", "frame_pump(4, buf, a)",
              "could not show: part 9 of what the loop keeps"),
    "failure": ("recordpair", "main", "if status == 0 {\n        return 0;", "if status == 0 {\n        return 1048577;",
                "could not show: ensures clause 18"),
}


def library_edits(s):
    project = s.example("recordio", "editing")
    for env in ({"PEL_APPROVED": "1"}, {"PEL_EDIT_SCOPE": "all"}):
        s.run(s.pel, "edit", project, "frame_step", env=env, reject="has no main.pel")
    s.run(s.pel, "build", project, reject="has no main.pel")
    s.run(s.pel, "edit", project, "main", reject="has no main.pel")
    disk = s.run(s.pel, "edit", project, "frame_step")
    protocol = runpy.run_path(str(s.share / "benchmarks/editloop/snapshot.py"))
    files = {p.name: p.read_bytes() for p in project.iterdir() if p.suffix in (".pel", ".peli") or p.name == "pel.toml"}
    tree = protocol["root"](files)
    name = "frame_step.pel"
    broken = files[name].replace(b"return 66;", b"return 65;")
    requests, inputs = [], []
    for changes in ({}, {name: broken}, {name: files[name]}):
        tree, line = protocol["request"](tree, "frame_step", changes)
        inputs.append(protocol["identity"](tree))
        requests.append(line)
    snapshot = s.run(s.pel, "edit", project, "--snapshot", source=b"".join(requests))

    def events(output):
        return [json.loads(line.split(b"\t", 1)[1]) for line in output.splitlines() if line.startswith(b"pel-edit\t")]

    first, checked = events(disk)
    before, ok, refusal, after, restored = events(snapshot)
    for pending, done in ((first, checked), (before, ok), (after, restored)):
        require(pending["stage"] == "generated" and done["stage"] == "checked" and done["checker"]["OK"] is True
                and pending["linked"] is done["linked"] is False and pending["inputs"] == done["inputs"]
                and pending["proof_sha256"] == done["checker"]["Proof"] and done["checker"]["Name"] == "frame_step",
                "missing local proof of library function")
    require([e["inputs"] for e in (ok, refusal, restored)] == inputs and inputs[0] == inputs[2] != inputs[1]
            and refusal["stage"] == "rejected" and "the ensures of frame_step" in refusal["error"]
            and all(e["applied"] for e in (ok, refusal, restored)), "stale library edit result")


def endpoints(s):
    library_edits(s)
    _, kit, policy, _ = s.component("recordio", "recordio")
    hosts = s.link(s.share / "hol/clients/recordio.c", kit, "recordio", "recordio-client")
    library = s.verify(kit, policy, hosts)
    apps = {name: assemble_command(s, name) for name in ("recordpair", "recordfile")}
    data, images, policies, bundles, model = commands(s, ENDPOINTS, endpoint_cases, "machine model differs from policy")
    data["library"] = library["policy_sha256"]
    data["linked"] = [image["sha256"] for image in library["linked"]]
    data["applications"] = {}
    for name, app in apps.items():
        require(app["verification"] == data["receipts"][name] and app["sources"] == data["artifacts"][name]["sources"],
                "assembled and direct builds differ for " + name)
        data["applications"][name] = dict(manifest=app["manifest_sha256"], packages=app["packages"],
                                          policy=app["policy_sha256"], elf=app["executables"]["linux-arm64"])
    changed = s.example("writecursor", "relaxed")
    path = changed / "main.pel"
    text = path.read_text()
    require(text.count("sent.count() <= 2") == 1, "missing write bound")
    path.write_text(text.replace("sent.count() <= 2", "sent.count() <= 3"))
    other = s.work / "relaxed.policy"
    s.run(s.pel, "build", changed)
    review = json.loads(s.run(s.pel, "review", changed, "--all", "--json"))
    s.run(s.pel, "approve", changed, "--all", "--expect", review["proposed_lock_sha256"])
    s.run(s.pel, "build", changed, env={"PEL_APPROVED": "1"})
    s.run(s.pel, "policy", changed, "-o", other)
    original, altered = (json.loads(p.read_bytes()) for p in (policies["writecursor"], other))
    data["relaxed"] = dict(elf=digest(changed / "build/relaxed.linux"), policy=digest(other))
    require(data["relaxed"]["elf"] == digest(images["writecursor"]) and original["model_sha256"] == altered["model_sha256"]
            and original["contract_sha256"] != altered["contract_sha256"], "expected two contracts for identical machine code")
    s.run(s.verifier, bundles["writecursor"], "--model", model, "--policy", other,
          reject="contract differs from policy", env={"PATH": "/no-tools"}, name="refuse relaxed policy")
    data["refused"] = []
    for label, (example, function, original, replacement, expected) in REFUSALS.items():
        project = s.work / ("bad_" + label)
        project.mkdir()
        for filename in data["artifacts"][example]["sources"]:
            (project / filename).write_bytes((s.example(example) / filename).read_bytes())
        path = project / (function + ".pel")
        if not path.is_file():
            path.write_bytes((s.share / "lib" / path.name).read_bytes())
        text = path.read_text()
        require(text.count(original) == 1, "missing edit for " + label)
        path.write_text(text.replace(original, replacement))
        s.run(s.pel, "build", project, reject=expected, name="refuse " + label,
              env={"PEL_FAST": "1", "PEL_FURTHEST": "1"})
        data["refused"].append(label)
    return data


def producer_log(builds, logs):
    expected = [f"PEL LINUX PRODUCERS {len(builds)}"]
    for image, entry in builds.items():
        first, warm, receipt = (entry.get(key) for key in ("build_ms", "rebuild_ms", "receipt_sha256"))
        require(all(type(t) is int and t >= 0 for t in (first, warm))
                and isinstance(receipt, str) and re.fullmatch("[0-9a-f]{64}", receipt),
                "incomplete Linux producer result for " + image)
        expected.append(f"PEL LINUX PRODUCED {image} {first} {warm} {receipt}")
    observed = [line for line in logs.splitlines() if line.startswith("PEL LINUX PRODUCE")]
    require(sorted(observed) == sorted(expected), "Linux producer log differs from the build receipts")


def release_commands(system, logs, root, tools, phase, samples, cases, minimum):
    producer_log(system["linux_builds"], logs)
    data = system[phase]
    receipts = data["receipts"]
    labels = [row[0] for row in cases]
    require(data["artifacts"].keys() == samples.keys() and data["tools"] == tools
            and re.fullmatch("[0-9a-f]{64}", data["model_archive"]), "incomplete command inputs")
    require(receipts.keys() == samples.keys() and len(set(labels)) == len(labels)
            and all(system["linux"].count(label) == 1 for label in labels)
            and data["executions"] == len(labels) >= minimum and set(samples.values()) <= set(labels)
            and len({r["elf_sha256"] for r in receipts.values()}) == len(samples), "incomplete command executions")
    for name, receipt in receipts.items():
        files = data["artifacts"][name]
        require(files["sources"] == sources(root / "examples" / name)
                and all(re.fullmatch("[0-9a-f]{64}", files[key]) for key in ("policy", "bundle", "elf"))
                and files["policy"] == receipt.get("policy_sha256") and files["elf"] == receipt.get("elf_sha256"),
                "different command source, policy or image for " + name)
        payload = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
        built = system["linux_builds"].get(name + ".linux", {})
        require(receipt in system["linux_services"] and receipt["verified"] and receipt["target"] == TARGET
                and receipt["inference_steps"] > 0 and receipt["stack_bytes"] > 0
                and receipt["shared_model_proofs"] == 0 and receipt["proofs"] > 0
                and sorted(receipt["checked_theorems"]) == sorted(CLAIMS)
                and built.get("receipt_sha256") == hashlib.sha256(payload).hexdigest()
                and data["translations"][name] > 0, "missing command verification for " + name)
    shared = data["shared_proofs"]
    require(len(shared) == len(samples) and shared[0] == 0
            and min(shared[1:]) > 0 and len(set(shared[1:])) == 1 and consistent(data["independent"]),
            "incomplete command replay")
    return data


def release_utilities(system, logs, root, tools):
    data = release_commands(system, logs, root, tools, "utilities", SAMPLES, utility_cases(None, None, None, None), 46)
    require(set(data["resources"]) == RESOURCES
            and {"missing", "unrelated", "status-absent", "status-unrelated", "header", "argv", "start", "body",
                 "target", "model", "contract", "program_traces", "program_status"} <= set(data["delivery"]),
            "incomplete command replay or rejection checks")
    return data["executions"]


def endpoint_log(cases, producers):
    expected = []
    for label, _, _, _, setup in cases:
        if not isinstance(setup, tuple) or not setup or setup[0] != "files":
            continue
        mode = setup[1]
        status = mode[2] if mode[0] == "status" else 0
        expected.append(f"PEL ENDPOINTS {label} {status}")
        if producers and label in ENDPOINTS.values():
            expected.append(expected[-1])
    return expected


def release_endpoints(system, logs, root, tools):
    cases = endpoint_cases(None, None, None, None)
    data = release_commands(system, logs, root, tools, "endpoints", ENDPOINTS, cases, 52)
    linked = data["linked"]
    receivers = [r for r in system["linux_receivers"] if r["phase"] == "endpoints" and r["name"] == "recordio"]
    require(re.fullmatch("[0-9a-f]{64}", data["library"]) and system["linux"].count("recordio-client") == 1
            and len(linked) == len(set(linked)) == 2 and all(re.fullmatch("[0-9a-f]{64}", image) for image in linked)
            and receivers == [dict(name="recordio", phase="endpoints", policy_sha256=data["library"],
                                   exports=1, linked=2, images=linked)], "missing linked record library")
    require(set(data["applications"]) == {"recordpair", "recordfile"}, "missing command applications")
    for name, application in data["applications"].items():
        _, _, manifest, _, packages = application_inputs(root / "examples" / name)
        artifact = data["artifacts"][name]
        require(set(packages) == {"recordio"} and application == dict(manifest=manifest, packages=packages,
                elf=artifact["elf"], policy=artifact["policy"]), "different command application for " + name)
    apps = data["applications"]
    require(apps["recordfile"]["packages"] == apps["recordpair"]["packages"], "different record libraries")
    observed = [line for line in logs.splitlines() if line.startswith("PEL ENDPOINTS ")]
    require(sorted(observed) == sorted(endpoint_log(cases, True)), "incomplete endpoint log")
    relaxed, original = data["relaxed"], data["artifacts"]["writecursor"]
    require(relaxed["elf"] == original["elf"] and relaxed["policy"] != original["policy"]
            and re.fullmatch("[0-9a-f]{64}", relaxed["policy"]), "missing alternate contract for the same ELF")
    expected = [("refuse " + label, fields[-1]) for label, fields in REFUSALS.items()]
    expected.append(("refuse relaxed policy", "contract differs from policy"))
    actual = [(c["name"], c.get("rejection")) for c in system["commands"]
              if c.get("phase") == "endpoints" and c["name"].startswith("refuse ") and c["status"] == 1]
    require(sorted(actual) == sorted(expected) and data["refused"] == list(REFUSALS), "missing endpoint refusals")
    return data["executions"]
