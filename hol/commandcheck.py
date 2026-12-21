import hashlib
import json
from pathlib import Path
import re
import sys


TARGET = "pel-linux-arm64-command-1"
CLAIMS = {"argv_installed", "argv_sized", "head_made", "head_sized", "linux_made", "linux_sized",
          "program_contract", "program_sized", "program_status", "program_traces", "start_installed", "start_sized"}
SAMPLES = {"filecmp": "filecmp-equal", "filecopy": "filecopy-small", "bytecount": "bytecount-sum", "echoarg": "echoarg-first"}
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


def command_replay(s, projects):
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
    return {p.name: digest(p) for p in sorted(project.iterdir()) if p.suffix in {".pel", ".peli", ".thy", ".toml"}}


def utilities(s):
    model = None
    images = {}
    receipts = {}
    contracts = {}
    policies = {}
    pairs = []
    bundles = {}
    artifacts = {}
    for name, sample in SAMPLES.items():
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
    s.run(s.verifier, bundles["filecopy"], "--model", model, "--policy", policies["filecmp"],
          reject="contract differs from policy", env={"PATH": "/no-tools"})
    first = s.example("filecmp")
    standalone = s.work / "standalone.pack"
    s.run(s.pel, "pack", first, "-o", standalone)
    check = s.run(s.verifier, standalone, "--policy", policies["filecmp"], "--elf", images["filecmp"],
                  "--json", env={"PATH": "/no-tools"})
    require(json.loads(check) == receipts["filecmp"], "different standalone command receipt")
    entries = entry_checks(s, first, bundles["filecmp"], policies["filecmp"], model, command_target=True)
    result = command_replay(s, [s.example(n) for n in SAMPLES])
    cases = utility_cases(images["filecmp"], images["filecopy"], images["bytecount"], images["echoarg"])
    s.guests.extend(cases)
    tools = {name: digest(s.bin / name) for name in ("pel", "pel-prover", "pel-check", "pel-verify")}
    return dict(receipts=receipts, executions=len(cases), independent=result, translations=contracts, resources=descriptor_checks(s),
                delivery=entries, shared_proofs=[x["shared_model_proofs"] for x in group],
                tools=tools, artifacts=artifacts, model_archive=digest(model))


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


def release_utilities(system, logs, root, tools):
    producer_log(system["linux_builds"], logs)
    data = system["utilities"]
    receipts = data["receipts"]
    labels = [row[0] for row in utility_cases(None, None, None, None)]
    cases = set(labels)
    require(data["artifacts"].keys() == SAMPLES.keys() and data["tools"] == tools
            and re.fullmatch("[0-9a-f]{64}", data["model_archive"]), "incomplete command inputs")
    require(receipts.keys() == SAMPLES.keys() and len(cases) == len(labels)
            and all(system["linux"].count(label) == 1 for label in cases)
            and data["executions"] == len(cases) >= 46 and set(SAMPLES.values()) <= cases
            and len({r["elf_sha256"] for r in receipts.values()}) == len(SAMPLES), "incomplete command executions")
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
    require(set(data["resources"]) == RESOURCES and len(shared) == len(SAMPLES) and shared[0] == 0
            and min(shared[1:]) > 0 and len(set(shared[1:])) == 1 and consistent(data["independent"])
            and {"missing", "unrelated", "status-absent", "status-unrelated", "header", "argv", "start", "body",
                 "target", "model", "contract", "program_traces", "program_status"} <= set(data["delivery"]),
            "incomplete command replay or rejection checks")
    return data["executions"]
