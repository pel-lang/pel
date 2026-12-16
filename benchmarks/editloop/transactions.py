import argparse
import json
import os
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
base = runpy.run_path(str(HERE / "scenarios.py"))
snap, session, scratch, require, fixture = (base[k] for k in ("snap", "session", "scratch", "require", "fixture"))


def changed(data, old, new):
    require(data.count(old) == 1, f"bad test edit {old}")
    return data.replace(old, new)


def verdict(report):
    return {k: v for k, v in report.items() if k not in {"Replayed", "Hits", "Obligations", "ObligationHits", "SavedSteps", "Captured", "Prechecked"}}


class Run:
    def __init__(self, work, tools, env, files):
        self.work = work
        self.files = files.copy()
        self.tree = snap["root"](files)
        self.original = snap["identity"](self.tree)
        self.rows = {}
        self.project = work / "project"
        self.project.mkdir(parents=True)
        for name, raw in files.items():
            (self.project / name).write_bytes(raw)
        self.editor = session["Session"]((tools / "pel", "edit", self.project, "--snapshot"), env, work / "editor.log")
        self.verified = {}
        self.proof = None

    def check(self, label, target, changes=None, *, reject=None, broken=None, reuse=False, race=None):
        require(label not in self.rows, "duplicate case")
        updates = changes or {}
        tree, request = snap["request"](self.tree, target, updates)
        if broken is not None:
            require(reject is not None and not reuse, "broken request should be rejected")
            request = broken(request)
        else:
            self.tree = tree
            for key, raw in updates.items():
                if raw is None:
                    del self.files[key]
                else:
                    self.files[key] = raw
        expected = snap["identity"](snap["root"](self.files))
        require(snap["identity"](self.tree) == expected, "incremental snapshot differs from a full rebuild")
        events, metrics = self.editor.request(target, on_generated=race, prepare=lambda: request)
        require(not (self.project / "build").exists(), "editor published an artifact")
        require(all(e.get("snapshot") == snap["SCHEMA"] and e["inputs"] == expected
                    and e.get("applied") is (broken is None) for e in events.values()), label + " changed inputs")
        row = self.rows[label] = dict(id=self.editor.number, target=target, inputs=expected, stages=list(events),
                                      applied=broken is None, process=metrics)
        if reject is not None:
            require(list(events) == ["rejected"] and reject in events["rejected"]["error"],
                    f"{label} should reject with {reject}, got {str(events)[-450:]}")
            self.verified = {}
            row["rejected"] = reject
            return
        if reuse:
            require(list(events) == ["checked"] and target in self.verified, label + " missed prior verdict")
            prior = self.verified[target]
            done = events["checked"]
            require(done["reused_from"] == prior["id"] and
                    done["reused_inputs"] == prior["inputs"] and
                    all(done[k] == prior[k] for k in ("name", "calls", "checker", "linked")),
                    label + " reused a different verdict")
            row["reused_from"] = done["reused_from"]
        else:
            session["check"](events, label, target)
            pending = events["generated"]
            require(pending["temporary"] and "reused_from" not in events["checked"], label + " lost fresh replay")
            self.proof = Path(pending["proof"])
            self.verified[target] = events["checked"]
        checker = events["checked"]["checker"]
        prechecked = checker.get("Prechecked", 0)
        require(type(prechecked) is int and 0 <= prechecked <= checker["Steps"], "invalid early replay count")
        row["prechecked"] = prechecked
        report = verdict(checker)
        row["report"] = report
        return report

    def run(self, actions):
        with self.editor:
            actions(self)
        require(self.proof is not None and not self.proof.parent.parent.exists(), "private workspace leaked")
        require(snap["identity"](self.tree) == self.original, "incomplete restoration")
        return dict(rows=self.rows, session=self.editor.summary)


def graph(test):
    leaf, caller = "node_3", "node_4"
    key = leaf + ".pel"
    raw = test.files[key]
    moved = changed(raw, b"return a + b;", b"return b + a;")
    bad = changed(raw, b"return a + b;", b"return a;")
    weak = changed(raw, b"ensures r == a + b", b"ensures r <= a + b")
    ask = test.check

    def race():
        (test.project / key).write_bytes(bad)
        (test.project / "pel.toml").write_text("invalid\n")
        (test.project / "side.pel").write_text("bad\n")

    first = ask("initial", leaf, race=race)
    require((test.project / key).read_bytes() == bad, "disk edit did not run")
    ask("unchanged", leaf, reuse=True)
    ask("identical_bytes", leaf, {key: raw}, reuse=True)
    parent = test.tree
    old = snap["request"](parent, leaf, {})[1]
    second = ask("swap", leaf, {key: moved})
    require(first["Face"] == second["Face"] and all(first[k] != second[k] for k in ("Proof", "Machine", "Code")),
            "same-length edit did not change code")
    ask("stale", leaf, reject="parent changed", broken=lambda _: old)
    require(ask("after_stale", leaf) == second, "stale client changed tree")
    ask("parent", leaf, {key: raw}, reject="parent changed",
        broken=lambda x: x.replace(snap["identity"](test.tree).encode(), b"0" * 64, 1))
    ask("wrong_digest", leaf, {key: raw}, reject="digest mismatch",
        broken=lambda x: x.replace(test.original.encode(), b"0" * 64, 1))
    for label, suffix, error in (
        ("duplicate", key + "\t-", "duplicate"),
        ("malformed", "insert.pel\tzz", "hexadecimal"),
        ("partial", "insert.pel", "missing source"),
        ("odd", "insert.pel\t0", "truncated"),
        ("invalid_text", "insert.pel\tff", "utf-8"),
        ("absent", "insert.pel\t-", "missing input"),
        ("escape", "../main.pel\t00", "unsupported"),
        ("settings", "pel.toml\t00", "unsupported"),
        ("law", "main.law\t00", "unsupported"),
        ("external", "side.pel\t" + b'pub fn side() = "outside.thy";'.hex(), "external proofs"),
    ):
        ask(label, leaf, {key: raw}, reject=error, broken=lambda x: x[:-1] + b"\t" + suffix.encode() + b"\n")
    require(ask("atomic", leaf) == second, "partial change escaped a rejected batch")
    ask("bad_body", leaf, {key: bad}, reject="no proof")
    ask("bad_again", leaf, reject="no proof")
    require(ask("repaired", leaf, {key: raw}) == first, "failed proof poisoned recovery")
    calls = ask("caller", caller)
    require(set(calls["Calls"]) == {leaf}, "wrong assumption")
    require(ask("conditional", caller, {key: bad}) == calls, "unchanged assumption was lost")
    ask("changed_callee", leaf, reject="no proof")
    ask("weaker", caller, {key: weak}, reject="no proof")
    ask("delete", leaf, {key: None}, reject=leaf)
    require(ask("add", leaf, {key: raw}) == first, "replacement did not recover")
    other = changed(raw, b"node_3", b"another")
    forward = test.files[caller + ".pel"]
    redirect = forward.replace(b"node_3", b"another")
    renamed = ask("rename", caller, {key: None, "another.pel": other, caller + ".pel": redirect})
    require(set(renamed["Calls"]) == {"another"} and renamed["Proof"] != calls["Proof"], "stale callee")
    require(ask("restore", caller, {key: raw, "another.pel": None, caller + ".pel": forward}) == calls,
            "rename did not reverse")
    main = test.files["main.pel"]
    ask("no_main", leaf, {"main.pel": None}, reject="no main.pel")
    require(ask("final", leaf, {"main.pel": main}) == first, "main restoration did not recover")
    literal = changed(raw, b"return a + b;", b"return a + b + PAD;")
    decl = b"const PAD: usize = 0;\n"
    module = "limits.peli"
    zero = ask("vocabulary", leaf, {key: literal, module: decl})
    ask("repeat_constant", leaf, reuse=True)
    note = {"unused.peli": b"const FREE: usize = 1;\n"}
    require(ask("another_target", caller, note) == calls, "body now invalidates caller proof")
    require(ask("unrelated_return", leaf, reuse=True) == zero, "return lost old dependencies")
    ask("unrelated_swap", caller, {"unused.peli": None}, reuse=True)
    ask("unrelated_alt", leaf, note, reuse=True)
    require(ask("additional_provider", leaf, {"unused.peli": decl}) == zero, "identical declaration changed meaning")
    ask("conflict", leaf, {"unused.peli": decl.replace(b"0", b"2")}, reject="PAD")
    require(ask("remove_provider", caller, {"unused.peli": None}) == calls, "bad provider escaped")
    require(ask("cleared_on_error", leaf) == zero, "history survived failure")
    ask("constant_only", leaf, {module: decl.replace(b"0", b"1")}, reject="no proof")
    ask("constant_bad_again", leaf, reject="no proof")
    require(ask("constant_repair", leaf, {module: decl}) == zero, "same-size constant recovery failed")
    ask("no_constant", leaf, {module: None}, reject="PAD")
    moved = ask("move_provider", leaf, {"other.peli": decl})
    require(moved["Code"] == zero["Code"], "provider location changed code")
    shadow = b"pub fn other() -> (r: usize) ensures r == 0 { return 0; }\n"
    ask("shadow", leaf, {"other.pel": shadow}, reject="PAD")
    require(ask("unshadow", leaf, {"other.pel": None}) == moved, "provider not restored")
    require(ask("drop_provider", leaf, {key: raw, "other.peli": None}) == first, "constant leaked")
    ask("wrong_restored_digest", leaf, {key: bad}, reject="digest mismatch",
        broken=lambda data: b"\t".join([*data.split(b"\t")[:2], test.original.encode(), *data.split(b"\t")[3:]]))
    require(ask("after_wrong_digest", leaf) == first, "mismatched digest mutated a verified edit")
    ask("last_repeat", leaf, reuse=True)


def instances(test):
    ask = test.check
    byte = ask("byte", "get__pel_u8")
    word = ask("word", "get__pel_u64")
    require(byte["Code"] != word["Code"] and byte["Face"] != word["Face"], "instances aliased")
    target = "first__pel_u64"
    first = ask("caller", target)
    require(first["Calls"] == ["get__pel_u64"], "wrong instance dependency")
    ask("byte_return", "get__pel_u8", reuse=True)
    ask("word_after_note", "get__pel_u64", {"unused.peli": b"const UNKNOWN: usize = 7;\n"}, reuse=True)
    ask("generic_return", target, {"unused.peli": None}, reuse=True)
    raw = test.files["get.peli"]
    weak = changed(raw, b"ensures r == s[i]", b"ensures r <= s[i]")
    weak_word = ask("generic_switch", "get__pel_u64", {"get.peli": weak})
    require(weak_word["Face"] != word["Face"], "cached strong contract")
    ask("interface", target, reject="no proof")
    restored = ask("interface_repair", target, {"get.peli": raw})
    require(first == restored, "interface repair failed")
    code = test.files["get.pel"]
    require(ask("inferred", target, {"get.peli": None}) == first, "inferred interface differs")
    ask("body_contract", target, {"get.pel": changed(code, b"r == s[i]", b"r <= s[i]")}, reject="no proof")
    require(ask("restore", target, {"get.peli": raw, "get.pel": code}) == first, "generic recovery failed")
    ask("repeat", target, reuse=True)


def trial(work, tools, jobs, cache=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_CACHE=str(cache or work / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1")
    out = dict(schema="pel-edit-snapshot-changes-1", tools=base["identity"](tools))
    out["graph"] = Run(work / "graph", tools, env, fixture["sources"]("shared-7")[0]).run(graph)
    files = {name: (ROOT / "examples/elements" / name).read_bytes() for name in ("get.pel", "get.peli", "first.pel")}
    files["pel.toml"] = b'target = "function"\npath = "driver"\n'
    files["main.pel"] = changed((ROOT / "examples/searchlib/head_sum.pel").read_bytes(), b"fn head_sum(", b"fn main(")
    out["instances"] = Run(work / "generic", tools, env, files).run(instances)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--bin", type=Path, required=True)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    dest = args.output.resolve()
    dest.mkdir(parents=True)
    result = dict(passed=False)
    try:
        with scratch["workspace"](dest, result, True) as work:
            result.update(trial(work, args.bin.resolve(), args.jobs, args.cache.resolve() if args.cache else None))
        result["passed"] = True
        print("verified", sum(len(result[k]["rows"]) for k in ("graph", "instances")), "snapshot requests")
    finally:
        (dest / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
