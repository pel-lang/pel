from dataclasses import dataclass
from pathlib import Path
import re

import component
from author import splice
from verify import OUTPUT, Proof, Rejected, Unplaced, artifact, stamp


def declaration(text):
    fn = component.declared(text)
    if ([kind for _, kind in fn.parameters] != ["&mut [u8]"] or fn.result != "usize"
            or fn.stack != "0" or fn.macos or fn.ghosts):
        raise Rejected("expected one mutable byte slice, a usize result and stack 0")
    return fn


def requested(compiler, text):
    declaration(text)
    page, = compiler.render(("policy.thy",), "page", text, OUTPUT)
    goal, marker, extra = page.decode("ascii").partition("define available")
    expected = r"""define available = ?r h. asked (\i. T) (\i. T) r h;
define callable = available;
define policy image = callable /\ viable asked /\ covered 18 asked (\r h t. T) wanted 0 image;"""
    if (marker + extra).strip() != expected:
        raise Rejected("the declaration has unsupported callability or return requirements")
    return goal


@dataclass(frozen=True)
class Input:
    folder: Path
    name: str
    header: bytes

    @classmethod
    def load(cls, folder, region, hollow):
        text = artifact(folder / "contract.peli", 1 << 20)
        fn = declaration(text)
        if fn.name != region.name:
            raise Rejected(f"expected the proof of '{region.name}', got '{fn.name}'")
        data = artifact(folder / "body.bin", 1 << 20)
        if data != region.data:
            raise Rejected(f"different code at '{region.name}'")
        return cls(folder, fn.name, hollow(fn, text.decode("ascii")))

    def reference(self, compiler, prefix):
        chosen, = compiler.render(("chosen.pel",), "select", self.header, self.name, OUTPUT)
        raw, = compiler.render(("reference.thy",), "reference", chosen, OUTPUT)
        text = raw.decode("ascii")
        names = re.findall(r"^define (\w+)", text, re.M)
        if "request" not in names:
            raise Rejected(f"expected a function statement for '{self.name}'")
        return re.sub(r"\b(" + "|".join(names) + r")\b", prefix + r"\1", text)


def rank(text, prefix):
    found = re.findall(r"^define (" + prefix + r"spec_\w+)_fit .*? = \(if (.+?) then ", text, re.M)
    if len(found) != 1:
        raise Rejected("expected a single prefix count defined by recursion on the input length")
    return found[0]


def forwarding(left, right, goal):
    count, condition = rank(left, "left_")
    given, _ = rank(goal, "policy_")
    cell = "(a0 (a1 + a3))"
    value = "(h ((r 0) + j))"
    rhs = re.findall(r"\(\(after \(\(r 0\) \+ j\)\) = (.+?)\)\) /\\ ", right)
    if cell not in condition or len(rhs) != 1 or value not in rhs[0]:
        raise Rejected("expected a byte filter followed by an in-place update at each index")
    op = rhs[0].replace(value, "x")
    test_i = condition.replace(cell, "(h (p + i))")
    test_j = condition.replace(cell, "(h (p + j))")
    test_x = condition.replace(cell, "x")
    return rf"""
theorem forwarding_count: !n h p.
  pack_rank (\i. {count} i h p n) (\i. {test_i}) n
proof
  intro
  have correct "{count}_fit (@g. {count}_fit g)"
  {{ use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). if {condition} then g a0 a1 a2 + 1 else g a0 a1 a2"
    have some "{count}_fit g"
    {{ unfold [{count}_fit_def]; split
      {{ intro; simp }}
      {{ intro; have next "a3 + 1 = SUC a3" {{ arith }}; rewrite [next, h2] }} }}
    use select_ax "\g. {count}_fit g" "g"; assumption }}
  unfold_at correct [{count}_fit_def]
  unfold [pack_rank_def, {count}_def, {count}_fit_def]; split
  {{ apply h1 }}
  {{ intro; rewrite [h2]; cases "{test_j}" >> simp }}
qed

theorem forwarding_name: !i h p n.
  {given} i h p n = {count} i h p n
proof
  intro; simp [{given}_def, {count}_def, {given}_fit_def, {count}_fit_def]
qed

theorem selected_unit: (\x. {given} 1 (\q. x) 0 1 = 1) = (\x. {test_x})
proof
  ext; use forwarding_count "1" "\q. x" "0"
  unfold_at h1 [pack_rank_def]
  have zero "(0:num) < 1" {{ arith }}
  note take h2 "0"
  simp_at take [h1]
  rewrite [forwarding_name, h3]
  cases "{test_x}" >> simp
qed

theorem forwarding: feeds (\x. {given} 1 (\q. x) 0 1 = 1) asked wanted left_admitted left_agreed right_admitted right_agreed
proof
  rewrite [selected_unit]
  apply pass_updates "{count}" "\x. {op}"
  {{ intro; unfold_at h1 [asked_def]
    conjs >> {{ assumption | {{ intro; unfold [left_admitted_def]; simp [UPDATE_def] }} }} }}
  {{ intro; unfold_at h1 [left_agreed_def]
    unfold [prefix_copy_def]
    conjs >> {{ assumption | apply forwarding_count }} }}
  {{ intro; unfold [right_admitted_def]
    conjs >> {{ assumption | {{ intro; use h5 "v0"; {{ assumption | arith }} }} }} }}
  {{ intro; unfold_at h1 [right_agreed_def]; conjs >> assumption }}
  {{ intro; unfold [wanted_def]; rewrite [forwarding_name]
    conjs >> {{ assumption | {{ intro; assumption }} | {{ intro; apply h3 >> assumption }} }} }}
qed
"""


def join(prover, model, policy, rules, image, inputs, imported, script, package):
    use = [*model, policy]
    support, _ = prover.build("route", use, rules)
    terms, _ = prover.build("imports", [*use, support], [imported])
    try:
        connector, _ = prover.build("connecting", [*use, support, terms], [script], "connect")
    except Unplaced as exc:
        if "single_admits:" in str(exc):
            raise Rejected("cannot establish the helper's input conditions from the declaration", exc.whole) from exc
        if "single_result:" in str(exc):
            raise Rejected("cannot derive the declared result from the helper's contract", exc.whole) from exc
        if "single_sample:" in str(exc) or "single_possible:" in str(exc):
            raise Rejected("cannot exhibit a nonempty input satisfying the caller's requirements", exc.whole) from exc
        if re.search(r"\bforwarding(?:_name|_count)?:", str(exc)):
            raise Rejected(
                "cannot derive the requested result from these two contracts. "
                "Check the count, retained values, update precondition and unchanged suffix.",
                exc.whole,
            ) from exc
        if "calls_placed:" in str(exc):
            raise Rejected("cannot prove the length check and argument transfer between calls", exc.whole) from exc
        if "setup_entry:" in str(exc) or "before_calls_decoded:" in str(exc):
            raise Rejected("cannot prove the register saves and slice arguments from caller entry", exc.whole) from exc
        raise
    parts = connector.path.parent / "inputs"
    paths = [(prefix, unit.folder) for prefix, unit in inputs]
    n = splice.write(parts, paths, connector.path, base=model[0].path)
    (package / "body.bin").write_bytes(image)
    result = [support]
    for i in range(n):
        path = parts / f"{i:03}.holproof"
        result.append(Proof(path, stamp(path), ""))
    return result
