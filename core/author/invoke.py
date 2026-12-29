import argparse
import contextlib
from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import component
import objects
import offer
from author.transfer import Calls, Frame
from verify import (
    CONTRACT,
    HERE,
    MODEL,
    OUTPUT,
    ROOT,
    InstalledCompiler,
    Prover,
    Rejected,
    Worker,
    basis,
    public,
    sources,
    theory_files,
)


class Adapter(Frame):
    @property
    def direct(self):
        return not self.count and not self.keep

    @property
    def room(self):
        return 0 if self.direct else super().room

    @property
    def length(self):
        return 0 if self.direct else super().length

    def delivery(self):
        yield "split"
        yield "{"
        yield from super().delivery()
        yield "}"
        yield "{ repeat { apply invoke_store { arith } { arith } }; apply invoke_empty; arith }"

    def proof(self):
        if self.direct:
            return ""
        return super().proof("invoke_route", "invoke_close", "\n  { arith }")


def validate(frame, reference):
    if b"define request image = conforms admitted expected image;" not in reference:
        raise Rejected("expected an ordinary scalar function with a pure machine proof")
    stack = re.search(rb"^define bounded .*permits R \(r 31\) (\d+);$", reference, re.M)
    if (int(stack[1]) if stack else 0) != frame.count * 8:
        raise Rejected("the function and the selected call disagree on stack words")


def signature(frame, reference):
    stack = frame.count > 0
    if stack:
        load = """
    simp_at h6 []; simp_at h7 []
    unfold [admitted_def, bounded_def]; conjs
    { assumption } { assumption } { assumption }
    simp [admitted_low_def, lowered_def, put_apply, setv_low, dget_upd, dget_dput, dget_below]
    conjs >> { { apply regs; arith } | assumption | arith }"""
    else:
        load = """
    simp [admitted_def] >> { conjs >> { apply regs; arith } }"""
    if b"= promises 16 agreed " in reference:
        registers = "(lowered u m)" if stack else "u"
        saved = "intro; apply lowered_kept >> assumption" if stack else "simp"
        scalar = f"""apply invoke_promises {{ {saved} }}; intro
    have maxword "WORD = 18446744073709551616" {{ simp [WORD_def] }}
    have first "agreed {registers} m v k" {{ assumption }}
    unfold_at first [agreed_def]; split {{ arith }}; split {{ assumption }}
    intro; have other "agreed {registers} m w g" {{ assumption }}
    unfold_at other [agreed_def]; split {{ close }} {{ assumption }}"""
    else:
        scalar = """repeat { ifcase }; apply invoke_same
    { arith | { diffs; arith } | { simp [WORD_def]; arith } }"""
    expected = "expected_def, expected_low_def" if stack else "expected_def"
    arguments = "\n".join(f'    note arg{i} stack "{i}"; simp_at arg{i} []' for i in range(frame.count))
    return f"""
theorem invoke_signature: invoke_contract {frame.policy} admitted expected
proof
  unfold [invoke_contract_def]; split
  {{ intro
    have fits "8 * {frame.count} <= {frame.room}" {{ arith }}
    use invoke_arguments "{frame.count}" "{"T" if frame.keep else "F"}" "{frame.room}" "R" "W" "r" "b" "h" "after" "resume" "u" "m"
    have regs "!i. i < 8 ==> u i < WORD" {{ assumption }}
    have stack "!i. i < {frame.count} ==> load 8 m (u 31 + 8 * i) < WORD" {{ assumption }}
{arguments}{load} }}
  {{ intro; unfold_at h1 [admitted_def]; rewrite [{expected}]
    {scalar} }}
qed
"""


@dataclass(frozen=True)
class Interval:
    calls: Calls
    image: bytes

    @property
    def finish(self):
        return self.calls.start + len(self.image)

    def parameters(self, site):
        calls = self.calls
        resume = site + 4 if calls.frame.direct else calls.resume
        return f"{calls.frame.policy} {calls.start} {site} {calls.entry} {resume}"

    def policy(self):
        calls = self.calls
        clauses = [
            "definition_ok",
            f"(?prefix code. image = join prefix code /\\ {calls.start} + extent prefix = {calls.entry} /\\ request code)",
            *(f"invoke_at {self.parameters(site)} {self.finish} expected image" for site in calls.sites),
        ]
        return "define invoked image = " + " /\\ ".join(clauses) + ";\n"

    def prefix(self):
        calls = self.calls
        raw = yield from calls.blocks(self.image[: calls.entry - calls.start])
        for site in calls.sites:
            yield f"theorem prefix{site}: invoke_prefix {self.parameters(site)} emitted\nproof"
            if calls.frame.direct:
                yield f"""  unfold [invoke_prefix_def]; split {{ rewrite [emitted_size]; arith }}
  intro; note points transfer_points "p" "h"; cases points
  have back "p + {site + 4} = p + {site} + 4" {{ arith }}
  rewrite [back]; apply invoke_branch "{calls.entry - site}"
  {{ assumption }} {{ assumption }} {{ apply wadd_small >> arith }} {{ apply wadd_small >> arith }}"""
            else:
                yield calls.arrival(site, "invoke_prefix")
            yield "qed\n"
        return raw

    def proof(self, reference, candidate):
        raw = yield from self.prefix()
        yield candidate.decode()
        yield signature(self.calls.frame, reference)
        yield f"""
define joined_call = join ({raw}) body;

theorem checked_call: invoked joined_call
proof
  have same "joined_call = join emitted body" {{ rewrite [joined_call_def, emitted_def] }}
  have code "request body" {{ apply exact_image }}
  unfold [invoked_def]; split {{ apply source_valid }}
  split
  {{ exists "emitted" "body"; split {{ assumption }}; split {{ rewrite [emitted_size]; arith }} {{ assumption }} }}
  unfold_at code [request_def]
  conjs"""
        shift = (self.calls.entry - self.calls.start) // 4
        for site in self.calls.sites:
            yield f"""  {{ apply invoke_site "emitted" "body" "admitted" "{shift}"
    {{ assumption }} {{ arith }} {{ arith }} {{ simp [body_def, extent_def] }}
    {{ apply prefix{site} }} {{ assumption }} {{ apply invoke_signature }} }}"""
        yield "qed\n"


def select(data, symbol, sites, adapter, *, origin=None):
    entry, code = component.extract(data, symbol, True)
    placed = component.match(data, symbol, code)
    calls = Calls(adapter, entry, sites, origin=origin)
    calls.check()
    if adapter.direct and sites[-1] + 4 >= entry:
        raise Rejected("a direct call must return before the public entry")
    size = entry + len(code) - calls.start
    if size >= 1 << 20:
        raise Rejected("the call interval including its body must be under one MiB")
    address = objects.address(data, calls.start)
    if (
        address < calls.start
        or address % 4
        or objects.address(data, entry) != address + entry - calls.start
    ):
        raise Rejected("the caller and entry do not share an aligned code mapping")
    image = objects.held(data, address, size)
    if image != data[calls.start : entry] + code:
        raise Rejected("the caller and entry do not share a continuous code mapping")
    return Interval(calls, image), placed["platform"].removesuffix("-arm64")


def implementation(compiler, files, entry, symbol, interval):
    if entry not in public(files.source):
        raise Rejected(f"expected a public entry '{entry}'")
    selected = files.entry(compiler, entry)
    (result,) = compiler.render(("0",), "entries", selected, OUTPUT, symbol)
    if not result or result[0]:
        raise Rejected(result[1:].decode() or f"cannot select the body of '{symbol}'")
    code = interval.image[interval.calls.entry - interval.calls.start :]
    return compiler.render((*CONTRACT, "candidate.thy"), "prove", code, result[1:], OUTPUT)


def recipe(interval, generated):
    reference, demands, source, candidate = generated
    validate(interval.calls.frame, reference)
    definitions, rules = [], []
    for name in ("transfer", "invoke"):
        text = (HERE / "proof" / (name + ".thy")).read_bytes()
        head, split, tail = text.partition(b"\ntheorem ")
        if not split:
            raise Rejected(f"missing {name} rules")
        definitions.append(head)
        rules.append(split + tail)
    policy = b"\n".join([*definitions, reference, demands, interval.policy().encode()])
    return policy, rules, source, candidate


def prepare(binaries, interval, generated, local=None, submission=None):
    policy, rules, source, candidate = recipe(interval, generated)
    with (
        tempfile.TemporaryDirectory() as folder,
        contextlib.closing(Worker(binaries / "pel-prover", "--worker")) as worker,
    ):
        prover = Prover(worker, Path(folder))
        theories = ROOT / "prover/theories"
        model = basis(prover, theories, MODEL[:3])
        imports = [text for _, parts in theory_files(theories, MODEL[3:]) for text in parts]
        claim, _ = prover.build("policy", model, [*imports, policy])
        if local is not None:
            for part in [*model, claim]:
                shutil.copyfile(part.path, local / part.path.name)
            (local / "predicate").write_bytes(b"invoked\n")
        if submission is None:
            return
        support = [*model, claim]
        common, _ = prover.build("calls", support, rules)
        script = "\n".join(interval.proof(generated[0], candidate)).encode()
        try:
            proof, _ = prover.build("invocation", [*support, common], [source, script], "checked_call")
        except Rejected as error:
            if ": invoke_signature:" in str(error):
                raise Rejected(
                    "could not prove the entry conditions and one scalar result with unchanged memory\n"
                    + str(error)
                ) from None
            raise Rejected(interval.calls.explain(error)) from None
        for index, part in enumerate([common, proof]):
            shutil.copyfile(part.path, submission / f"{index:03}.holproof")
        (submission / "body.bin").write_bytes(interval.image)


def produce(args):
    data = args.program.read_bytes()
    interval, platform = select(data, args.symbol, args.sites, Adapter(args.stack_words, args.save_x15))
    if args.mode == "extract":
        with args.out.open("xb") as output:
            output.write(interval.image)
        return
    files = sources(args.source, platform)
    with tempfile.TemporaryDirectory() as folder:
        compiler = InstalledCompiler(args.bin / "pel-core", Path(folder))
        generated = implementation(compiler, files, args.entry, args.symbol, interval)
    if args.mode == "show":
        sys.stdout.buffer.write(recipe(interval, generated)[0])
        return
    with offer.publish(args.out) as out:
        if args.mode == "claim":
            prepare(args.bin, interval, generated, local=out)
        else:
            prepare(args.bin, interval, generated, submission=out)
        if data != args.program.read_bytes() or files != sources(args.source, platform):
            raise Rejected("the program or source changed while checking the interval")


def main():
    parser = argparse.ArgumentParser(
        description="Check ordinary scalar calls through their return to the caller."
    )
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("show", "claim", "extract", "submit"):
        p = modes.add_parser(mode)
        if mode != "extract":
            p.add_argument("source", type=Path)
            p.add_argument("entry", help="the public program entry in the source")
            p.add_argument("--bin", type=Path, default=ROOT / "target/release")
        p.add_argument("symbol", help="the isolated helper")
        p.add_argument("sites", metavar="CALL", type=int, nargs="+")
        p.add_argument("--program", type=Path, required=True)
        p.add_argument("--stack-words", type=int, default=0)
        p.add_argument("--save-x15", action="store_true")
        if mode != "show":
            p.add_argument("--out", type=Path, required=True)
    try:
        produce(parser.parse_args())
    except (OSError, Rejected, ValueError, objects.Unread) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
