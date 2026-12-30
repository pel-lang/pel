import contextlib
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import struct
import sys
import tempfile

import component
from author import packed_read
from author.retained_code import Proof, decode, pc
from check.submission import request
from composition import invoke
from verify import Compiler, MODEL, OUTPUT, Prover, ROOT, Rejected, Worker, basis, digest

RULES = ROOT / "core/proof"


@dataclass(frozen=True)
class Interval:
    caller: str
    helper: str
    entry: int
    callee: int
    image: bytes
    placement: dict

    @classmethod
    def select(cls, program, caller, helper):
        if caller == helper:
            raise Rejected("the caller and helper must be distinct")
        pos, body = component.extract(program, caller, True)
        other, leaf = component.extract(program, helper, True)
        first = min(pos, other)
        if pos + len(body) != other and other + len(leaf) != pos:
            raise Rejected("the caller and helper must be adjacent in the executable")
        image = program[first:first + len(body) + len(leaf)]
        site = component.match(program, caller, body)
        site["helper"] = component.match(program, helper, leaf)
        site["interval"] = dict(at=first, bytes=len(image))
        selected = cls(caller, helper, pos - first, other - first, image, site)
        selected.require_call()
        return selected

    def propose(self, generated):
        first = decode(struct.unpack_from("<I", self.image, self.entry)[0])
        if first.op != "Subsp":
            raise Rejected("the caller must begin with a stack frame")
        room, = first.args
        text, count = re.subn(rb"(?m)^([ \t]*stack[ \t]+)0$", rb"\g<1>" + str(room).encode(), generated)
        if count != 1:
            raise Rejected("supply a .peli declaration with the caller's stack size using --contract")
        return text

    def require_call(self):
        calls = []
        for i, (op,) in enumerate(struct.iter_unpack("<I", self.image)):
            if op >> 26 == 37:
                off = op & 0x3FFFFFF
                site = 4 * i
                calls.append((site, site + 4 * (off - (off >> 25 << 26))))
        end = self.entry + self.placement["bytes"]
        if len(calls) != 1 or calls[0][1] != self.callee or not self.entry <= calls[0][0] < end:
            raise Rejected(
                f"expected one direct call from '{self.caller}' to '{self.helper}'. "
                f"Try --keep-call {self.helper} on both build and check"
            )

    def replay(self, binaries, profile, package, program, python):
        readers = [[binaries / "pel-accept"]]
        if python:
            readers.append([sys.executable, "-IB", ROOT / "core/check/submission.py"])
        pin = json.loads(invoke([*readers[0], "--identify", profile]))["Claim"]
        selected = request(package)
        first, second = (self.caller, self.helper) if self.entry == 0 else (self.helper, self.caller)
        split = max(self.entry, self.callee)
        expected = dict(Accepted=True, Claim=pin, Predicate="retained",
                        Image=digest(self.image), Bytes=len(self.image), Evidence=selected["Evidence"],
                        Linked=self.placement["sha256"], Platform=self.placement["platform"],
                        FirstSymbol=first, SecondSymbol=second, Split=split)
        if selected["Image"] != expected["Image"]:
            raise Rejected("the submitted interval differs from the selected executable")
        args = ["--verify", profile, pin, package, "--interval", program, first, second, str(split)]
        receipts = []
        for reader in readers:
            receipt = json.loads(invoke([*reader, *args]))
            if any(receipt.get(k) != v for k, v in expected.items()):
                raise Rejected("the receipt does not match the selected claim and interval")
            if receipts and receipt != receipts[0]:
                raise Rejected("the two interval receipts disagree")
            receipts.append(receipt)
        return receipts[0]


def declaration(compiler, source, entry):
    (page,) = compiler.render(("policy.thy",), "page", source, OUTPUT)
    text = page.decode("ascii")
    match = re.search(
        r"^define policy image = callable /\\ viable asked /\\ covered 18 asked (.+) (\d+) image;$",
        text,
        re.M,
    )
    if not match:
        raise Rejected(
            "expected an ordinary declaration that preserves registers from x18"
        )
    if not {
        r"define available = ?r h. asked (\i. T) (\i. T) r h;",
        "define callable = available;",
    }.issubset(text.splitlines()):
        raise Rejected("the declaration has additional callability requirements")
    payload, size = match.groups()
    if payload == r"shown (\r h answer after. T)":
        effect = "shown"
    elif payload == r"(\r h t. T) wanted":
        effect = "promises 18 wanted"
    else:
        raise Rejected("expected an ordinary one or two word return")
    room = int(size)
    if room < 16 or room % 16:
        raise Rejected("declare a positive, 16-byte aligned stack frame")
    law = (
        text
        + rf"""
define direct image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    asked R W r h ==> (!i. i < 31 ==> r i < WORD) ==>
    ?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c {pc(entry)} h nf vf) t /\
        runs R W (Mach r z c {pc(entry)} h nf vf) t /\ {effect} r h t;

define guarded image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf lo g k.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    asked R W r h ==> (!i. i < 31 ==> r i < WORD) ==>
    lo + {room} <= r 31 ==> (!q. lo <= q ==> q + {room} < r 31 ==> ~R q /\ ~W q) ==>
    (!n q. g n q < 256) ==>
    k 0 = Mach r z c {pc(entry)} h nf vf ==> disturbed R W lo g k ==>
    ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
      (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + {room}) /\
      agrees lo (r 31) t (k n) /\ {effect} r h t;

define retained image =
  viable (\R W r h. asked R W r h /\ (!i. i < 31 ==> r i < WORD)) /\
  direct image /\ guarded image;
"""
    )
    return law.encode("ascii"), room, effect


def submission(prover, model, policy, proof, out):
    imports = [*model, policy]
    pieces = []
    rules = ["transfer", "retained", "calm/runs", "retained_stack"]
    if proof.effect == "shown" or any(
        i.op in ("Movw", "Mov", "AddR", "Csel", "Ldst", "Ldsr")
        or (i.op == "Bcond" and i.args[0] in (8, 9))
        for i in proof.inst.values()
    ):
        rules.extend(("foreign", "retained_access"))
    if proof.flips:
        rules.append("packed")
    for rule in rules:
        home = ROOT / "prover/theories" if rule == "packed" else RULES
        part, _ = prover.build(
            rule.replace("/", "_"), imports, [(home / f"{rule}.thy").read_bytes()]
        )
        imports.append(part)
        pieces.append(part)
    if proof.widths:
        source = packed_read.laws(proof.widths, proof.flips)
        part, _ = prover.build("packed_read", imports, [source.encode()])
        imports.append(part)
        pieces.append(part)
    decoding, _ = prover.build("image", imports, [proof.decode().encode()])
    result, _ = prover.build(
        "candidate", [*imports, decoding], [proof.script().encode()], "checked_retained"
    )
    for i, part in enumerate([*model[3:], *pieces, decoding, result]):
        shutil.copyfile(part.path, out / f"{i:03}.holproof")
    (out / "body.bin").write_bytes(proof.data)


def check(binaries, bundle, text, interval, executable, python, *, produce=False):
    chosen = component.declared(text)
    if chosen.name != interval.caller:
        raise Rejected(f"the declaration must name '{interval.caller}'")
    if chosen.macos and interval.placement["platform"] != "macos-arm64":
        raise Rejected("this declaration requires macOS")
    package = bundle / "submission"
    with tempfile.TemporaryDirectory() as tmp:
        store = Path(tmp)
        path = store / "executable"
        path.write_bytes(executable)
        source, room, effect = declaration(Compiler(binaries / "pel-core", store), text, interval.entry)
        profile = store / "claim"
        profile.mkdir()
        with contextlib.closing(Worker(binaries / "pel-prover", "--worker")) as worker:
            prover = Prover(worker, store)
            model = basis(prover, ROOT / "prover/theories", MODEL if produce else MODEL[:3])
            policy, _ = prover.build("policy", model[:3], [source])
            for part in [*model[:3], policy]:
                shutil.copyfile(part.path, profile / part.path.name)
            (profile / "predicate").write_bytes(b"retained\n")
            if produce:
                proof = Proof(interval.image, interval.entry, room, effect, interval.callee)
                package.mkdir()
                submission(prover, model, policy, proof, package)
                (bundle / "contract.peli").write_bytes(text)
                (bundle / "policy.thy").write_bytes(source)
                (bundle / "program").write_bytes(executable)
        receipt = interval.replay(binaries, profile, package, path, python)
    return dict(accepted=True, receipt=receipt, interface=digest(text), python=python,
                program=interval.placement, policy_source=digest(source),
                caller=interval.caller, entry=interval.entry, helper=interval.helper, callee=interval.callee)
