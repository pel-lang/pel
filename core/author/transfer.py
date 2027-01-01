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
from author.returning import Contract
from verify import MODEL, ROOT, Prover, Rejected, Worker, basis, execution_files, theory_files

CORE = Path(__file__).resolve().parents[1]


def sequence(instructions):
    code = "Nil"
    for insn in reversed(instructions):
        code = f"Cons ({insn}) ({code})"
    return code


def advance(pc, length):
    return pc + " + 4" * (length // 4)


@dataclass(frozen=True)
class Frame:
    count: int
    keep: bool

    @property
    def room(self):
        return 16 * ((self.count + 2 + int(self.keep)) // 2)

    @property
    def policy(self):
        return f"{self.count} {'T' if self.keep else 'F'} {self.room}"

    @property
    def saves(self):
        yield 30, 8 * self.count, "site + 4"
        if self.keep:
            yield 15, 8 * self.count + 8, "r 15"
        for i in range(self.count):
            yield (8 + i if i < 4 else 15), 8 * i, f"outgoing_word r {i}"

    @property
    def entry(self):
        yield f"Subsp {self.room}"
        for register, offset, _ in self.saves:
            if register == 15 and offset < self.count * 8:
                yield f"Vector (Vfmovx 15 {offset // 8 - 4})"
            yield f"Strx {register} {offset}"
        yield f"Ext (Bl {20 if self.keep else 16})"

    @property
    def back(self):
        if self.keep:
            yield f"Ldrx 15 {self.count * 8 + 8}"
        yield f"Ldrx 30 {self.count * 8}"
        yield f"Addsp {self.room}"
        yield "Ret"

    @property
    def resume(self):
        return 4 * len(list(self.entry))

    @property
    def length(self):
        return self.resume + 4 * len(list(self.back))

    @property
    def program(self):
        return sequence([*self.entry, *self.back])

    def read(self, offset):
        proof = []
        for _, at, _ in reversed(list(self.saves)):
            if at == offset:
                proof.append("apply packed_roundtrip; rewrite [octet_limit_word]")
                if at < self.count * 8:
                    proof.append("apply words; arith")
                else:
                    proof.append("assumption")
                break
            side = "left" if at < offset else "right"
            proof.append(f"apply transfer_older {{ {side}; arith }}")
        return "; ".join(proof)

    def argument_proofs(self):
        for i in range(self.count):
            yield f'cases "i = {i}"'
            yield f'{{ have ix "i = {i}" {{ assumption }}; rewrite [ix]; {self.read(i * 8)} }}'
        yield "arith"

    def prologue(self):
        yield "unfold_at h2 [call_ready_def]"
        yield f'have words "!i. i < {self.count} ==> outgoing_word r i < WORD" {{ assumption }}'
        yield 'apply transfer_call "d" "site + 4" "front" { assumption } { apply wadd_small >> arith } { assumption }'
        yield f'apply transfer_lower "{self.room}" "b" "front + 4" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [put_apply]; assumption }} {{ assumption }}'
        registers = "UPDATE (UPDATE r 30 (site + 4)) 31 b"
        memory = "h"
        pc = "front + 4"
        for register, offset, value in self.saves:
            if register == 15 and offset < self.count * 8:
                pc += " + 4"
                yield f'apply transfer_spill "{offset // 8 - 4}" "{value}" "{pc}" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [outgoing_word_def, dget_upd] }}'
                registers = f"UPDATE ({registers}) 15 ({value})"
            pc += " + 4"
            yield f'apply transfer_push "{register}" "{offset}" "b" "{self.room}" "{value}" "{pc}" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [put_apply] }} {{ simp [put_apply, outgoing_word_def] }} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }}'
            memory = f"store 8 ({memory}) (b + {offset}) ({value})"
        yield f'apply transfer_call "{20 if self.keep else 16}" "front + {self.resume}" "front + {self.length}" {{ assumption }} {{ apply wadd_small >> arith }} {{ apply wadd_small >> arith }}'
        yield f'apply leave; exists "UPDATE ({registers}) 30 (front + {self.resume})" "{memory}"'
        yield "split { simp }"
        yield from self.delivery()

    def delivery(self):
        yield "unfold [call_sent_def]; conjs"
        yield "{ simp [put_apply] }"
        yield "{ simp [put_apply] }"
        yield "{ intro; simp [put_apply] }"
        yield "{ intro; " + " ".join(self.argument_proofs()) + " }"
        yield "{ " + self.read(8 * self.count) + " }"
        if self.keep:
            yield "{ intro; " + self.read(8 * self.count + 8) + " }"
        else:
            yield "{ simp }"
        yield "{ " + frame_stores(len(list(self.saves))) + " }"
        yield "{ simp [put_apply] }"

    def epilogue(self):
        yield "intro"
        yield f'have saved "load 8 k (b + 8 * {self.count}) = site + 4 /\\ ({"T" if self.keep else "F"} ==> load 8 k (b + (8 * {self.count} + 8)) = r 15)"'
        yield f'{{ apply transfer_saved "{self.count}" "{"T" if self.keep else "F"}" "{self.room}" "W" "r" "b" "site + 4" "front + {self.resume}" "h" "u" "m" "v" >> {{ assumption | arith | {{ intro; arith }} | simp }} }}'
        yield "simp_at saved []"
        yield "unfold_at h2 [call_ready_def]"
        yield f'have returned "call_back {self.room} W b m v k" {{ assumption }}'
        yield "simp_at returned [call_back_def]; rewrite [back]"
        pc = advance("front", self.resume)
        registers = "v"
        if self.keep:
            pc += " + 4"
            yield f'apply transfer_pull "15" "{8 * self.count + 8}" "b" "{self.room}" "r 15" "{pc}" {{ assumption }} {{ apply wadd_small >> arith }} {{ assumption }} {{ simp }} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }}'
            registers = "UPDATE v 15 (r 15)"
        pc += " + 4"
        yield f'apply transfer_pull "30" "{8 * self.count}" "b" "{self.room}" "site + 4" "{pc}" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [put_apply] }} {{ simp }} {{ assumption }} {{ assumption }} {{ arith }} {{ assumption }}'
        registers = f"UPDATE ({registers}) 30 (site + 4)"
        pc += " + 4"
        yield f'apply transfer_raise "{self.room}" "b" "{pc}" {{ assumption }} {{ apply wadd_small >> arith }} {{ simp [put_apply] }} {{ assumption }}'
        registers = f"UPDATE ({registers}) 31 (b + {self.room})"
        yield 'apply transfer_return "site + 4" { assumption } { simp [put_apply] }'
        yield f'exists "{registers}"; split {{ simp }}; unfold [call_done_def]; conjs'
        yield "{ simp [put_apply] } { simp [put_apply] } { simp [put_apply] } { intro; simp [put_apply] }"

    def proof(self, result="call_transfer", close="transfer_close", final=""):
        before = "\n    ".join(self.prologue())
        after = "\n    ".join(self.epilogue())
        return f"""
theorem through_frame: !lo hi R W r b h z c nf vf site front d.
  untouched W lo hi ==> call_ready {self.count} {self.room} R W r b ==>
  within lo hi (fetch h) site = Ext (Bl d) ==> WADD site d = front ==>
  site + 4 < WORD ==> installed ({self.program}) (within lo hi (fetch h)) front ==>
  front + {self.length} < WORD ==>
  {result} {self.policy} R W r b h z c nf vf site (front + {self.length}) (front + {self.resume})
proof
  intro; unfold_at h6 [installed_def]
  have back "front + {self.resume} = {advance("front", self.resume)}" {{ arith }}
  apply {close} "lo" "hi" {{ assumption }} {{ assumption }}
  {{ {before} }}
  {{ {after} }}{final}
qed
"""


def frame_stores(count):
    if count == 0:
        return "apply frame_empty"
    return "apply transfer_store { " + frame_stores(count - 1) + " } { arith }"


def chain(names):
    value = names[-1]
    for name in reversed(names[:-1]):
        value = f"join {name} ({value})"
    return value


def byte_term(data):
    return "".join(f"Byte {b} (" for b in data) + "End" + ")" * len(data)


def literal(name, data):
    value = byte_term(data)
    return f"""
define {name} = {value};

theorem {name}_size: extent {name} = {len(data)}
proof simp [{name}_def, extent_def] qed
"""


def fragments(parts, groups):
    return chain([f"({chain(groups[p])})" if p in groups else p for p in parts])


def interval(name, parts, n, groups=None):
    groups = groups or {}
    definitions = ", ".join(f"{p}_def" for p in [name, *groups])
    sizes = ", ".join(f"{p}_size" for p in parts)
    return f"""
define {name} = {fragments(parts, groups)};

theorem {name}_parts: {name} = {chain(parts)}
proof rewrite [{definitions}] qed

theorem {name}_size: extent {name} = {n}
proof simp [{name}_parts, grouped_size, {sizes}] qed
"""


def gap(name, data, groups):
    parts = []
    for start in range(0, len(data), 128):
        part = f"{name}_{start}"
        parts.append(part)
        yield literal(part, data[start : start + 128])
    groups[name] = parts
    yield interval(name, parts, len(data))


def decoded(name, program, data):
    return (
        literal(name, data)
        + f"""
theorem {name}_decoded: !h p.
  aligned p /\\ loaded {name} h p ==> installed ({program}) (fetch h) p
proof
  unfold [{name}_def]
  repeat {{ apply load_word {{ compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] }} }}
  intro; apply load_nil >> assumption
qed
"""
    )


@dataclass(frozen=True)
class Calls:
    frame: Frame
    entry: int
    sites: list[int]
    contract: Contract | None = None
    origin: int | None = None

    @property
    def start(self):
        return self.sites[0] if self.origin is None else self.origin

    @property
    def front(self):
        return self.entry - self.frame.length

    @property
    def resume(self):
        return self.front + self.frame.resume

    def check(self):
        if not self.sites:
            raise Rejected("select at least one internal call")
        if not 0 <= self.frame.count <= 12:
            raise Rejected("expected at most twelve stack arguments")
        if self.frame.length and not self.frame.keep and not 1 <= self.frame.count <= 4:
            raise Rejected("a frame without x15 needs one to four stack arguments")
        if not 0 <= self.start <= self.sites[0] or any(k % 4 for k in [self.start, *self.sites, self.entry]):
            raise Rejected("expected nonnegative instruction-aligned byte offsets")
        if self.sites != sorted(set(self.sites)) or self.sites[-1] >= self.front:
            raise Rejected("select ordered calls preceding the adapter")
        if self.entry - self.start >= 1 << 20 or self.entry >= 1 << 64:
            raise Rejected("the selected interval exceeds the supported image size")

    def explain(self, error):
        failed = re.search(r": piece(\d+)_decoded:", str(error))
        if not failed:
            return str(error)
        index = int(failed[1])
        if index < len(self.sites):
            expected = f"a direct BL at byte {self.sites[index]} to byte {self.front}"
        else:
            saved = "with" if self.frame.keep else "without"
            expected = (
                f"the {self.frame.room}-byte frame at byte {self.front} for {self.frame.count} stack words, "
                f"{saved} saved x15 and a public call to byte {self.entry}"
            )
        return f"could not prove {expected}\n{error}"

    def policy(self):
        clauses = [
            f"transfer_at {self.frame.policy} {self.start} {site} {self.entry} {self.resume} image"
            for site in self.sites
        ]
        if self.contract:
            clauses.append(f"public_call {self.frame.policy}")
        return "define isolated_calls image = " + " /\\ ".join(clauses) + ";\n"

    def blocks(self, image):
        if len(image) != self.entry - self.start:
            raise Rejected("the image must run from the first selected call up to the named entry")
        parts = {}
        checks = {}
        groups = {}
        yield self.frame.proof()
        end = self.start
        points = self.sites + ([self.front] if self.frame.length else [])
        for i, at in enumerate(points):
            if end < at:
                parts[end] = f"gap{i}"
                yield from gap(parts[end], image[end - self.start : at - self.start], groups)
            if at == self.front:
                program = self.frame.program
                end = self.entry
                checks[at] = f"installed ({program}) (fetch h) (p + {at})"
            else:
                op = f"Ext (Bl {self.front - at})"
                program = sequence([op])
                end = at + 4
                checks[at] = f"fetch h (p + {at}) = {op}"
            parts[at] = f"piece{i}"
            yield decoded(parts[at], program, image[at - self.start : end - self.start])
        if end < self.entry:
            parts[end] = "trailing"
            yield from gap("trailing", image[end - self.start :], groups)
        names = list(parts.values())
        yield interval("emitted", names, len(image), groups)
        goal = " /\\ ".join(checks.values())
        yield f"""
theorem transfer_points: !p h.
  aligned (p + {self.start}) ==> loaded emitted h (p + {self.start}) ==>
  {goal}
proof
  intro; unfold_at h2 [emitted_parts]
"""
        offsets = list(parts)
        for j, at in enumerate(offsets[:-1]):
            name = parts[at]
            rest = chain(names[j + 1 :])
            nxt = offsets[j + 1]
            yield f"""  have split{j} "loaded {name} h (p + {at}) /\\ loaded ({rest}) h (p + {nxt})"
  {{ apply transfer_split {{ assumption }} {{ rewrite [{name}_size]; arith }} }}
  cases split{j}
"""
        yield "  conjs"
        for at in checks:
            yield "  {"
            clause = f'{parts[at]}_decoded "h" "p + {at}"'
            if at != self.front:
                yield f'    have step "installed ({sequence([f"Ext (Bl {self.front - at})"])}) (fetch h) (p + {at})"'
                yield "    {"
            yield f"    apply {clause}"
            yield f'    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {(at - self.start) // 4}"; arith }}'
            yield "    { assumption }"
            if at != self.front:
                yield "    }; unfold_at step [installed_def]; assumption"
            yield "  }"
        yield "qed\n"
        return fragments(names, groups)

    def arrival(self, site, predicate):
        return f"""  {{ unfold [{predicate}_def]; split {{ rewrite [emitted_size]; arith }}
    intro; note points transfer_points "p" "h"; cases points
    have target "p + {self.entry} = p + {self.front} + {self.frame.length}" {{ arith }}
    have ret "p + {self.resume} = p + {self.front} + {self.frame.resume}" {{ arith }}
    rewrite [target, ret]
    apply through_frame "p + {self.start}" "p + {self.entry}" "R" "W" "r" "b" "h" "z" "c" "nf" "vf" "p + {site}" "p + {self.front}" "{self.front - site}"
    {{ assumption }} {{ assumption }}
    {{ apply transfer_cut >> {{ assumption | arith }} }}
    {{ apply wadd_small >> arith }} {{ arith }}
    {{ apply installed_within {{ assumption }} {{ arith }} {{ unfold [size_def]; arith }} }}
    {{ arith }} }}"""

    def script(self, image):
        yield from self.blocks(image)
        yield "theorem transferred: isolated_calls emitted\nproof\n  unfold [isolated_calls_def]; conjs"
        for site in self.sites:
            yield self.arrival(site, "transfer_at")
        if self.contract:
            yield "  { apply transfer_public }"
        yield "qed\n"


def extract(program, symbol, body, calls):
    file = program.read_bytes()
    code = body.read_bytes()
    placed = component.match(file, symbol, code)
    if placed["at"] != calls.entry:
        raise Rejected("the selected public entry is at another offset")
    start = calls.start
    size = calls.entry - start
    where = objects.address(file, calls.entry)
    if where < calls.entry or where % 4:
        raise Rejected("the public entry needs an aligned load address")
    image = objects.held(file, where - size, size + len(code))
    if image != file[start : calls.entry] + code or objects.address(file, start) != where - size:
        raise Rejected("the caller and entry do not share a continuous code mapping")
    return image[:size]


def policy(calls):
    source = (CORE / "proof/transfer.thy").read_bytes()
    definitions, split, proofs = source.partition(b"\ntheorem ")
    if not split:
        raise Rejected("missing transfer rules")
    if calls.contract:
        definitions = calls.contract.source + b"\n" + definitions + calls.contract.policy.encode()
        proofs += "\n".join(calls.contract.proof()).encode()
    return definitions + b"\n" + calls.policy().encode(), split + proofs


def produce(args):
    contract = Contract.read(args.reference, args.stack_words) if args.reference else None
    if args.mode == "claim" and bool(args.reference_id) != bool(contract):
        raise Rejected("select --reference and the prior receipt's --reference-id together")
    calls = Calls(Frame(args.stack_words, args.save_x15), args.entry, args.sites, contract)
    calls.check()
    claim, rules = policy(calls)
    if args.mode == "show":
        sys.stdout.buffer.write(claim)
        return
    if args.mode == "extract":
        image = extract(args.program, args.symbol, args.body, calls)
        with args.out.open("xb") as target:
            target.write(image)
        return
    if args.mode == "submit":
        image = args.image.read_bytes()
        script = "\n".join(calls.script(image)).encode()
    with (
        offer.publish(args.out) as out,
        tempfile.TemporaryDirectory() as tmp,
        contextlib.closing(Worker(args.bin / "pel-prover", "--worker")) as worker,
    ):
        prover = Prover(worker, Path(tmp))
        theories = ROOT / "prover/theories"
        model = basis(prover, theories, MODEL)
        imports = []
        if contract:
            extra = execution_files(contract.source)
            if args.mode == "claim":
                reference, _ = prover.build("reference", model, [*extra, contract.source])
                if reference.sha != args.reference_id:
                    raise Rejected("the reference differs from the previously checked contract")
            model = model[:3]
            imports = [text for _, parts in theory_files(theories, MODEL[3:]) for text in parts]
            imports.extend(extra)
        local, _ = prover.build("policy", model[:3], [*imports, claim])
        if args.mode == "claim":
            for part in [*model[:3], local]:
                shutil.copyfile(part.path, out / part.path.name)
            (out / "predicate").write_text("isolated_calls\n", encoding="ascii")
            return
        support = [*model, local]
        common, _ = prover.build("transfer", support, [rules])
        try:
            proof, _ = prover.build("isolation", [*support, common], [script], "transferred")
        except Rejected as error:
            raise Rejected(calls.explain(error)) from None
        for i, part in enumerate([*model[3:], common, proof]):
            shutil.copyfile(part.path, out / f"{i:03}.holproof")
        (out / "body.bin").write_bytes(image)


def main():
    parser = argparse.ArgumentParser(description="Check calls to a separately placed public Pel function.")
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("show", "claim", "extract", "submit"):
        p = modes.add_parser(mode)
        p.add_argument("--reference", type=Path, help="the recipient-selected public reference.thy")
        p.add_argument("--entry", type=int, required=True, help="public entry byte offset in the file")
        p.add_argument("--stack-words", type=int, default=0, help="argument words beyond the first eight")
        p.add_argument("--save-x15", action="store_true", help="the adapter saves x15 across the call")
        p.add_argument(
            "sites", metavar="CALL", type=int, nargs="+", help="ordered byte offsets of internal calls"
        )
        if mode != "show":
            p.add_argument("--out", type=Path, required=True)
        if mode in ("claim", "submit"):
            p.add_argument("--bin", type=Path, default=ROOT / "target/release")
        if mode == "claim":
            p.add_argument("--reference-id", help="Reference from your independent public proof receipt")
        if mode == "extract":
            p.add_argument("--program", type=Path, required=True)
            p.add_argument("--symbol", required=True)
            p.add_argument(
                "--body", type=Path, required=True, help="the independently selected public body"
            )
        if mode == "submit":
            p.add_argument(
                "--image", type=Path, required=True, help="bytes from the first call up to the public entry"
            )
    try:
        produce(parser.parse_args())
    except (OSError, Rejected, ValueError, objects.Unread) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
