from dataclasses import dataclass
import re
import struct

import component
from author import pipeline, window
from check import linked
from verify import Rejected


@dataclass(frozen=True, kw_only=True)
class Lookup(window.Site):
    code: pipeline.Region
    table: pipeline.Region
    residue: int
    predicate = "classified"
    bindings = ("join_layout", "relocation", "run_span")
    conclusion = "verified_lookup"

    @classmethod
    def select_table(cls, program, page, site, target):
        kinds = tuple(kind for _, kind in page.parameters)
        inputs = kinds == ("usize",) or kinds in (("&[u8]",), ("&[u8]", "usize")) and site.inputs[1] is None
        expected = tuple(i for i in site.outputs if i >= 16)
        if not inputs or page.result != "usize" or len(site.offsets) != 1 or site.guide is not None:
            raise Rejected("use one lookup with a usize key or byte slice and optional position, and a usize result")
        if site.clobbers != expected:
            raise Rejected("only the lookup result may be an extra clobber")
        if not isinstance(target, dict) or target.keys() != {"symbol", "bytes"}:
            raise Rejected("the lookup needs a read-only symbol and byte length")
        name, n = target["symbol"], target["bytes"]
        if not isinstance(name, str) or not linked.valid_symbol(name) or name == site.symbol:
            raise Rejected("select a distinct table symbol")
        if type(n) is not int or not 8 <= n <= 2048 or n & (n - 1):
            raise Rejected("use a table with a power of two bytes from 8 to 2048")
        _, start, _ = linked.locate(program, site.symbol, site.image)
        _, address, pos = linked.data_location(program, name, n)
        if not len(site.image) <= address - start < 2**32:
            raise Rejected("expected read-only data following the selected code within four GiB")
        code = pipeline.Region(site.symbol, "code", 0, site.image)
        table = pipeline.Region("@" + name, "table", address - start, program[pos:pos + n])
        image = code.header + code.data + table.header + table.data
        _, records = linked.check_regions(program, [code.name, table.name], image)
        placement = dict(site.placement, regions=records)
        return cls(**dict(vars(site), image=image, placement=placement), code=code, table=table,
                   residue=(start + site.offset) % 4096)

    def link(self, program):
        return (["--regions", program, self.symbol + "," + self.table.name],
                dict(Regions=self.placement["regions"]))

    def law(self):
        start = self.offset
        size = len(self.code.data)
        n, delta = len(self.table.data), self.table.offset
        args = "r"
        for i, reg in enumerate(self.inputs):
            value = "len1" if reg is None else f"(r {reg})"
            args = f"(UPDATE {args} {i} {value})"
        length = " len1" if None in self.inputs else ""
        out, = self.outputs
        return rf"""
define classified image =
  callable /\
  (?code_bytes table_bytes.
    image = {pipeline.layout((self.code, self.table))} /\
    extent code_bytes = {size} /\ extent table_bytes = {n} /\
    (!R W (r:num -> num) z c p (h:num -> num) nf vf page{length}.
      aligned p ==> p + {self.table.end} < WORD ==>
      loaded code_bytes h p ==> loaded table_bytes h (p + {delta}) ==>
      untouched W p (p + {size}) ==> permits R (p + {delta}) {n} ==>
      p + {start} = 4096 * page + {self.residue} ==> asked R W {args} h ==>
      ?u y g n o. span {out} (p + {start}) (p + {start} + {self.size}) R W r z c h nf vf u y g n o /\
                  wanted {args} h (u {out}) h));
"""

    def statement(self, compiler, text):
        rules, checks = window.typed(compiler, text, 1)
        goal = rules[:rules.index("define policy image = ")]
        parts = [(pipeline.RULES / f"{name}.thy").read_bytes() for name in ("layout", "slice_span")]
        policy = goal.encode() + b"".join(parts) + self.law().encode()

        def submit(prover, model, policy, package):
            return self.produce_lookup(compiler, text, goal, checks, prover, [*model, policy], package)

        return policy, submit

    def reading(self, text):
        from author import lookup_sites

        return lookup_sites.read_key(component.declared(text))

    def edges(self, groups):
        data = self.code.data
        return (window.padding("earlier", data[:self.offset], groups),
                window.padding("later", data[self.offset + self.size:], groups))

    def result(self, head, key, checks):
        from author import lookup_run

        return lookup_run.conclude(self, head, key, checks)

    def produce_lookup(self, compiler, text, goal, checks, prover, imports, package):
        from author import lookup_run, lookup_sites, table_cells, table_law, window_piece

        name, items, default = dictionary(goal)
        data = self.table.data
        code = self.code.data[self.offset:self.offset + self.size]
        output, = self.outputs
        steps = []
        head = 0
        if len(self.inputs) > 1:
            read = self.reading(text)
            if read is None or len(code) <= read.size:
                raise Rejected("expected a lookup on a little-endian byte, halfword or word")
            head = read.size
            key = code[head - 4] & 31
            if key >= 16:
                raise Rejected("expected a temporary key register")
            steps.extend(window_piece.derive(compiler, prover, imports, "head_", code[:head],
                                             self.inputs, key, read.declaration()))
        else:
            key, = self.inputs
        block = code[head + 8:]
        distance = self.table.offset - self.offset - head
        address = Address.select(code[head:head + 8], distance, (self.residue + head) % 4096)
        factor, shift = lookup_sites.index(block, key, address.dest, len(data))
        arithmetic = operation(len(data) // 8, factor, shift, default)
        law = table_law.laws(name, items, default, data, factor, 1 << shift)
        steps.extend(window_piece.derive(compiler, prover, [*imports, *steps], "slot_", block,
                                         (key, address.dest, None), output, arithmetic, clobbers=self.clobbers))
        facts = table_cells.laws(data)
        cells, _ = prover.build("dictionary", [*imports, *steps], [facts.encode(), law.encode()])
        helpers = [(pipeline.RULES / f"{part}.thy").read_bytes() for part in self.bindings]
        script = lookup_run.proof(self, name, checks, head, key, address)
        result, _ = prover.build("lookup", [*imports, *steps, cells], [*helpers, script.encode()], self.conclusion)
        (package / "body.bin").write_bytes(self.image)
        return (*steps, cells, result)


@dataclass(frozen=True)
class Address:
    dest: int
    offset: int
    low: int | None

    @classmethod
    def select(cls, pair, distance, residue):
        if len(pair) != 8:
            raise Rejected("the lookup must include its address calculation")
        first, second = struct.unpack("<II", pair)
        dest = second & 31
        if dest >= 16:
            raise Rejected("expected a temporary table register in x0 to x15")
        if first == 0xd503201f:
            return cls(dest, distance - 4, None)
        low = (residue + distance) % 4096
        return cls(dest, residue + distance - low, low)

    @property
    def instructions(self):
        if self.low is None:
            return "Branch 4", f"Adr {self.dest} {self.offset}"
        return f"Ext (Pcrel 1 {self.dest} {self.offset})", f"Addi {self.dest} {self.dest} {self.low}"

    def derive(self, at, residue):
        arguments = f'"{at}" "R" "W" "r" "z" "c" "h" "nf" "vf" "{self.dest}" "{self.offset}"'
        if self.low is None:
            return f'apply relocate_adr {arguments} >> {{ assumption | arith | apply wadd_small >> arith }}'
        k = f"(page + {residue // 4096})"
        return rf"""apply relocate_adrp {arguments} "{self.low}"
    {{ assumption }} {{ assumption }} {{ arith }} {{ arith }}
    have projected "WADD (WADD (DIFF ({at}) (MOD ({at}) 4096)) {self.offset}) {self.low} = WADD (4096 * {k}) ({self.offset} + {self.low})"
      {{ apply relocate_page "{at}" "{k}" "{residue % 4096}" >> arith }}
    rewrite [projected]; apply wadd_small >> arith"""


def dictionary(goal):
    match = re.match(r"define spec_([a-zA-Z_][a-zA-Z_0-9]*) \(a0:num\) = (.+);\n", goal)
    if not match:
        raise Rejected("expected a unary spec fn with a sequence of constant keys")
    name, value = match.groups()
    items = []
    while case := re.match(r"\(if \(a0 = (\d+)\) then (\d+) else ", value):
        items.append(tuple(map(int, case.groups())))
        value = value[case.end():]
    other = re.fullmatch(r"(\d+)" + r"\)" * len(items), value)
    if not 1 <= len(items) <= 256 or not other or f"(answer = (spec_{name} " not in goal:
        raise Rejected("expected a result defined by the key comparisons and one default value")
    return name, tuple(items), int(other[1])


def operation(count, factor, shift, default):
    index = "key" if factor == 1 else f"(key * {factor})"
    if shift:
        index = f"({index} >> {shift})"
    slot = f"table[{index} & {count - 1}]"
    return f"""fn lookup(key: usize, table: &[u64]) -> usize
    stack 0
    requires key <= 0xffffffff, table.len() == {count}
    ensures ({slot} & 0xffffffff) == key ==> result == {slot} >> 32,
            ({slot} & 0xffffffff) != key ==> result == {default};
""".encode()
