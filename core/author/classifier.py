from dataclasses import dataclass
import json
import re

from author import lookup_sites, pipeline, retained_code, window
from author.lookup import Lookup
from author.transfer import decoded, sequence
from verify import Rejected


@dataclass(frozen=True)
class LengthCase:
    width: int
    other: int
    key: lookup_sites.Key

    @classmethod
    def parse(cls, page):
        window.parameters(page)
        if len(page.parameters) != 1 or page.result != "usize" or page.requires or len(page.ensures) != 2:
            raise Rejected("use one byte slice, no precondition and one result for each length case")
        name, kind = page.parameters[0]
        if kind != "&[u8]":
            raise Rejected("expected a read-only byte slice")
        cases = {}
        for clause in page.ensures:
            test = re.fullmatch(rf"{re.escape(name)}\s*\.len\(\)\s*(==|!=)\s*([124])\s*==>\s*(.*)", clause.strip(), re.S)
            if not test:
                raise Rejected("state the result when the slice has the required length and when it does not")
            cases[test[1]] = (int(test[2]), test[3])
        if cases.keys() != {"==", "!="} or cases["=="][0] != cases["!="][0]:
            raise Rejected("use complementary conditions on the same length")
        width, match = cases["=="]
        default = re.fullmatch(r"result\s*==\s*(0[xX][a-fA-F0-9_]+|[0-9_]+)", cases["!="][1])
        if not default or not 0 <= (other := int(default[1], 0)) < 65536:
            raise Rejected("use a 16-bit constant for all other lengths")
        key = lookup_sites.parse_key(page.parameters, match, (f"{name}.len() == {width}",))
        if not key or int(key.position, 0) != 0 or key.bits != width * 8:
            raise Rejected("classify the bytes of the complete slice starting at zero")
        return cls(width, other, key)


@dataclass(frozen=True, kw_only=True)
class Classifier(Lookup):
    case: LengthCase

    predicate = "classified_call"
    bindings = (*Lookup.bindings, "length_path", "dispatch_return")
    conclusion = "verified_classifier"

    @classmethod
    def select_function(cls, program, page, name):
        case = LengthCase.parse(page)
        matches = lookup_sites.matching(program, page, name, case.key)
        if len(matches) != 1:
            raise Rejected("expected one lookup on the input slice in the selected function")
        site = window.Site.select(program, page, json.dumps(matches[0]).encode())
        if (site.inputs != (0, None) or site.outputs != (0,) or site.offset != 8
                or len(site.code.data) != site.size + 20):
            raise Rejected("expected a length check, one lookup, and a return on each path")
        chosen = cls(**vars(site), case=case)
        chosen.check_edges()
        return chosen

    def reading(self, text):
        return self.case.key

    @property
    def guard(self):
        return [f"Ext (AddI 1 1 1 31 1 {self.case.width})", f"Bne {self.size + 8}"]

    @property
    def returns(self):
        return ["Ret", f"Movz 0 {self.case.other}", "Ret"]

    def check_edges(self):
        start = 8 + self.size
        offsets = (0, 4, start, start + 4, start + 8)
        expected = (f"a check for length {self.case.width}", "a branch to the length mismatch",
                    "a return after the lookup", f"result {self.case.other} on length mismatch",
                    "a return after the length mismatch")
        for at, term, role in zip(offsets, self.guard + self.returns, expected, strict=True):
            word = int.from_bytes(self.code.data[at:at + 4], "little")
            try:
                if retained_code.decode(word).term == term:
                    continue
            except ValueError:
                pass
            raise Rejected(f"expected {role} at byte {at} of {self.symbol}")

    def edges(self, groups):
        return (decoded("earlier", sequence(self.guard), self.code.data[:8]),
                decoded("later", sequence(self.returns), self.code.data[-12:]))

    def law(self):
        size, n = len(self.code.data), len(self.table.data)
        return rf"""
define classified_call image =
  callable /\
  (?code_bytes table_bytes.
    image = {pipeline.layout((self.code, self.table))} /\
    extent code_bytes = {size} /\ extent table_bytes = {n} /\
    (!R W (r:num -> num) z c p (h:num -> num) nf vf page.
      aligned p ==> p + {self.table.end} < WORD ==>
      loaded code_bytes h p ==> loaded table_bytes h (p + {self.table.offset}) ==>
      untouched W p (p + {size}) ==> permits R (p + {self.table.offset}) {n} ==>
      p + 8 = 4096 * page + {self.residue} ==> (r 30 < p \/ p + {size} <= r 30) ==>
      asked R W r h ==>
      ?t. reaches (within p (p + {size}) (fetch h)) R W (Mach r z c p h nf vf) t /\
          runs R W (Mach r z c p h nf vf) t /\ promises 16 wanted r h t));
"""

    def result(self, head, key, checks):
        from author import classifier_run

        if checks:
            raise Rejected("unexpected input obligations in a length classifier")
        return classifier_run.proof(self, head)
