from dataclasses import dataclass
import re

from verify import Rejected


@dataclass(frozen=True)
class Contract:
    source: bytes
    system: str
    mask: str
    scratch: int
    low: bool

    @classmethod
    def read(cls, path, count):
        source = path.read_bytes()
        text = source.decode()
        request = re.search(
            r"^define request image = conforms(?:_io (\d+ legal reply (?:linux|macos)_answer))? admitted expected image;$",
            text,
            re.M,
        )
        agreed = re.search(r"^define agreed .*? = (.+);$", text, re.M)
        if not request or not agreed:
            raise Rejected("expected a generated ordinary or system reference")
        low = re.search(r"^define bounded .*permits R \(r 31\) (\d+);$", text, re.M)
        if (int(low[1]) if low else 0) != 8 * count:
            raise Rejected("the public reference uses a different number of stack words")
        body = agreed[1]
        scratch = re.search(
            r"^\?rest\. \(!x\. ~byte_in \(DIFF \(r 31\) (\d+)\) \1 x ==> after x = rest x\)", body
        )
        changed = re.search(r"framed (\(.+\)) h (?:after|rest)$", body)
        if changed:
            mask = changed[1]
        elif body.endswith(("(after = h)", "(rest = h)")):
            mask = r"(\x:num. F)"
        else:
            raise Rejected("expected an explicit memory frame on return")
        return cls(source, request[1] or "", mask, int(scratch[1]) if scratch else 0, bool(low))

    @property
    def registers(self):
        return "(lowered u m)" if self.low else "u"

    @property
    def policy(self):
        if self.system:
            result = f"""obeys {self.system} R W (Mach r z c site h nf vf)
         (call_finished keep (expected u m) W r h site resume)"""
        else:
            result = r"""?v y d k a e w. expected u m (Mach v y d resume k a e) /\ framed W h k /\
         call_done keep r (site + 4) v w /\
         runs R W (Mach r z c site h nf vf) (Mach w y d (site + 4) k a e)"""
        return rf"""
define public_writes (r:num -> num) = {self.mask};

define public_call count keep room =
  !R W r b h z c nf vf site entry resume.
    call_transfer count keep room R W r b h z c nf vf site entry resume ==>
    ?u m. runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) /\
      call_sent count keep room r h b (site + 4) resume u m /\
      (!code. request code ==> aligned entry ==> resume < entry ==>
       loaded code h entry ==> entry + extent code < WORD ==>
       untouched W entry (entry + extent code) ==> admitted R W u m ==>
       call_clear (public_writes {self.registers}) b room ==>
       {result});
"""

    def permissions(self):
        if self.mask.startswith(r"(\x. "):
            terms = self.mask[5:-1].split(r" \/ ")
            if not all(term.startswith("byte_in ") and term.endswith(" x") for term in terms):
                raise Rejected("expected a union of writable slices")
            for i, term in enumerate(terms[:-1], 1):
                remaining = r"\x. " + r" \/ ".join(terms[i:])
                yield f'apply transfer_union "{term[:-2]}" "{remaining}" "W"'
                yield "{ apply transfer_permitted; assumption }"
        yield "apply transfer_permitted; assumption"

    def proof(self):
        suffix = "_low" if self.low else ""
        frame = "rest" if self.scratch else "m"
        pure = self.mask == r"(\x:num. F)"
        preserved = "19 <= i ==> ~passing i" if self.system else "16 <= i ==> ~scratch i"
        yield rf"""
theorem transfer_result: !R W r h out y d pc k a e room.
  admitted{suffix} R W r h ==> call_clear (public_writes r) (r 31) room ==>
  expected{suffix} r h (Mach out y d pc k a e) ==>
  pc = r 30 /\ call_back room W (r 31) h out k
proof
  intro; unfold_at h1 [admitted{suffix}_def]
  unfold_at h2 [public_writes_def]
  unfold_at h3 [expected{suffix}_def, promises_def, observed_def, settles_def, agreed_def]
  have fixed "!i. {preserved} ==> out i = r i" {{ assumption }}
  have stack "out 31 = r 31" {{ apply fixed {{ arith }} {{ simp [passing_def, ghost_def, scratch_def] }} }}
  have mem "k = m" {{ assumption }}
  split {{ assumption }}; rewrite [mem]
"""
        if self.scratch:
            yield f'  apply transfer_scratch "{self.scratch}" "r 31" "room" "W" "out" "rest"'
            yield "  { assumption } { assumption }"
        yield f'  {{ apply transfer_region "{self.mask}"'
        yield "    { assumption } { assumption }"
        if pure:
            yield f'    {{ intro; absurd }} {{ have unchanged "{frame} = h" {{ assumption }}; rewrite [unchanged]; apply frame_empty }} }}'
        else:
            yield "    { " + "; ".join(self.permissions()) + " } { assumption } }"
        if self.scratch:
            yield "  { assumption }"
        yield rf"""qed

theorem transfer_resume: !count keep room r h b after resume u m R W out y d pc k a e.
  call_sent count keep room r h b after resume u m ==> admitted R W u m ==>
  call_clear (public_writes {self.registers}) b room ==>
  expected u m (Mach out y d pc k a e) ==>
  pc = resume /\ call_back room W b m out k
proof
  intro; unfold_at h1 [call_sent_def]
"""
        if self.low:
            yield "  unfold_at h2 [admitted_def]; unfold_at h4 [expected_def]"
        simplification = "simp [lowered_def, put_apply, setv_def, splice_def]" if self.low else "assumption"
        yield rf"""  have link "{self.registers} 30 = resume" {{ {simplification} }}
  have stack "{self.registers} 31 = b" {{ {simplification} }}
  have valid "pc = {self.registers} 30 /\ call_back room W ({self.registers} 31) m out k"
  {{ apply transfer_result "R" "W" "{self.registers}" "m" "out" "y" "d" "pc" "k" "a" "e"
    {{ assumption }} {{ rewrite [stack]; assumption }} {{ assumption }} }}
  unfold_at valid [link, stack]; split >> assumption
qed

theorem transfer_public: !count keep room. public_call count keep room
proof
  intro; unfold [public_call_def]; intro
  unfold_at h1 [call_transfer_def]
  have preserved "!code. loaded code h entry ==> untouched W entry (entry + extent code) ==> loaded code m entry"
  {{ assumption }}
  exists "u" "m"; split {{ assumption }}; split {{ assumption }}; intro
  have promised "request code" {{ assumption }}
  unfold_at promised [request_def]
"""
        if self.system:
            parts = " ".join(f'"{word}"' for word in self.system.split())
            yield f'  apply transfer_system "count" "keep" "room" "R" "W" "r" "b" "h" "z" "c" "nf" "vf" "site" "entry" "resume" "u" "m" {parts} "admitted" "expected" "code"'
            yield "    { assumption } { assumption } { assumption } { assumption } { assumption }"
            yield "    { apply preserved >> assumption } { assumption } { assumption } { assumption }"
        else:
            yield "  unfold_at h6 [call_ordinary_def]"
            yield '  apply h6 "code" "admitted" "expected"'
            yield "    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }"
        yield r"""  intro; apply transfer_resume "count" "keep" "room" "r" "h" "b" "site + 4" "resume" "u" "m" "R" "W" "v" "y" "d" "pc" "k" "a" "e" >> assumption
qed
"""
