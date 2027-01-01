from author import span
from author.transfer import byte_term, chain, decoded, fragments, interval, sequence


def proof(site, name, checks, head, key, address):
    raw = site.code.data
    output, = site.outputs
    start = site.offset
    boundary = start + head
    length = site.size - head - 8
    groups = {}
    names = ["earlier"]
    if head:
        names.append("head_active_span")
    names.extend(("address_pair", "slot_active_span", "later"))
    prelude, tail = site.edges(groups)
    pair = decoded("address_pair", sequence(address.instructions), raw[boundary:boundary + 8])
    body = interval("lookup_body", names, len(raw), groups)
    combined = f"join ({byte_term(site.code.header)}) (join ({fragments(names, groups)}) " \
               f"(join ({byte_term(site.table.header)}) table_payload))"
    scripts = [prelude, pair, tail, body, f"define combined = {combined};\n"]
    scripts.append(placement(names, start, head))
    if head:
        scripts.append(span.execution("head_", head, 1, key, checked=bool(checks), except_register=output))
    scripts.append(span.execution("slot_", length, 2, output))
    scripts.append(resolve(site, address, boundary))
    scripts.append(classify(site, name, length, boundary, key, address.dest))
    scripts.append(site.result(head, key, checks))
    return "".join(scripts)


def placement(names, start, head):
    facts = []
    lines = []
    prior = "p"
    known = []
    for i, part in enumerate(names[:-1]):
        lines.append(f'  use grouped_load "{part}" "{chain(names[i + 1:])}" "h" "{prior}"')
        if i:
            known.append(names[i - 1] + "_size")
            position = [start] if i == 1 else [start + head] if part == "address_pair" else [start + head, 8]
            place = "p + " + " + ".join(map(str, position))
            facts.append(f"loaded {part} h ({place})")
            lines.append(f'  have at{i} "{facts[-1]}"')
            lines.append(f'    {{ have item "loaded {part} h ({prior})" {{ assumption }}')
            lines.append(f'      simp_at item [add_assoc, {", ".join(known)}]; simp [add_assoc] }}')
        prior += " + extent " + part
    goal = " /\\\n  ".join(facts)
    return f"""
theorem components: !p h. loaded lookup_body h p ==>
  {goal}
proof
  intro; unfold_at h1 [lookup_body_parts]
{chr(10).join(lines)}
  conjs >> assumption
qed
"""


def resolve(site, address, start):
    at = f"p + {start}"
    entry = f"{at} + 8"
    u = f"(UPDATE r {address.dest} (p + {site.table.offset}))"
    seq = sequence(address.instructions)
    output, = site.outputs
    return rf"""
theorem lookup_address: !p R W (r:num -> num) z c (h:num -> num) nf vf page.
  aligned p ==> p + {site.table.end} < WORD ==>
  p + {site.offset} = 4096 * page + {site.residue} ==> loaded address_pair h ({at}) ==>
  span {output} ({at}) ({entry}) R W r z c h nf vf {u} z c nf vf
proof
  intro
  have fetches "installed ({seq}) (fetch h) ({at})"
  {{ apply address_pair_decoded
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {start // 4}"; arith }}
    {{ assumption }} }}
  unfold_at fetches [installed_def]
  have both "reaches (within ({at}) ({entry}) (fetch h)) R W (Mach r z c ({at}) h nf vf) (Mach {u} z c ({entry}) h nf vf) /\ runs R W (Mach r z c ({at}) h nf vf) (Mach {u} z c ({entry}) h nf vf)"
  {{ {address.derive(at, site.residue + start - site.offset)} }}
  cases both; unfold [span_def]; conjs {{ assumption }} {{ assumption }}
  intro; simp [UPDATE_def] >> {{ ifs >> {{ arith | simp }} }}
qed
"""


def classify(site, name, length, start, key, dest):
    out, = site.outputs
    n, delta = len(site.table.data), site.table.offset
    rows = n // 8
    at = f"p + {start}"
    entry = f"{at} + 8"
    u = f"(UPDATE r {dest} (p + {delta}))"
    return rf"""
theorem lookup_unscaled: !a. a * 1 = a
proof intro; arith qed

theorem lookup_direct: !a. DIV a 1 = a
proof intro; apply arith_div "a" "1" "a" "0" >> arith qed

theorem lookup_result: !p R W (r:num -> num) z c (h:num -> num) nf vf page.
  aligned p ==> p + {site.table.end} < WORD ==>
  p + {site.offset} = 4096 * page + {site.residue} ==>
  loaded address_pair h ({at}) ==> loaded slot_active_span h ({entry}) ==>
  loaded table_payload h (p + {delta}) ==>
  untouched W p (p + {len(site.code.data)}) ==> permits R (p + {delta}) {n} ==>
  r {key} <= 4294967295 ==> r 30 < WORD ==>
  ?v y g m f. span {out} ({at}) (p + {site.offset} + {site.size}) R W r z c h nf vf v y g m f /\
              v {out} <= 18446744073709551615 /\ v {out} = spec_{name} (r {key})
proof
  intro
  have readable "ordinary (p + {delta}) {n} h" {{ apply table_payload_ordinary {{ assumption }} {{ arith }} }}
  have bound "r {key} < WORD" {{ unfold [WORD_def]; arith }}
  have pre "slot_admitted R W (slot_input_registers {u} {rows}) h"
    {{ simp [slot_admitted_def, slot_input_registers_def, UPDATE_def] >> {{ conjs >> assumption }} }}
  have begin "aligned ({entry})"
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {start // 4 + 2}"; arith }}
  have room "{entry} + {length} < WORD" {{ arith }}
  have protected "untouched W ({entry}) ({entry} + {length})"
    {{ unfold [untouched_def]; intro; unfold_at h7 [untouched_def]; apply h7 "q" >> {{ arith | assumption }} }}
  use lookup_address "p" "R" "W" "r" "z" "c" "h" "nf" "vf" "page"
  use slot_execute_span "{entry}" "R" "W" "{u}" "z" "c" "h" "nf" "vf" "{rows}"
  exists "u" "y" "g" "n" "o"; split
  {{ have last "p + {site.offset} + {site.size} = {entry} + {length}" {{ arith }}
    rewrite [last]; apply span_then "{entry}" "{u}" "z" "c" "nf" "vf" >> {{ assumption | arith }} }}
  simp_at h13 [slot_agreed_def, slot_input_registers_def, UPDATE_def]; cases h13
  split {{ assumption }}
  apply table_meaning "h" "p + {delta}" >> {{ assumption | rewrite [lookup_unscaled, lookup_direct]; assumption }}
qed
"""


def callable_proof(head, checks):
    if not head:
        return r"""unfold [callable_def, available_def]; exists "\i. 0" "\i. 0"
    simp [asked_def, WORD_def]"""
    pairing = ["callable", "available", "admitted"]
    pairing.extend(f"obligation_input_{i}" for i in range(checks))
    rules = ", ".join(x for term in pairing for x in (term.replace("admitted", "asked") + "_def", "head_" + term + "_def"))
    witness = ("note proof head_checked_slice; unfold_at proof [head_sliced_def]; assumption"
               if checks else "simp [head_callable_def, head_inhabited]")
    return rf"""have same "callable = head_callable" {{ rewrite [{rules}] }}
    rewrite [same]; {witness}"""


def conclude(site, head, key, checks):
    out, = site.outputs
    opening = rf"""
theorem verified_lookup: classified combined
proof
  unfold [classified_def]; split
  {{ {callable_proof(head, checks)} }}
  exists "lookup_body" "table_payload"; conjs
  {{ rewrite [combined_def, lookup_body_def, chain_join] }}
  {{ apply lookup_body_size }}
  {{ apply table_payload_size }}
  intro
  use components "p" "h"
"""
    if not head:
        return opening + rf"""  simp_at h8 [asked_def, UPDATE_def]; cases h8
  have limit "r {key} <= 4294967295" {{ arith }}
  use lookup_result "p" "R" "W" "r" "z" "c" "h" "nf" "vf" "page"
  exists "v" "y" "g" "m" "f"; split {{ assumption }}
  unfold [wanted_def]; split {{ assumption }}; simp [UPDATE_def]
qed
"""
    return opening + read_and_classify(site, head) + r"""
  unfold [wanted_def]; split { assumption }; simp [UPDATE_def, h18, h15]
qed
"""


def read_and_classify(site, head, *, guarded=False):
    length = "(r 1)" if guarded else "len1"
    inputs = "matching_length_def, asked_def" if guarded else "asked_def"
    if guarded:
        prepare = f"simp [head_admitted_def, head_input_registers_def, UPDATE_def]; unfold_at h8 [{inputs}]; conjs >> assumption"
    else:
        prepare = "unfold_at h8 [asked_def]; unfold [head_admitted_def, head_input_registers_def]; conjs >> assumption"
    start = site.offset
    at = f"p + {start}"
    ready = f"p + {start + head}"
    return rf"""  have begin "aligned ({at})"
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {start // 4}"; arith }}
  have room "{at} + {head} < WORD" {{ arith }}
  have protected "untouched W ({at}) ({at} + {head})"
    {{ unfold [untouched_def]; intro; unfold_at h5 [untouched_def]; apply h5 "q" >> {{ arith | assumption }} }}
  have pre "head_admitted R W (head_input_registers r {length}) h"
    {{ {prepare} }}
  use head_execute_span "{at}" "R" "W" "r" "z" "c" "h" "nf" "vf" "{length}"
  have ra "u 30 < WORD"
    {{ unfold_at h12 [span_def]
      have same "u 30 = r 30" {{ apply h15 >> {{ simp [scratch_def] | arith }} }}
      rewrite [same]; simp_at h8 [{inputs}, UPDATE_def]; cases h8; assumption }}
  simp_at h13 [head_agreed_def, head_input_registers_def, UPDATE_def]; cases h13
  use lookup_result "p" "R" "W" "u" "y" "g" "h" "n" "o" "page"
  exists "v" "y'" "g'" "m" "f"; split
  {{ have begin_at "{at} + {head} = {ready}" {{ arith }}
    unfold_at h12 [begin_at]
    apply span_then "{ready}" "u" "y" "g" "n" "o" >> {{ assumption | arith }} }}
"""
