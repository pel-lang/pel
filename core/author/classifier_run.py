from author import lookup_run
from author.transfer import chain


def edges(site):
    names = ["earlier", "head_active_span", "address_pair", "slot_active_span", "later"]
    position = "p"
    hypotheses = []
    for i, name in enumerate(names[:-1]):
        hypotheses.append(f'  use grouped_load "{name}" "{chain(names[i + 1:])}" "h" "{position}"')
        position += " + extent " + name
    sizes = ", ".join(name + "_size" for name in names[:-1])
    return rf"""
theorem checked_edges: !p h. aligned p ==> loaded lookup_body h p ==>
  fetch h p = Ext (AddI 1 1 1 31 1 {site.case.width}) /\
  fetch h (p + 4) = Bne {site.size + 8} /\
  fetch h (p + 8 + {site.size}) = Ret /\
  fetch h (p + 8 + {site.size} + 4) = Movz 0 {site.case.other} /\
  fetch h (p + 8 + {site.size} + 4 + 4) = Ret
proof
  intro; unfold_at h2 [lookup_body_parts]
{chr(10).join(hypotheses)}
  have first "aligned p /\ loaded earlier h p" {{ split >> assumption }}
  have last "aligned (p + 8 + {site.size}) /\ loaded later h (p + 8 + {site.size})"
  {{ split
    {{ unfold_at h1 [aligned_def]; unfold [aligned_def]; exists "k + {2 + site.size // 4}"; arith }}
    have loaded_end "loaded later h ({position})" {{ assumption }}
    simp_at loaded_end [add_assoc, {sizes}]; simp [add_assoc] }}
  use earlier_decoded "h" "p"
  use later_decoded "h" "p + 8 + {site.size}"
  simp_at h11 [installed_def]; cases h11
  simp_at h12 [installed_def]; cases h12
  conjs >> assumption
qed
"""


def proof(site, head):
    size = len(site.code.data)
    n, delta = len(site.table.data), site.table.offset
    width, other = site.case.width, site.case.other
    return edges(site) + rf"""
define matching_length R W r h = asked R W r h /\ r 1 = {width};

theorem call_match: !p R W (r:num -> num) z c (h:num -> num) nf vf page.
  aligned p ==> p + {site.table.end} < WORD ==>
  loaded lookup_body h p ==> loaded table_payload h (p + {delta}) ==>
  untouched W p (p + {size}) ==> permits R (p + {delta}) {n} ==>
  p + 8 = 4096 * page + {site.residue} ==> matching_length R W r h ==>
  ?v u j a b. span 0 (p + 8) (p + 8 + {site.size}) R W r z c h nf vf v u j a b /\
                wanted r h (v 0) h
proof
  intro
  use components "p" "h"
{lookup_run.read_and_classify(site, head, guarded=True)}
  unfold_at h8 [matching_length_def]
  unfold [wanted_def]; conjs >> {{ assumption | simp [UPDATE_def, h18, h15] }}
qed

theorem verified_classifier: classified_call combined
proof
  unfold [classified_call_def]; split
  {{ unfold [callable_def, available_def]; exists "\i. 0" "\i. 0"
    simp [asked_def, ordinary_def, permits_def, WORD_def] }}
  exists "lookup_body" "table_payload"; conjs
  {{ rewrite [combined_def, lookup_body_def, chain_join] }}
  {{ apply lookup_body_size }}
  {{ apply table_payload_size }}
  intro
  use checked_edges "p" "h"
  have allowed "r 1 < WORD" {{ unfold_at h9 [asked_def]; unfold [WORD_def]; arith }}
  have skip "~(r 1 = {width}) ==> wanted r h {other} h"
    {{ intro; simp [wanted_def] }}
  have match_case "!zz cc nn ff. r 1 = {width} ==> ?v u j a b. span 0 (p + 8) (p + 8 + {site.size}) R W r zz cc h nn ff v u j a b /\ wanted r h (v 0) h"
    {{ intro; apply call_match "p" "R" "W" "r" "zz" "cc" "h" "nn" "ff" "page" >> {{ assumption | unfold [matching_length_def]; split >> assumption }} }}
  obtain "?t. bounded_path p (p + {size}) R W h (Mach r z c p h nf vf) t /\ promises 16 wanted r h t"
    {{ have gate "fetch h (p + 4) = Bne ({site.size} + 8)" {{ simp }}
      have room "p + ({site.size} + 20) < WORD" {{ arith }}
      have count "{width} < 4096" {{ arith }}
      have fit "{other} < 65536" {{ arith }}
      use dispatch_return "{site.size}" "{width}" "{other}" "p" "R" "W" "r" "z" "c" "h" "nf" "vf" "wanted"
      have end_at "p + ({site.size} + 20) = p + {size}" {{ arith }}
      unfold_at h15 [end_at]
      exists "t"; split >> assumption }}
  exists "t"; unfold_at h15 [bounded_path_def]; conjs >> assumption
qed
"""
