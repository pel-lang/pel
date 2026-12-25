import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).parent
name, first = sys.argv[1], 4096
source = (HERE.parent / f"{name}.thy").read_text()


def table(which):
    body = re.search(rf"^define {name}_{which} p =(.*?);\n", source, re.S | re.M)[1]
    return {
        int(p): v.strip()
        for p, v in re.findall(r"if p = (\d+) then (.*?)\s*(?=else)", body, re.S)
    }


with tempfile.TemporaryDirectory() as d:
    subprocess.run(["cc", "-c", HERE / f"{name}.S", "-o", f"{d}/a.o"], check=True)
    out = subprocess.run(
        ["xcrun", "llvm-objdump", "-d", f"{d}/a.o"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
words = [int(m, 16) for m in re.findall(r"^\s*[0-9a-f]+: ([0-9a-f]{8})", out, re.M)]
raw = [b for w in words for b in w.to_bytes(4, "little")]
code, act = table("code"), table("act")
places = [first + 4 * i for i in range(len(words))]
last = first + 4 * len(words)
door = 65536
assert set(code) | set(act) <= {*places, door}
each = " /\\ ".join(f"(h {first + i} = {b})" for i, b in enumerate(raw))
nots = ", ".join(f"n{p}" for p in places)


def listed(rest):
    return "End" if not rest else f"(Byte {rest[0]} {listed(rest[1:])})"


o = f"define {name}_bytes = {listed(raw)[1:-1]};\n\n"
if name == "pair":
    o += (HERE / "text.thy").read_text()
for i, w in enumerate(words):
    p, x = places[i], " ".join(map(str, raw[4 * i : 4 * i + 4]))
    how = (
        "simp [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def]"
        if p not in act
        else "apply understood_none; apply stops_ldapr; arith"
        if act[p].startswith("First")
        else "apply understood_none; apply stops_stlr; arith"
    )
    o += f"""theorem {name}_{p}: understood (word {x}) = {code.get(p, "Undefined")} /\\ order (word {x}) = {act.get(p, "Quiet")}
proof
  have w "word {x} = {w}" {{ unfold [word_def]; arith }}; rewrite [w]; split {{ {how} }} {{ unfold [order_def, is_ldapr_def, is_stlr_def]; simp [names18_def, names18_in_def, names18_at_def] }}
qed

"""
o += f"""theorem {name}_raw: !h. loaded {name}_bytes h {first} ==> {each}
proof intro; unfold_at h1 [{name}_bytes_def, loaded_def]; simp_at h1 []; conjs >> assumption qed

theorem {name}_same: !h p. loaded {name}_bytes h {first} ==> within {first} {last} (fetch h) p = {name}_code p /\\ text_act {first} {last} h one_door p = {name}_act p
proof
  intro; note t {name}_raw "h"
  have t2 "{each}" {{ apply t; assumption }}
  cases t2
"""
for i, p in enumerate(places):
    x = " ".join(f'"{b}"' for b in raw[4 * i : 4 * i + 4])
    adds = " ".join(
        f'{{ have s "{p} + {k} = {p + k}" {{ arith }}; rewrite [s]; assumption }}'
        for k in (1, 2, 3)
    )
    c, a = code.get(p, "Undefined"), act.get(p, "Quiet")
    o += f"""  by_cases "p = {p}"
  {{ have e "p = {p}" {{ assumption }}; have c1 "{name}_code {p} = {c}" {{ simp [{name}_code_def] }}; have c2 "{name}_act {p} = {a}" {{ simp [{name}_act_def] }}
    rewrite [e, c1, c2]; apply text_here "{last}" "h" "{p}" {x} {{ unfold [aligned_def]; exists "{p // 4}"; arith }} {{ arith }} {{ arith }} {{ assumption }} {adds} {{ note w {name}_{p}; cases w; assumption }} {{ note w {name}_{p}; cases w; assumption }} }}
"""
o += "".join(f'  have n{p} "~(p = {p})" {{ assumption }}\n' for p in places)
o += f"""  have c1 "{name}_code p = Undefined" {{ simp [{name}_code_def, {nots}] }}
  by_cases "{first} <= p /\\ p + 4 <= {last}"
  {{ have r "{first} <= p /\\ p + 4 <= {last}" {{ split >> assumption }}
    have na "~aligned p" {{ intro; have al "aligned p" {{ assumption }}; unfold_at al [aligned_def]; have pk "p = 4 * k" {{ assumption }}
      have lo "{first // 4} <= k" {{ arith }}; have hi "k <= {last // 4 - 1}" {{ arith }}
"""
o += "".join(
    f'      have m{p} "{p // 4 + 1} <= k" {{ apply after "p" "k" "{p // 4}" "{p // 4 + 1}" "{p}" {{ assumption }} {{ assumption }} {{ simp }} {{ simp }} {{ assumption }} }}\n'
    for p in places
)
o += f"""      clear {" ".join(f"m{p}" for p in places[:-1])}; apply late_end "k" "{last // 4}" "{last // 4 - 1}" {{ assumption }} {{ assumption }} {{ simp }} }}
    have far "~(p = {door})" {{ arith }}; have c2 "{name}_act p = Quiet" {{ simp [{name}_act_def, far, {nots}] }}
    rewrite [c1, c2]; unfold [within_def, text_act_def, fetch_def]; simp [r, na] }}
  {{ have r "~({first} <= p /\\ p + 4 <= {last})" {{ assumption }}
    rewrite [c1]; unfold [within_def, text_act_def, one_door_def]; by_cases "p = {door}" {{ have e "p = {door}" {{ assumption }}; rewrite [e]; split {{ simp }} {{ simp [{name}_act_def] }} }} {{ have ne "~(p = {door})" {{ assumption }}; split {{ simp [r] }} {{ simp [r, ne, {name}_act_def, {nots}] }} }} }}
qed

theorem {name}_text: !h. loaded {name}_bytes h {first} ==> within {first} {last} (fetch h) = {name}_code /\\ text_act {first} {last} h one_door = {name}_act
proof
  intro; split >> {{ ext; have t "within {first} {last} (fetch h) x = {name}_code x /\\ text_act {first} {last} h one_door x = {name}_act x" {{ apply {name}_same; assumption }}; cases t; assumption }}
qed

"""
o += (HERE / f"{name}_end.thy").read_text()
(HERE.parent / f"{name}_text.thy").write_text(o)
print(len(words), "words,", len(raw), "bytes")
