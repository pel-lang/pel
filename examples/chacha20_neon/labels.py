def counter(A, C1, C2):
    def cases16(tac, v="i"):
        def go(lo, hi):
            if hi - lo == 1:
                return f'{{ have e "{v} = {lo}" {{ arith }}; rewrite [e]; {tac(lo)} }}'
            mid = (lo + hi) // 2
            return f'{{ cases "{v} < {mid}" {go(lo, mid)} {go(mid, hi)} }}'
        return go(0, 16)[2:-2]
    def tac(J):
        if J == 12:
            return 'have x "sq_at (sq_put a 12 c2) 12 = c2" { simp [sq_at_put_if, la] }; have z2 "sq_at (spec_initn k nn c2 16) 12 = spec_iw k nn c2 12" { simp [] }; have z3 "spec_iw k nn c2 12 = c2" { unfold [spec_iw_def]; simp [] }; rewrite [x, z2, z3]'
        return f'have x "sq_at (sq_put a 12 c2) {J} = sq_at a {J}" {{ simp [sq_at_put_if] }}; have y "sq_at a {J} = sq_at (spec_initn k nn c1 16) {J}" {{ apply pt; arith }}; have z1 "sq_at (spec_initn k nn c1 16) {J} = spec_iw k nn c1 {J}" {{ simp [] }}; have z2 "sq_at (spec_initn k nn c2 16) {J} = spec_iw k nn c2 {J}" {{ simp [] }}; have z3 "spec_iw k nn c1 {J} = spec_iw k nn c2 {J}" {{ unfold [spec_iw_def]; simp [] }}; rewrite [x, y, z1, z2, z3]'
    s = f'''have G "!(k:seq) (nn:seq) c1 c2 (a:seq). sq_len a = 16 ==> sq_of 16 (sq_at a) = spec_initn k nn c1 16 ==> sq_of 16 (sq_at (sq_put a 12 c2)) = spec_initn k nn c2 16" {{
  intro_as "k" "nn" "c1" "c2" "a"; take "la"; take "eq"
  have il "!c. sq_len (spec_initn k nn c 16) = 16" {{ intro; simp [] }}
  have pt "!j. j < 16 ==> sq_at a j = sq_at (spec_initn k nn c1 16) j" {{ intro_as "j"; take "lj"; have t "sq_at (sq_of 16 (sq_at a)) j = sq_at a j" {{ apply sq_at_of; assumption }}; have rr "spec_initn k nn c1 16 = sq_of 16 (sq_at a)" {{ rewrite [eq] }}; rewrite [rr]; rewrite [t] }}
  apply sq_of_eq {{ apply il }} {{ intro_as "i"; take "li"
    {cases16(tac)} }}
}}
apply G "sq_sub s_input 0 32" "sq_sub s_input 32 44" "{C1}" "{C2}" "{A}" {{ assumption }} {{ assumption }}
'''
    return s

def blockeq(A, C2, O):
    P = f"(sq_put {A} 12 ({C2}))"
    K = "(sq_sub s_input 0 32)"
    N = "(sq_sub s_input 32 44)"
    s = f'''have q "!(s:seq). sq_len s = 16 ==> sq_of 16 (sq_at s) = s" {{ intro_as "s"; take "ls"; have t "sq_of (sq_len s) (sq_at s) = s" {{ apply sq_of_at }}; unfold_at t [ls]; assumption }}
have la "sq_len {A} = 16" {{ assumption }}
have lp "sq_len {P} = 16" {{ rewrite [sq_len_put]; assumption }}
have a "sq_of 16 (sq_at {P}) = {P}" {{ apply q; assumption }}
have ao "sq_of 16 (sq_at {O}) = {O}" {{ apply q; assumption }}
have bq "sq_of 16 (sq_at {P}) = spec_initn {K} {N} ({C2}) 16" {{ assumption }}
have b2 "spec_initn {K} {N} ({C2}) 16 = sq_of 16 (sq_at {P})" {{ rewrite [bq] }}
unfold [spec_blockw_def]
rewrite [b2]
rewrite [a, ao]
have fold "spec_addn (spec_rounds {P} 10) {P} 16 = spec_blk {P}" {{ rewrite [spec_blk_def] }}
rewrite [fold]
assumption
'''
    return s

def xorstep(K):
    I = "r 4"
    w = "rg20 8"
    KS = "s_ks"
    x = f"sq_at {KS} ({w})"
    XS = [f"MOD ({x}) 256", f"MOD (DIV ({x}) 256) 256", f"MOD (DIV ({x}) 65536) 256", f"MOD (DIV ({x}) 16777216) 256"]
    def Pk(k): return f"{I} + {w} * 4" + ("" if k == 0 else f" + {k}")
    def ixk(k): return f"{48 + k} + {I} + {w} * 4"
    def Vk(k): return f"MOD (BXOR (sq_at s_input ({ixk(k)})) ({XS[k]})) 256"
    T = "tl20_1"
    for k in range(K):
        T = f"(sq_put {T} ({Pk(k)}) ({Vk(k)}))"
    P = Pk(K)
    Pr = f"({P})"
    xs = XS[K]
    ix = ixk(K)
    a = f"sq_at s_input ({ix})"
    V = Vk(K)
    Kk = "sq_sub s_input 0 32"
    N = "sq_sub s_input 32 44"
    C = "spec_le s_input 44"
    M = "sq_sub s_input 48 (sq_len s_input)"
    PA = P if K == 0 else f"{I} + ({w} * 4 + {K})"
    WK = f"{w} * 4" + ("" if K == 0 else f" + {K}")
    pre = "" if K == 0 else f'have e2 "{Pk(0)} + {K + 1} = {P} + 1" {{ arith }}\nrewrite [e2]\n'
    ea = "" if K == 0 else f'have ea "{P} = {I} + ({w} * 4 + {K})" {{ arith }}; '
    eal = "" if K == 0 else "ea, "
    cpf = 'assumption'
    plp = "arith" if K == 0 else "rewrite [sq_len_put]; arith"
    out = pre + f'''have pl "{P} < sq_len {T}" {{ {plp} }}
have pm "{P} < DIFF (sq_len s_input) 48" {{ arith }}
have a1 "sq_sub (sq_put {T} {Pr} ({V})) 0 ({P} + 1) = sq_push (sq_sub (sq_put {T} {Pr} ({V})) 0 {Pr}) (sq_at (sq_put {T} {Pr} ({V})) {Pr})" {{ apply sq_sub_snoc; arith }}
have a2 "sq_sub (sq_put {T} {Pr} ({V})) 0 {Pr} = sq_sub {T} 0 {Pr}" {{ apply sq_sub_cong; conjs >> {{ arith | {{ intro; simp [sq_at_put_if]; {{ {{ ifs; arith }} | {{ ifs >> {{ arith | simp [] }} }} }} }} }} }}
have a3 "sq_at (sq_put {T} {Pr} ({V})) {Pr} = {V}" {{ have t "sq_at (sq_put {T} {Pr} ({V})) {Pr} = (if {Pr} = {Pr} then {V} else sq_at {T} {Pr})" {{ apply sq_at_put; assumption }}; rewrite [t]; simp [] }}
have a4 "{V} = BXOR ({a}) ({xs})" {{ apply al_byte_eq >> {{ assumption | bound | arith | {{ simp [] }} }} }}
have a5 "spec_enc ({Kk}) ({N}) ({C}) ({M}) ({P} + 1) = sq_push (spec_enc ({Kk}) ({N}) ({C}) ({M}) {Pr}) (BXOR (sq_at ({M}) {Pr}) (spec_kbyte (spec_blockw ({Kk}) ({N}) (MOD ({C} + DIV {Pr} 64) 4294967296)) (MOD {Pr} 64)))" {{ apply spec_enc_next }}
have a6 "sq_at ({M}) {Pr} = {a}" {{ have t "sq_at ({M}) {Pr} = (if {P} < DIFF (sq_len s_input) 48 then sq_at s_input (48 + {Pr}) else 0)" {{ apply sq_at_sub }}; have e "48 + {Pr} = {ix}" {{ arith }}; rewrite [t, e]; ifs >> {{ arith | {{ simp [] }} }} }}
have b00 "{KS} = spec_blockw ({Kk}) ({N}) (MOD ({C} + DIV ({I}) 64) 4294967296)" {{ assumption }}
have b0 "spec_blockw ({Kk}) ({N}) (MOD ({C} + DIV ({I}) 64) 4294967296) = {KS}" {{ rewrite [b00] }}
have a7 "spec_kbyte (spec_blockw ({Kk}) ({N}) (MOD ({C} + DIV {Pr} 64) 4294967296)) (MOD {Pr} 64) = {xs}" {{ {ea}have d0 "DIV ({PA}) 64 = DIV ({I}) 64" {{ assumption }}; have d1 "MOD ({PA}) 64 = {WK}" {{ assumption }}; have d2 "spec_kbyte {KS} ({WK}) = {xs}" {{ assumption }}; rewrite [{eal}d0, d1, b0, d2] }}
have c "sq_sub {T} 0 {Pr} = spec_enc ({Kk}) ({N}) ({C}) ({M}) {Pr}" {{ {cpf} }}
rewrite [a1]
rewrite [a2, a3]
rewrite [a4, a5]
rewrite [a6, a7, c]
'''
    return out


C2 = "MOD (spec_le s_input 44 + DIV (sq_at tl344_6 4) 64) 4294967296"
open("main.30.assert.proof", "w").write(counter("tl344_1", "sq_at tl344_6 3", C2))
open("main.32.assert.proof", "w").write(blockeq("tl344_1", C2, "o3_0"))
for K, L in enumerate([19, 23, 27, 31]):
    open(f"xorblk.{L}.assert.proof", "w").write(xorstep(K))
