import sys
STAGE = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
ROUNDS = int(sys.argv[2]) if len(sys.argv) > 2 else 10
W = "4294967296"
QS = ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14))
code = []
def I(t, vec=False, fold=False): code.append((t, vec, fold))
def ext(d, n, m, k): I(f"Vector (Vext {d} {n} {m} {k})", True)
def step(a, b, d, k):
    I(f"Vector (Vadd4 {a} {a} {b})", True); I(f"Vector (Veor 4 {d} {a})", True)
    I(f"Vector (Vshl4 {d} 4 {k})", True); I(f"Vector (Vsri4 {d} 4 {k})", True)
def rnd():
    step(0, 1, 3, 16); step(2, 3, 1, 12); step(0, 1, 3, 8); step(2, 3, 1, 7)
for R in range(4):
    for j in range(4):
        I(f"Movz 9 {4*R+j}"); I("Ldrq 10 0 9"); I("Vector (Vfmovd 5 10)", True); ext(R, R, 5, 4)
for _ in range(ROUNDS):
    rnd(); ext(1, 1, 1, 4); ext(2, 2, 2, 8); ext(3, 3, 3, 12)
    rnd(); ext(1, 1, 1, 12); ext(2, 2, 2, 8); ext(3, 3, 3, 4)
for R in range(4):
    for j in range(4):
        I(f"Movz 9 {4*R+j}"); I("Ldrq 10 0 9"); I("Vector (Vfmovd 5 10)", True); ext(6, 6, 5, 4)
    I(f"Vector (Vadd4 {R} {R} 6)", True)
I("Movz 9 0"); I("Vector (Vfmovd 7 9)", True)
for R in range(4):
    for j in range(4):
        ext(R, R, R, 4); ext(5, R, 7, 12); I("Vector (Vfmovx 10 5)", True); I(f"Movz 9 {4*R+j}"); I("Strq 10 2 9")
I("Ret")
s = "Nil"
for t, _, _ in reversed(code):
    s = f"Cons ({t}) ({s})" if ' ' in t else f"Cons {t} ({s})"
open("core.code", "w").write(s + "\n")

def cases16(tac, v="i"):
    def go(lo, hi):
        if hi - lo == 1:
            return f'{{ have e "{v} = {lo}" {{ arith }}; rewrite [e]; {tac} }}'
        mid = (lo + hi) // 2
        return f'{{ cases "{v} < {mid}" {go(lo, mid)} {go(mid, hi)} }}'
    return go(0, 16)[2:-2]
add = lambda x, y: f"(spec_add32 {x} {y})"
rl = lambda k, x, y: f"(spec_rl{k} (BXOR {x} {y}))"
def words(leaf, folded=None):
    w = [leaf(i) for i in range(16)]
    pat = {}
    def qr(a, b, c, d, last):
        w[a] = add(w[a], w[b]); w[d] = rl(16, w[d], w[a]); w[c] = add(w[c], w[d]); w[b] = rl(12, w[b], w[c])
        w[a] = add(w[a], w[b])
        if last and folded: pat[a] = w[a]; w[a] = folded(a)
        w[d] = rl(8, w[d], w[a])
        if last and folded: pat[d] = w[d]; w[d] = folded(d)
        w[c] = add(w[c], w[d])
        if last and folded: pat[c] = w[c]; w[c] = folded(c)
        w[b] = rl(7, w[b], w[c])
        if last and folded: pat[b] = w[b]; w[b] = folded(b)
    for n, q in enumerate(QS):
        qr(*q, n >= 4)
    return pat if folded else w
def chain(w):
    return "(\\j. " + " ".join(f"if j = {i} then {w[i]} else" for i in range(15)) + " " + w[15] + ")"
TOP = {}
for q in QS[4:]:
    TOP[q[0]] = "addl"; TOP[q[1]] = "rll7"; TOP[q[2]] = "addl"; TOP[q[3]] = "rll8"
def D(k):
    t = "s_ini"
    for _ in range(k): t = f"(spec_dround {t})"
    return t

RULES = ", ".join(f"l{i}, m{i}, b{i}" for i in range(16)) + ", setv_low, upd_rd, dput_q, vx4, vx8, vx12, vadd_q, veor_q, vshl_q, vsri_q, vw4_same, vw4_other, vw4_upd, mod_mod32, dget_q, addf, addm, addl, bxm, vaddf, sr16, sr12, sr8, sr7, rot16, rot12, rot8, rot7, rotc16, rotc12, rotc8, rotc7, bxl, rlm16, rlm12, rlm8, rlm7, rll16, rll12, rll8, rll7, " + ", ".join(f"fold{i}, dlt{i}, dmod{i}" for i in range(16)) + ", " + ", ".join(f"len{k}" for k in range(ROUNDS + 1))
p = []
p.append("  intro")
p.append('  have ins "installed pel_core_code f q" { assumption }')
p.append("  unfold_at ins [pel_core_code_def, installed_def, add_assoc]")
p.append('  have rq "pel_core_requires s_ini s_ks" { assumption }')
p.append("  unfold_at rq [pel_core_requires_def]")
p.append('  have n1 "r 1 = 16" { arith }')
p.append('  have n3 "r 3 = 16" { arith }')
p.append('  have len0 "sq_len s_ini = 16" { arith }')
for k in range(1, ROUNDS + 1):
    p.append(f'  have len{k} "sq_len {D(k)} = 16" {{ rewrite [len_dr]; assumption }}')
p.append('  have r0w "r 0 < WORD" { apply h3 }')
p.append('  have rr "!p. r 0 <= p /\\ p < r 0 + 128 ==> R p" { intro; apply h6; arith }')
p.append('  have ww "!p. r 2 <= p /\\ p < r 2 + 128 ==> W p" { intro; apply h11; arith }')
p.append('  have bd "!j. j < 16 ==> sq_at s_ini j < 4294967296" { intro; auto }')
for i in range(16):
    a = "r 0" if i == 0 else f"r 0 + {8*i}"
    c = "r 2" if i == 0 else f"r 2 + {8*i}"
    zz = 'have zz "r 0 + 0 = r 0" { arith }; unfold_at t [z, zz]' if i == 0 else 'unfold_at t [z]'
    p.append(f'  have l{i} "load 8 h ({a}) = sq_at s_ini {i}" {{ have t "load 8 h (r 0 + 8 * {i}) = sq_at s_ini {i}" {{ apply h7; arith }}; have z "r 0 + 8 * {i} = {a}" {{ arith }}; {zz}; assumption }}')
    p.append(f'  have b{i} "sq_at s_ini {i} < 4294967296" {{ apply bd; arith }}')
    p.append(f'  have m{i} "MOD (sq_at s_ini {i}) 4294967296 = sq_at s_ini {i}" {{ apply arith_mod "sq_at s_ini {i}" "4294967296" "0" "sq_at s_ini {i}" {{ arith }} {{ assumption }} }}')
    p.append(f'  have ar{i} "{a} + 8 < WORD /\\ (!j. j < 8 ==> R ({a} + j))" {{ split {{ arith }} {{ intro; apply rr; arith }} }}')
    p.append(f'  have aw{i} "{c} + 8 < WORD /\\ (!j. j < 8 ==> W ({c} + j))" {{ split {{ arith }} {{ intro; apply ww; arith }} }}')
REGS = (0, 2, 9, 10, 30)
for y in REGS:
    p.append(f'  have q{y} "!(g:num -> num) d (f:num -> num). setv g d f {y} = g {y}" {{ intro; apply sv{y} }}')
SV = ", ".join(f"sv{y}" for y in REGS)
depth = 0
for k, (t, vec, _) in enumerate(code):
    if k >= STAGE: break
    if vec:
        p.append("  " * (depth + 1) + f'run_to "q + {4*(k+1)}" [vgo_def, {SV}] >> {{ at_pc "q + {4*(k+1)}"; simp [{RULES}]')
        depth += 1
if STAGE >= len(code):
    LD = ", ".join(f"ld{i}" for i in range(16)) + ", addW, addl, " + ", ".join(f"an{i}" for i in range(16))
    p.append("  " * (depth + 1) + f'run_to "r 30" [vgo_def, {SV}] >> {{ at_pc "r 30"; apply reach_here; simp [at_def]')
    p.append('    conjs >> {')
    p.append('      { intro; apply fr16; assumption }')
    p.append('    | { unfold [pel_core_ensures_def]; split')
    p.append('        { apply sq_of_eq { apply anlen } { intro')
    p.append('          ' + cases16(f"simp [{LD}]"))
    p.append('        } }')
    p.append('        { intro')
    p.append('          ' + cases16(f"simp [{LD}]", "v_j"))
    p.append('        } }')
    p.append('    | { simp [setv_low, upd_rd]; assumption }')
    p.append('    | { intro; simp [ks, ku] } }')
    depth += 1
p.append("  " * (depth + 1) + "}" * depth)
open("core.proof", "w").write("\n".join(p) + "\n")

L = []
L.append("theorem upd_rd: !(r:num -> num) d (v:num) y. UPDATE r d v y = (if y = d then v else r y)\nproof intro; unfold [UPDATE_def] qed\n")
for k, ws in ((4, "(vw4 f 1) (vw4 f 2) (vw4 f 3) (vw4 g 0)"), (8, "(vw4 f 2) (vw4 f 3) (vw4 g 0) (vw4 g 1)"), (12, "(vw4 f 3) (vw4 g 0) (vw4 g 1) (vw4 g 2)")):
    L.append(f"theorem vx{k}: !(r:num -> num) d (f:num -> num) (g:num -> num). setv r d (\\i. if i + {k} < 16 then MOD (f (i + {k})) 256 else MOD (g (MOD (i + {k}) 16)) 256) =\n  setv r d (vquad {ws})\nproof\n  intro; apply setv_same; intro\n  " + cases16("simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith") + "\nqed\n")
L.append("theorem dput_q: !(r:num -> num) d x. setv r d (dput x) = setv r d (vquad x (DIV x 4294967296) 0 0)\nproof\n  intro; apply setv_same; intro\n  " + cases16("simp [dput_def, vquad_def, vb4_def, pow2_num]; arith") + "\nqed\n")
L.append(f"theorem addf: !a b. MOD (a + b) {W} = spec_add32 a b\nproof intro; unfold [spec_add32_def] qed\n")
L.append(f"theorem addm: !a b. MOD (spec_add32 a b) {W} = spec_add32 a b\nproof intro; unfold [spec_add32_def]; apply mod_mod32 qed\n")
L.append(f"theorem addl: !a b. spec_add32 a b < {W}\nproof intro; unfold [spec_add32_def]; have t \"a + b = {W} * DIV (a + b) {W} + MOD (a + b) {W} /\\ MOD (a + b) {W} < {W}\" {{ apply div_mod; arith }}; cases t; assumption qed\n")
L.append(f"theorem bxm: !a b. a < {W} ==> b < {W} ==> MOD (BXOR a b) {W} = BXOR a b\nproof intro; note t bxor_facts \"a\" \"b\"; have u \"BXOR a b < {W}\" {{ auto }}; apply arith_mod \"BXOR a b\" \"{W}\" \"0\" \"BXOR a b\" {{ arith }} {{ assumption }} qed\n")
L.append("theorem vaddf: !(r:num -> num) d (f:num -> num) (g:num -> num). setv r d (\\i. vb4 (spec_add32 (vw4 f (DIV i 4)) (vw4 g (DIV i 4))) i) =\n  setv r d (vquad (spec_add32 (vw4 f 0) (vw4 g 0)) (spec_add32 (vw4 f 1) (vw4 g 1)) (spec_add32 (vw4 f 2) (vw4 g 2)) (spec_add32 (vw4 f 3) (vw4 g 3)))\nproof intro; note t vquad_lift \"r\" \"d\" \"\\j. spec_add32 (vw4 f j) (vw4 g j)\"; simp_at t; assumption qed\n")
for K in (16, 12, 8, 7):
    M = 32 - K; C = 2 ** K; Dv = 2 ** M
    body = lambda j: f"pow2 {K} * DIV (vw4 f {j}) (pow2 {K}) + DIV (vw4 g {j}) (pow2 {M})"
    L.append(f"theorem sr{K}: !(r:num -> num) d (f:num -> num) (g:num -> num). setv r d (\\i. vb4 ({body('(DIV i 4)')}) i) =\n  setv r d (vquad ({body(0)}) ({body(1)}) ({body(2)}) ({body(3)}))\nproof intro; note t vquad_lift \"r\" \"d\" \"\\j. {body('j')}\"; simp_at t; assumption qed\n")
    L.append(f"theorem rlm{K}: !x. MOD (spec_rl{K} x) {W} = spec_rl{K} x\nproof intro; unfold [spec_rl{K}_def]; apply mod_mod32 qed\n")
    L.append(f"theorem rll{K}: !x. spec_rl{K} x < {W}\nproof intro; unfold [spec_rl{K}_def]; have t \"BOR (x * {C}) (DIV x {Dv}) = {W} * DIV (BOR (x * {C}) (DIV x {Dv})) {W} + MOD (BOR (x * {C}) (DIV x {Dv})) {W} /\\ MOD (BOR (x * {C}) (DIV x {Dv})) {W} < {W}\" {{ apply div_mod; arith }}; cases t; assumption qed\n")
    L.append(f"""theorem rotx{K}: !x. x < {W} ==> {C} * DIV (MOD (x * {C}) {W}) {C} + DIV x {Dv} = spec_rl{K} x
proof
  intro
  have d "x = {Dv} * DIV x {Dv} + MOD x {Dv} /\\ MOD x {Dv} < {Dv}" {{ apply div_mod; arith }}
  cases d
  have hb "DIV x {Dv} < {C}" {{ arith }}
  have e1 "MOD (x * {C}) {W} = MOD x {Dv} * {C}" {{ apply arith_mod "x * {C}" "{W}" "DIV x {Dv}" "MOD x {Dv} * {C}" {{ arith }} {{ arith }} }}
  have e2 "DIV (MOD x {Dv} * {C}) {C} = MOD x {Dv}" {{ apply arith_div "MOD x {Dv} * {C}" "{C}" "MOD x {Dv}" "0" {{ arith }} {{ arith }} }}
  have e3 "BOR (x * {C}) (DIV x {Dv}) = x * {C} + DIV x {Dv}" {{ have g "BOR (x * pow2 {K}) (DIV x {Dv}) = x * pow2 {K} + DIV x {Dv}" {{ apply bor_disjoint; simp [pow2_num]; conjs >> arith }}; simp_at g [pow2_num]; assumption }}
  have e4 "MOD (x * {C} + DIV x {Dv}) {W} = MOD x {Dv} * {C} + DIV x {Dv}" {{ apply arith_mod "x * {C} + DIV x {Dv}" "{W}" "DIV x {Dv}" "MOD x {Dv} * {C} + DIV x {Dv}" {{ arith }} {{ arith }} }}
  unfold [spec_rl{K}_def]; rewrite [e3, e4, e1, e2]; arith
qed
""")
    L.append(f"""theorem rot{K}: !t. pow2 {K} * DIV (MOD (MOD t {W} * pow2 {K}) {W}) (pow2 {K}) + DIV (MOD t {W}) (pow2 {M}) = spec_rl{K} (MOD t {W})
proof
  intro
  have b "t = {W} * DIV t {W} + MOD t {W} /\\ MOD t {W} < {W}" {{ apply div_mod; arith }}
  cases b
  simp [pow2_num]; apply rotx{K}; assumption
qed
""")
    L.append(f"""theorem rotc{K}: !t. t < {W} ==> pow2 {K} * DIV (MOD (t * pow2 {K}) {W}) (pow2 {K}) + DIV t (pow2 {M}) = spec_rl{K} t
proof
  intro
  simp [pow2_num]; apply rotx{K}; assumption
qed
""")
L.append(f"theorem bxl: !a b. a < {W} ==> b < {W} ==> BXOR a b < {W}\nproof intro; note t bxor_facts \"a\" \"b\"; auto qed\n")
def addr(i, b="b"): return b if i == 0 else f"{b} + {8*i}"
def heap(lo, hi, h="h", b="b"):
    t = h
    for i in range(lo, hi + 1): t = f"(store 8 {t} ({addr(i, b)}) v{i})"
    return t
vs = " ".join(f"v{i}" for i in range(16))
ls = ['have c "p < b \\/ b + 128 <= p" { cases "p < b" { left; assumption } { right; cases "p < b + 128" { have both "b <= p /\\ p < b + 128" { split >> arith }; absurd } { arith } } }']
for i in range(15, -1, -1):
    ls.append(f'have f{i} "{heap(0, i)} p = {heap(0, i - 1)} p" {{ apply store_outside; cases c {{ left; arith }} {{ right; arith }} }}')
L.append(f"theorem fr16: !(h:num -> num) b p {vs}. ~(b <= p /\\ p < b + 128) ==> {heap(0, 15)} p = h p\nproof\n  intro\n  " + "\n  ".join(ls) + "\n  rewrite [" + ", ".join(f"f{i}" for i in range(15, -1, -1)) + "]\nqed\n")
for K in range(16):
    vk = " ".join(f"v{i}" for i in range(K, 16))
    ls = []
    for i in range(15, K, -1):
        ls.append(f'have f{i} "load 8 {heap(K, i)} ({addr(K)}) = load 8 {heap(K, i - 1)} ({addr(K)})" {{ apply storeq_away; left; arith }}')
    ls.append(f'have f{K} "load 8 {heap(K, K)} ({addr(K)}) = MOD v{K} WORD" {{ rewrite [load_store_mod, room_word] }}')
    L.append(f"theorem ld{K}: !(h:num -> num) b {vk}. load 8 {heap(K, 15)} ({addr(K)}) = MOD v{K} WORD\nproof\n  intro\n  " + "\n  ".join(ls) + "\n  rewrite [" + ", ".join(f"f{i}" for i in range(15, K - 1, -1)) + "]\nqed\n")
L.append("theorem addW: !a b. MOD (spec_add32 a b) WORD = spec_add32 a b\nproof intro; note l addl \"a\" \"b\"; apply arith_mod \"spec_add32 a b\" \"WORD\" \"0\" \"spec_add32 a b\" { arith } { unfold [WORD_def]; arith } qed\n")
L.append("theorem ks: !(g:num -> num) d (f:num -> num) y. (16 <= y /\\ y < 64 \\/ 192 <= y) ==> d < 8 ==> setv g d f y = g y\nproof intro; apply setv_other; cases h1 { left; arith } { right; arith } qed\n")
L.append("theorem ku: !(g:num -> num) x (v:num) y. (16 <= y /\\ y < 64 \\/ 192 <= y) ==> x < 16 ==> UPDATE g x v y = g y\nproof intro; unfold [UPDATE_def]; have ne \"~(y = x)\" { cases h1 { arith } { arith } }; simp [ne] qed\n")
def stepl(name, defn, val):
    L.append(f"theorem {name}: !n (f:num -> num) a b. a < n ==> b < n ==> {defn} (sq_of n f) a b = sq_of n (\\j. if j = a then {val} else f j)\nproof\n  intro; unfold [{defn}_def]; simp []; apply sq_of_cong; intro; simp [h1, h2, h3]\nqed\n")
    L.append(f"theorem len_{name}: !s a b. sq_len ({defn} s a b) = sq_len s\nproof intro; unfold [{defn}_def]; simp [] qed\n")
stepl("sa", "spec_sadd", "spec_add32 (f a) (f b)")
for K in (16, 12, 8, 7):
    stepl(f"sx{K}", f"spec_sx{K}", f"spec_rl{K} (BXOR (f a) (f b))")
L.append("theorem len_qrs: !s a b c d. sq_len (spec_qrs s a b c d) = sq_len s\nproof intro; unfold [spec_qrs_def]; rewrite [len_sx7, len_sa, len_sx8, len_sx12, len_sx16] qed\n")
L.append("theorem len_dr: !s. sq_len (spec_dround s) = sq_len s\nproof intro; unfold [spec_dround_def]; rewrite [len_qrs] qed\n")
wf = words(lambda i: f"(f {i})")
L.append(f"theorem DR: !(f:num -> num). spec_dround (sq_of 16 f) = sq_of 16 {chain(wf)}\nproof\n  intro; unfold [spec_dround_def, spec_qrs_def]; simp [sa, sx16, sx12, sx8, sx7]; apply sq_of_cong; intro\n  " + cases16("simp []") + "\nqed\n")
wt = words(lambda i: f"(sq_at t {i})")
L.append(f"theorem DRs: !t. sq_len t = 16 ==> spec_dround t = sq_of 16 {chain(wt)}\nproof\n  intro\n  have u \"sq_of 16 (sq_at t) = t\" {{ have v \"sq_of (sq_len t) (sq_at t) = t\" {{ apply sq_of_at }}; unfold_at v [h1]; assumption }}\n  note w DR \"sq_at t\"; unfold_at w [u]; assumption\nqed\n")
for i in range(16):
    L.append(f"theorem unf{i}: !t. sq_len t = 16 ==> sq_at (spec_dround t) {i} = {wt[i]}\nproof\n  intro; simp [DRs]\nqed\n")
pat = words(lambda i: f"(sq_at t {i})", lambda i: f"(sq_at (spec_dround t) {i})")
for i in range(16):
    L.append(f"theorem fold{i}: !t. sq_len t = 16 ==> {pat[i]} = sq_at (spec_dround t) {i}\nproof\n  intro; simp [DRs]\nqed\n")
    L.append(f"theorem dlt{i}: !t. sq_len t = 16 ==> sq_at (spec_dround t) {i} < {W}\nproof\n  intro; simp [DRs, addl, rll7, rll8]\nqed\n")
    L.append(f"theorem dmod{i}: !t. sq_len t = 16 ==> MOD (sq_at (spec_dround t) {i}) {W} = sq_at (spec_dround t) {i}\nproof\n  intro; have l \"sq_at (spec_dround t) {i} < {W}\" {{ apply dlt{i}; assumption }}; apply arith_mod \"sq_at (spec_dround t) {i}\" \"{W}\" \"0\" \"sq_at (spec_dround t) {i}\" {{ arith }} {{ assumption }}\nqed\n")
L.append("theorem anlen: !a b. sq_len (spec_addn a b 16) = 16\nproof intro; simp [] qed\n")
for i in range(16):
    L.append(f"theorem an{i}: !a b. sq_at (spec_addn a b 16) {i} = spec_add32 (sq_at a {i}) (sq_at b {i})\nproof intro; simp [] qed\n")
for y in REGS:
    L.append(f"theorem sv{y}: !(r:num -> num) d (f:num -> num). setv r d f {y} = r {y}\nproof intro; apply setv_low; arith qed\n")
open("core.lemmas", "w").write("\n".join(L))
print(len(code))
