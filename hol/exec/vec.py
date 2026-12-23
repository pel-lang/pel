import re
from core import *
from leaves import *
from lem2 import rec, QSG


def bsplit(var, tac, lo=0, hi=32):
    if hi - lo == 1:
        return 'have e "%s = %d" { arith }; rewrite [e]; %s' % (var, lo, tac)
    mid = (lo + hi) // 2
    return 'cases "%s < %d" { %s } { %s }' % (var, mid, bsplit(var, tac, lo, mid), bsplit(var, tac, mid, hi))


def vlemmas():
    L = []
    L.append('''theorem qlanes: !%s (r:num -> num) (h:num -> num) n. qin %s r h ==> n < 32 ==> !i. i < 16 ==> lanes r n i = vbyte (VG n %s) i
proof
  intro; unfold_at h1 [qin_def]; unfold [lanes_def, slice_def]
  %s
qed''' % (S, S, WS, bsplit('n', 'simp [VG_def, h1]')))
    L.append('''theorem setv_eq: !(r:num -> num) d f g. (!i. i < 16 ==> f i = g i) ==> setv r d f = setv r d g
proof
  intro; unfold [setv_def, splice_def]; apply ext_eq; intro
  cases "64 + 16 * d <= x /\\ x < 64 + 16 * d + 16"
  { have e "f (DIFF x (64 + 16 * d)) = g (DIFF x (64 + 16 * d))" { apply h1; note t diff_spec "x" "64 + 16 * d"; have u "x = 64 + 16 * d + DIFF x (64 + 16 * d)" { apply t; cases h2; assumption }; cases h2; arith }
    simp [e] }
  { simp [h2] }
qed''')
    L.append('''theorem vpack: !x y i. x < 256 ==> vbyte (x + 256 * y) i = if i = 0 then x else vbyte y (DIFF i 1)
proof
  intro
  have dv "DIV (x + 256 * y) 256 = y" { apply arith_div "x + 256 * y" "256" "y" "x"; arith }
  have md "MOD (x + 256 * y) 256 = x" { apply arith_mod "x + 256 * y" "256" "y" "x"; arith }
  cases "i = 0"
  { rewrite [h2, vbyte_zero, md]; simp }
  { have e2 "DIFF i 1 + 1 = i" { note d diff_spec "i" "1"; have u "i = 1 + DIFF i 1" { apply d; arith }; arith }
    have g2 "vbyte (x + 256 * y) i = vbyte (DIV (x + 256 * y) 256) (DIFF i 1)" { note g vbyte_suc "x + 256 * y" "DIFF i 1"; unfold_at g [e2]; assumption }
    rewrite [g2, dv]; simp [h2] }
qed''')
    L.append(rec('qceq', ['a', 'b'], '0', '(if MOD a 256 = MOD b 256 then 255 else 0) + 256 * REC k (DIV a 256) (DIV b 256)', 'num'))
    L.append(rec('qvmin', ['a', 'b'], '0', 'MIN (MOD a 256) (MOD b 256) + 256 * REC k (DIV a 256) (DIV b 256)', 'num'))
    L.append(rec('qvl', ['j', 'w', 'a', 'mb'] + MS.split(), '0', '(if j < w then MB (DIFF (WADD a j) mb) %s else 0) + 256 * REC k (j + 1) w a mb %s' % (MS, MS), 'num'))
    L.append(rec('qwinw', ['a', 'mb'], 'T', '(mb <= WADD a k /\\ WADD a k < mb + 32) /\\ REC k a mb', 'bool'))
    L.append(rec('qrw', ['a', 'l1', 'h1', 'l2', 'h2'], 'T', 'qR l1 h1 l2 h2 (WADD a k) /\\ REC k a l1 h1 l2 h2', 'bool'))
    L.append("""theorem vbyte_pred: !a i. ~(i = 0) ==> vbyte a i = vbyte (DIV a 256) (DIFF i 1)
proof
  intro
  have e2 "DIFF i 1 + 1 = i" { note d diff_spec "i" "1"; have u "i = 1 + DIFF i 1" { apply d; arith }; arith }
  note g vbyte_suc "a" "DIFF i 1"; unfold_at g [e2]; assumption
qed""")
    L.append("""theorem min_le: !a b. MIN a b <= a /\\ MIN a b <= b
proof intro; unfold [MIN_def]; cases "a <= b" { simp [h1]; arith } { simp [h1]; arith } qed""")
    L.append("""theorem mod256: !a. MOD a 256 < 256
proof intro; have p "0 < 256" { arith }; note t div_mod "a" "256"; cases t; assumption qed""")
    for nm, lane, xlt in [('qceq', 'if vbyte a i = vbyte b i then 255 else 0', '{ cases "MOD a 256 = MOD b 256" { simp [h3] } { simp [h3] } }'),
                          ('qvmin', 'MIN (vbyte a i) (vbyte b i)', '{ note m min_le "MOD a 256" "MOD b 256"; note u mod256 "a"; cases m; arith }')]:
        X = '(if MOD a 256 = MOD b 256 then 255 else 0)' if nm == 'qceq' else 'MIN (MOD a 256) (MOD b 256)'
        L.append("""theorem %s_lane: !k a b i. i < k ==> vbyte (%s k a b) i = %s
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [%s_def]
    have xl "%s < 256" %s
    note vp vpack "%s" "%s n (DIV a 256) (DIV b 256)" "i"
    have v2 "vbyte (%s + 256 * %s n (DIV a 256) (DIV b 256)) i = if i = 0 then %s else vbyte (%s n (DIV a 256) (DIV b 256)) (DIFF i 1)" { apply vp; assumption }
    rewrite [v2]
    cases "i = 0"
    { rewrite [h3, vbyte_zero]; simp }
    { have lt "DIFF i 1 < n" { note d diff_spec "i" "1"; have u "i = 1 + DIFF i 1" { apply d; arith }; arith }
      have ih "vbyte (%s n (DIV a 256) (DIV b 256)) (DIFF i 1) = %s" { apply h1; assumption }
      note pa vbyte_pred "a" "i"; note pb vbyte_pred "b" "i"
      simp [h3, ih, pa, pb] } }
qed""" % (nm, nm, lane, nm, X, xlt, X, nm, X, nm, X, nm, nm, lane.replace('vbyte a i', 'vbyte (DIV a 256) (DIFF i 1)').replace('vbyte b i', 'vbyte (DIV b 256) (DIFF i 1)')))
    L.append("""theorem vbyte_lt: !a i. vbyte a i < 256
proof intro; unfold [vbyte_def]; apply mod256 qed""")
    L.append("""theorem vbyte_nil: !j. vbyte 0 j = 0
proof
  intro; unfold [vbyte_def]
  have p "0 < pow2 (8 * j)" { apply pow2_pos }
  have d "DIV 0 (pow2 (8 * j)) = 0" { apply arith_div "0" "pow2 (8 * j)" "0" "0" { arith } { assumption } }
  rewrite [d]; apply arith_mod "0" "256" "0" "0" >> arith
qed""")
    for nm, ok, back, body in [('qwinw', 'qwinw_ok', None, 'mb <= WADD a j /\\ WADD a j < mb + 32'), ('qrw', 'qrw_ok', 'qrw_back', 'qR l1 h1 l2 h2 (WADD a j)')]:
        args = 'a mb' if nm == 'qwinw' else 'a l1 h1 l2 h2'
        L.append("""theorem %s: !k %s. %s k %s <=> (!j. j < k ==> %s)
proof
  apply num_induct
  { intro; rewrite [%s_def]; split { intro; intro; arith } { intro; simp } }
  { intro; rewrite [%s_def, h1]
    split
    { intro; intro; cases "j = n" { have e "j = n" { assumption }; rewrite [e]; %s } { apply %s; arith } }
    { intro; split { apply h2; arith } { intro; apply h2; arith } } }
qed""" % (ok, args, nm, args, body, nm, nm, 'split >> assumption' if nm == 'qwinw' else 'assumption', 'h4' if nm == 'qwinw' else 'h3'))
        if True:
            back = back or 'qwinw_back'
            L.append("""theorem %s: !k %s. (!j. j < k ==> %s) <=> %s k %s
proof intro; rewrite [%s] qed""" % (back, args, body, nm, args, ok))
    L.append("""theorem qvl_lane: !k j w a mb %s i. (!x. x < w ==> MB (DIFF (WADD a x) mb) %s < 256) ==> i < k ==>
  vbyte (qvl k j w a mb %s) i = if j + i < w then MB (DIFF (WADD a (j + i)) mb) %s else 0
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [qvl_def]
    have xl "(if j < w then MB (DIFF (WADD a j) mb) %s else 0) < 256" { cases "j < w" { simp [h4]; apply h2; assumption } { simp [h4] } }
    note vp vpack "if j < w then MB (DIFF (WADD a j) mb) %s else 0" "qvl n (j + 1) w a mb %s" "i"
    have v2 "vbyte ((if j < w then MB (DIFF (WADD a j) mb) %s else 0) + 256 * qvl n (j + 1) w a mb %s) i = if i = 0 then (if j < w then MB (DIFF (WADD a j) mb) %s else 0) else vbyte (qvl n (j + 1) w a mb %s) (DIFF i 1)" { apply vp; assumption }
    rewrite [v2]
    cases "i = 0"
    { rewrite [h4]; simp }
    { have lt "DIFF i 1 < n" { note d diff_spec "i" "1"; have u "i = 1 + DIFF i 1" { apply d; arith }; arith }
      have ej "j + 1 + DIFF i 1 = j + i" { note d diff_spec "i" "1"; have u "i = 1 + DIFF i 1" { apply d; arith }; arith }
      have ih0 "vbyte (qvl n (j + 1) w a mb %s) (DIFF i 1) = if j + 1 + DIFF i 1 < w then MB (DIFF (WADD a (j + 1 + DIFF i 1)) mb) %s else 0" { apply h1 { assumption } { assumption } }
      have ih "vbyte (qvl n (j + 1) w a mb %s) (DIFF i 1) = if j + i < w then MB (DIFF (WADD a (j + i)) mb) %s else 0" { unfold_at ih0 [ej]; assumption }
      simp [h4, ih] } }
qed""" % ((MS,) * 2 + (MS,) * 2 + (MS,) * 1 + (MS,) * 2 + (MS,) * 4 + (MS,) * 4))
    L.append('define qd8 (v:num) = 0;')
    for k in range(7, -1, -1):
        L.append('define qd%d v = dput v %d + 256 * qd%d v;' % (k, k, k + 1))
    L.append("""theorem qd8_lane: !v j. vbyte (qd8 v) j = dput v (8 + j)
proof intro; unfold [qd8_def, dput_def]; rewrite [vbyte_nil]; have n "~(8 + j < 8)" { arith }; simp [n] qed""")
    for k in range(7, -1, -1):
        L.append("""theorem qd%d_lane: !v j. vbyte (qd%d v) j = dput v (%d + j)
proof
  intro; unfold [qd%d_def]
  have xl "dput v %d < 256" { apply dput_small }
  note vp vpack "dput v %d" "qd%d v" "j"
  have v2 "vbyte (dput v %d + 256 * qd%d v) j = if j = 0 then dput v %d else vbyte (qd%d v) (DIFF j 1)" { apply vp; assumption }
  rewrite [v2]
  cases "j = 0"
  { rewrite [h1]; simp }
  { have ej "%d + DIFF j 1 = %d + j" { note d diff_spec "j" "1"; have u "j = 1 + DIFF j 1" { apply d; arith }; arith }
    have ih0 "vbyte (qd%d v) (DIFF j 1) = dput v (%d + DIFF j 1)" { apply qd%d_lane }
    have ih "vbyte (qd%d v) (DIFF j 1) = dput v (%d + j)" { unfold_at ih0 [ej]; assumption }
    simp [h1, ih] }
qed""" % (k, k, k, k, k, k, k + 1, k, k + 1, k, k + 1, k + 1, k, k + 1, k + 1, k + 1, k + 1, k))
    L.append("""theorem qd_lane: !v i. dput v i = vbyte (qd0 v) i
proof intro; note t qd0_lane "v" "i"; have z "0 + i = i" { arith }; unfold_at t [z]; have u "vbyte (qd0 v) i = dput v i" { assumption }; rewrite [u] qed""")
    dg = 'MOD (vbyte a 7) 256'
    for i in range(6, -1, -1):
        dg = 'MOD (vbyte a %d) 256 + 256 * (%s)' % (i, dg)
    L.append('define qdg a = %s;' % dg)
    mins = 'vbyte a 15'
    for i in range(14, -1, -1):
        mins = 'MIN (vbyte a %d) (%s)' % (i, mins)
    L.append('define qminv a = %s;' % mins)
    L.append("""theorem qminv_lane: !a i. vbyte (qminv a) i = if i = 0 then qminv a else 0
proof
  intro
  have lt "qminv a < 256" { unfold [qminv_def]; note m min_le "vbyte a 0" "%s"; note v vbyte_lt "a" "0"; cases m; arith }
  note vp vpack "qminv a" "0" "i"
  have v2 "vbyte (qminv a) i = if i = 0 then qminv a else vbyte 0 (DIFF i 1)" { simp_at vp; assumption }
  rewrite [v2, vbyte_nil]
qed""" % mins[len('MIN (vbyte a 0) ('):-1])
    L.append('''theorem m16: !a. MOD a 16 < 16
proof intro; have p "0 < 16" { arith }; note t div_mod "a" "16"; cases t; assumption qed''')
    L.append('''theorem div4_lt: !i. i < 16 ==> DIV i 4 < 4
proof intro; have p "0 < 4" { arith }; note t div_mod "i" "4"; cases t; arith qed''')
    L.append('''theorem vw4_agree: !(f:num -> num) g j. (!i. i < 16 ==> f i = g i) ==> j < 4 ==> vw4 f j = vw4 g j
proof
  intro; unfold [vw4_def]
  have a0 "f (4 * j) = g (4 * j)" { apply h1; arith }
  have a1 "f (4 * j + 1) = g (4 * j + 1)" { apply h1; arith }
  have a2 "f (4 * j + 2) = g (4 * j + 2)" { apply h1; arith }
  have a3 "f (4 * j + 3) = g (4 * j + 3)" { apply h1; arith }
  rewrite [a0, a1, a2, a3]
qed''')
    L.append('''theorem bxor_byte: !a b. BXOR (MOD a 256) (MOD b 256) < 256
proof
  intro
  note u1 mod256 "a"; note u2 mod256 "b"
  note t bxor_facts "MOD a 256" "MOD b 256"
  cases t; cases h2; apply h2; conjs >> assumption
qed''')
    L.append('define qpk16 (f:num -> num) = 0;')
    for k in range(15, -1, -1):
        L.append('define qpk%d (f:num -> num) = f %d + 256 * qpk%d f;' % (k, k, k + 1))
    L.append('''theorem qpk16_lane: !(f:num -> num) j. (!i. i < 16 ==> f i < 256) ==> 16 + j < 16 ==> vbyte (qpk16 f) j = f (16 + j)
proof intro; arith qed''')
    for k in range(15, -1, -1):
        L.append('''theorem qpk%d_lane: !(f:num -> num) j. (!i. i < 16 ==> f i < 256) ==> %d + j < 16 ==> vbyte (qpk%d f) j = f (%d + j)
proof
  intro; unfold [qpk%d_def]
  have xl "f %d < 256" { apply h1; arith }
  note vp vpack "f %d" "qpk%d f" "j"
  have v2 "vbyte (f %d + 256 * qpk%d f) j = if j = 0 then f %d else vbyte (qpk%d f) (DIFF j 1)" { apply vp; assumption }
  rewrite [v2]
  cases "j = 0"
  { rewrite [h3]; simp }
  { have ej "%d + DIFF j 1 = %d + j" { note d diff_spec "j" "1"; have u "j = 1 + DIFF j 1" { apply d; arith }; arith }
    have lt "%d + DIFF j 1 < 16" { arith }
    have ih0 "vbyte (qpk%d f) (DIFF j 1) = f (%d + DIFF j 1)" { apply qpk%d_lane { assumption } { assumption } }
    have ih "vbyte (qpk%d f) (DIFF j 1) = f (%d + j)" { unfold_at ih0 [ej]; assumption }
    simp [h3, ih] }
qed''' % (k, k, k, k, k, k, k, k + 1, k, k + 1, k, k + 1, k + 1, k, k + 1, k + 1, k + 1, k + 1, k + 1, k))
    L.append('''theorem qv_lane: !(f:num -> num) i. (!i. i < 16 ==> f i < 256) ==> i < 16 ==> vbyte (qpk0 f) i = f i
proof
  intro
  have z "0 + i = i" { arith }
  have lt "0 + i < 16" { arith }
  have t "vbyte (qpk0 f) i = f (0 + i)" { apply qpk0_lane { assumption } { assumption } }
  unfold_at t [z]; assumption
qed''')
    L.append('define qadd4l a b i = vb4 (MOD (vw4 (vbyte a) (DIV i 4) + vw4 (vbyte b) (DIV i 4)) 4294967296) i;')
    L.append('define qeorl a b i = vb4 (BXOR (vw4 (vbyte a) (DIV i 4)) (vw4 (vbyte b) (DIV i 4))) i;')
    L.append('define qshl4l a k i = vb4 (MOD (vw4 (vbyte a) (DIV i 4) * pow2 k) 4294967296) i;')
    L.append('define qsri4l a b k i = vb4 (pow2 k * DIV (vw4 (vbyte a) (DIV i 4)) (pow2 k) + DIV (vw4 (vbyte b) (DIV i 4)) (pow2 (DIFF 32 k))) i;')
    L.append('define qextl a b k i = if i + k < 16 then MOD (vbyte a (i + k)) 256 else MOD (vbyte b (MOD (i + k) 16)) 256;')
    L.append('define qinshl a x i = if i < 8 then vbyte a i else MOD (DIV x (pow2 (8 * DIFF i 8))) 256;')
    hg = 'MOD (vbyte a 15) 256'
    for i in range(14, 7, -1):
        hg = 'MOD (vbyte a %d) 256 + 256 * (%s)' % (i, hg)
    L.append('define qhg a = %s;' % hg)
    return L


def neon_leaves(S, WS, XS, QSG, SM, ln):
    L = []
    B = 'z c p nf vf R W %s r h' % S
    V = lambda v: '(VG %s %s)' % (v, WS)
    FIN = 'qfin F F 0 0 F 0 0 F 0 0 T d (qpk0 (%s)) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s'
    W4EQ = lambda nm, v: 'have %s "vw4 (lanes r %s) (DIV i 4) = vw4 (vbyte %s) (DIV i 4)" { apply vw4_agree "lanes r %s" "vbyte %s" "DIV i 4" { assumption } { assumption } }' % (nm, v, V(v), v, V(v))
    def thm(name, ctor, vars, hyps, call, model, ql, bound, prep, facts, pre=''):
        return '''theorem %s_ok: !%s %s. qin %s r h ==> %s ==> qagree (%s %s z c p nf vf %s) (go (Vector (%s)) R W r z c p h nf vf) mb r h
proof
  intro; %s
  have bd "!i. i < 16 ==> %s i < 256" { intro; unfold [%s_def]; %s }
  have e "setv r d (\\i. %s) = setv r d (\\i. vbyte (qpk0 (%s)) i)"
  { apply setv_eq; intro
    %s
    have q "vbyte (qpk0 (%s)) i = %s i" { apply qv_lane { assumption } { assumption } }
    simp [%s, q, %s_def] }
  unfold [%s_def]
  apply qfin_ok { assumption } { intro; simp [%s, qvw_def, e] }
qed''' % (name, vars, B, S, ' ==> '.join(hyps), name, call, S, ctor, pre, ql, ql.split()[0], bound, model, ql, prep, ql, ql, facts, ql.split()[0], name, SM)
    L.append('define qvadd4 (d:num) (n:num) (m:num) vn vm z c p nf vf %s = %s;' % (S, FIN % ('qadd4l vn vm', S)))
    L.append(thm('qvadd4', 'Vadd4 d n m', 'd n m', ['n < 32', 'm < 32'], 'd n m %s %s' % (V('n'), V('m')),
                 'vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r m) (DIV i 4)) 4294967296) i', 'qadd4l %s %s' % (V('n'), V('m')), 'apply vb4_small',
                 'have dl "DIV i 4 < 4" { apply div4_lt; assumption }\n    %s\n    %s' % (W4EQ('a1', 'n'), W4EQ('a2', 'm')), 'a1, a2', ln('n') + '; ' + ln('m')))
    L.append('define qveor (d:num) (n:num) (m:num) vn vm z c p nf vf %s = %s;' % (S, FIN % ('qeorl vn vm', S)))
    L.append(thm('qveor', 'Veor d n m', 'd n m', ['n < 32', 'm < 32'], 'd n m %s %s' % (V('n'), V('m')),
                 'vb4 (BXOR (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i', 'qeorl %s %s' % (V('n'), V('m')), 'apply vb4_small',
                 'have dl "DIV i 4 < 4" { apply div4_lt; assumption }\n    %s\n    %s' % (W4EQ('a1', 'n'), W4EQ('a2', 'm')), 'a1, a2', ln('n') + '; ' + ln('m')))
    L.append('define qvshl4 (d:num) (n:num) (k:num) vn z c p nf vf %s = %s;' % (S, FIN % ('qshl4l vn k', S)))
    L.append(thm('qvshl4', 'Vshl4 d n k', 'd n k', ['n < 32'], 'd n k %s' % V('n'),
                 'vb4 (MOD (vw4 (lanes r n) (DIV i 4) * pow2 k) 4294967296) i', 'qshl4l %s k' % V('n'), 'apply vb4_small',
                 'have dl "DIV i 4 < 4" { apply div4_lt; assumption }\n    %s' % W4EQ('a1', 'n'), 'a1', ln('n')))
    L.append('define qvsri4 (d:num) (n:num) (k:num) va vb z c p nf vf %s = %s;' % (S, FIN % ('qsri4l va vb k', S)))
    L.append(thm('qvsri4', 'Vsri4 d n k', 'd n k', ['d < 32', 'n < 32'], 'd n k %s %s' % (V('d'), V('n')),
                 'vb4 (pow2 k * DIV (vw4 (lanes r d) (DIV i 4)) (pow2 k) + DIV (vw4 (lanes r n) (DIV i 4)) (pow2 (DIFF 32 k))) i', 'qsri4l %s %s k' % (V('d'), V('n')), 'apply vb4_small',
                 'have dl "DIV i 4 < 4" { apply div4_lt; assumption }\n    %s\n    %s' % (W4EQ('a1', 'd'), W4EQ('a2', 'n')), 'a1, a2', ln('d') + '; ' + ln('n')))
    L.append('define qvext (d:num) (n:num) (m:num) (k:num) vn vm z c p nf vf %s = %s;' % (S, FIN % ('qextl vn vm k', S)))
    L.append(thm('qvext', 'Vext d n m k', 'd n m k', ['n < 32', 'm < 32'], 'd n m k %s %s' % (V('n'), V('m')),
                 'if i + k < 16 then MOD (lanes r n (i + k)) 256 else MOD (lanes r m (MOD (i + k) 16)) 256', 'qextl %s %s k' % (V('n'), V('m')),
                 'cases "i + k < 16" { have cc "i + k < 16" { assumption }; simp [cc]; apply mod256 } { have cc "~(i + k < 16)" { assumption }; simp [cc]; apply mod256 }',
                 'have a1 "(if i + k < 16 then MOD (lanes r n (i + k)) 256 else MOD (lanes r m (MOD (i + k) 16)) 256) = (if i + k < 16 then MOD (vbyte %s (i + k)) 256 else MOD (vbyte %s (MOD (i + k) 16)) 256)" { cases "i + k < 16" { have cc "i + k < 16" { assumption }; have x "lanes r n (i + k) = vbyte %s (i + k)" { apply ln; assumption }; simp [cc, x] } { have cc "~(i + k < 16)" { assumption }; have ml "MOD (i + k) 16 < 16" { apply m16 }; have x "lanes r m (MOD (i + k) 16) = vbyte %s (MOD (i + k) 16)" { apply lm; assumption }; simp [cc, x] } }' % (V('n'), V('m'), V('n'), V('m')),
                 'a1', ln('n') + '; ' + ln('m')))
    L.append('define qvinsh (d:num) (n:num) rn va z c p nf vf %s = %s;' % (S, FIN % ('qinshl va rn', S)))
    T = thm('qvinsh', 'Vinsh d n', 'd n', ['d < 32', 'n < 32'], 'd n (RG n %s) %s' % (XS, V('d')),
            'if i < 8 then lanes r d i else MOD (DIV (r n) (pow2 (8 * DIFF i 8))) 256', 'qinshl %s (r n)' % V('d'),
            'cases "i < 8" { have cc "i < 8" { assumption }; simp [cc]; apply vbyte_lt } { have cc "~(i < 8)" { assumption }; simp [cc]; apply mod256 }',
            'have a1 "lanes r d i = vbyte %s i" { apply ld; assumption }' % V('d'), 'a1',
            'note en qrg %s "r" "h" "n"; rewrite [en]; %s' % (QSG, ln('d')))
    L.append(T)
    L.append('define qvmovh (d:num) (n:num) vn z c p nf vf %s = qfin F T d (qhg vn) F 0 0 F 0 0 F 0 0 z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('''theorem qvmovh_ok: !d n %s. qin %s r h ==> n < 32 ==> qagree (qvmovh d n %s z c p nf vf %s) (go (Vector (Vmovh d n)) R W r z c p h nf vf) mb r h
proof
  intro; %s
  have a "hget r n = qhg %s" { unfold [hget_def, qhg_def]; %s; simp [%s] }
  unfold [qvmovh_def]
  apply qfin_ok { assumption } { intro; simp [%s, qwr_def, a] }
qed''' % (B, S, V('n'), S, ln('n'), V('n'), '; '.join('have bn%d "lanes r n %d = vbyte %s %d" { apply ln; arith }' % (i, i, V('n'), i) for i in range(8, 16)), ', '.join('bn%d' % i for i in range(8, 16)), SM))
    L.append('define qandl a b i = vb4 (BAND (vw4 (vbyte a) (DIV i 4)) (vw4 (vbyte b) (DIV i 4))) i;')
    L.append('define qvand (d:num) (n:num) (m:num) vn vm z c p nf vf %s = %s;' % (S, FIN % ('qandl vn vm', S)))
    L.append(thm('qvand', 'Vand d n m', 'd n m', ['n < 32', 'm < 32'], 'd n m %s %s' % (V('n'), V('m')),
                 'vb4 (BAND (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i', 'qandl %s %s' % (V('n'), V('m')), 'apply vb4_small',
                 'have dl "DIV i 4 < 4" { apply div4_lt; assumption }\n    %s\n    %s' % (W4EQ('a1', 'n'), W4EQ('a2', 'm')), 'a1, a2', ln('n') + '; ' + ln('m')))
    L.append('define qhil a b i = if vbyte b i < vbyte a i then 255 else 0;')
    L.append('define qvhi (d:num) (n:num) (m:num) vn vm z c p nf vf %s = %s;' % (S, FIN % ('qhil vn vm', S)))
    L.append(thm('qvhi', 'Vhi d n m', 'd n m', ['n < 32', 'm < 32'], 'd n m %s %s' % (V('n'), V('m')),
                 'if lanes r m i < lanes r n i then 255 else 0', 'qhil %s %s' % (V('n'), V('m')),
                 'cases "vbyte %s i < vbyte %s i" >> simp' % (V('m'), V('n')),
                 'have a1 "lanes r n i = vbyte %s i" { apply ln; assumption }\n    have a2 "lanes r m i = vbyte %s i" { apply lm; assumption }' % (V('n'), V('m')), 'a1, a2', ln('n') + '; ' + ln('m')))
    pair = 'MOD (DIV (MOD (%s (2 * i)) 256 + 256 * MOD (%s (2 * i + 1)) 256) 16) 256'
    L.append('define qshrnl a i = if i < 8 then %s else 0;' % (pair % ('vbyte a', 'vbyte a')))
    L.append('define qvshrn (d:num) (n:num) vn z c p nf vf %s = %s;' % (S, FIN % ('qshrnl vn', S)))
    L.append(thm('qvshrn', 'Vshrn d n', 'd n', ['n < 32'], 'd n %s' % V('n'),
                 'if i < 8 then %s else 0' % (pair % ('lanes r n', 'lanes r n')), 'qshrnl %s' % V('n'),
                 'cases "i < 8" { have cc "i < 8" { assumption }; simp [cc]; apply mod256 } { have cc "~(i < 8)" { assumption }; simp [cc] }',
                 'have a1 "(if i < 8 then %s else 0) = (if i < 8 then %s else 0)" { cases "i < 8" { have x "lanes r n (2 * i) = vbyte %s (2 * i)" { apply ln; arith }; have y "lanes r n (2 * i + 1) = vbyte %s (2 * i + 1)" { apply ln; arith }; simp [x, y] } { simp } }' % (pair % ('lanes r n', 'lanes r n'), pair % ('vbyte ' + V('n'), 'vbyte ' + V('n')), V('n'), V('n')),
                 'a1', ln('n')))
    return L


def vleaves():
    L = []
    QSG = ' '.join('"%s"' % x for x in S.split())
    VN = '(VG n %s)' % WS
    VM = '(VG m %s)' % WS
    SM = 'go_def, vgo_def, qmach_def, qwr_f, qvw_f, store_zero'
    def ln(v):
        return 'have l%s "!i. i < 16 ==> lanes r %s i = vbyte (VG %s %s) i" { apply qlanes %s "r" "h" "%s" { assumption } { assumption } }' % (v, v, v, WS, QSG, v)
    L.append('define qvmov (d:num) (n:num) vn z c p nf vf %s = qfin F T d (vbyte vn 0) F 0 0 F 0 0 F 0 0 z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvceq (d:num) (n:num) (m:num) vn vm z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qceq 16 vn vm) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvmn (d:num) (n:num) (m:num) vn vm z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qvmin 16 vn vm) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvminv (d:num) (n:num) vn z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qminv vn) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvldr w t (n:num) (m:num) rn rm z c p nf vf rl1 rh1 rl2 rh2 (wl1:num) (wh1:num) (wl2:num) (wh2:num) %s = if qrw w (WADD rn rm) rl1 rh1 rl2 rh2 then qfin (~qwinw w (WADD rn rm) mb) F 0 0 F 0 0 F 0 0 T t (qvl 16 0 w (WADD rn rm) mb %s) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s else qfin F F 0 0 F 0 0 F 0 0 F 0 0 z c p nf vf 0 0 0 0 0 0 %s;' % (S, MS, S, S))
    B = 'z c p nf vf R W %s r h' % S
    L.append("""theorem qvmov_ok: !d n %s. qin %s r h ==> n < 32 ==> qagree (qvmov d n %s z c p nf vf %s) (go (Vector (Vmov d n)) R W r z c p h nf vf) mb r h
proof
  intro; %s
  have a "lanes r n 0 = vbyte %s 0" { apply ln; arith }
  unfold [qvmov_def]
  apply qfin_ok { assumption } { intro; simp [%s, qwr_def, a] }
qed""" % (B, S, VN, S, ln('n'), VN, SM))
    for nm, ctor, lane, lem in [('qvceq', 'Vceq', 'if lanes r n i = lanes r m i then 255 else 0', 'qceq'), ('qvmn', 'Vmin', 'MIN (lanes r n i) (lanes r m i)', 'qvmin')]:
        L.append("""theorem %s_ok: !d n m %s. qin %s r h ==> n < 32 ==> m < 32 ==> qagree (%s d n m %s %s z c p nf vf %s) (go (Vector (%s d n m)) R W r z c p h nf vf) mb r h
proof
  intro; %s; %s
  have e "setv r d (\\i. %s) = setv r d (\\i. vbyte (%s 16 %s %s) i)"
  { apply setv_eq; intro
    have a1 "lanes r n i = vbyte %s i" { apply ln; assumption }
    have a2 "lanes r m i = vbyte %s i" { apply lm; assumption }
    have q "vbyte (%s 16 %s %s) i = %s" { apply %s_lane; assumption }
    simp [a1, a2, q] }
  unfold [%s_def]
  apply qfin_ok { assumption } { intro; simp [%s, qvw_def, e] }
qed""" % (nm, B, S, nm, VN, VM, S, ctor, ln('n'), ln('m'), lane, lem, VN, VM, VN, VM, lem, VN, VM,
          lane.replace('lanes r n i', 'vbyte %s i' % VN).replace('lanes r m i', 'vbyte %s i' % VM), lem, nm, SM))
    mv = 'MINV (lanes r n)'
    L.append("""theorem qvminv_ok: !d n %s. qin %s r h ==> n < 32 ==> qagree (qvminv d n %s z c p nf vf %s) (go (Vector (Vminv d n)) R W r z c p h nf vf) mb r h
proof
  intro; %s
  have mv "MINV (lanes r n) = qminv %s" { unfold [MINV_def, qminv_def]; %s; simp [%s] }
  have e "setv r d (\\i. if i = 0 then qminv %s else 0) = setv r d (\\i. vbyte (qminv %s) i)"
  { apply setv_eq; intro; rewrite [qminv_lane] }
  unfold [qvminv_def]
  apply qfin_ok { assumption } { intro; simp [%s, qvw_def, e] }
qed""" % (B, S, VN, S, ln('n'), VN, '; '.join('have b%d "lanes r n %d = vbyte %s %d" { apply ln; arith }' % (i, i, VN, i) for i in range(16)), ', '.join('b%d' % i for i in range(16)), VN, VN, SM))
    dgs = lambda v: '; '.join('have b%s%d "lanes r %s %d = vbyte (VG %s %s) %d" { apply l%s; arith }' % (v, i, v, i, v, WS, i, v) for i in range(8))
    dgl = lambda v: ', '.join('b%s%d' % (v, i) for i in range(8))
    L.append('define qvfmovx (d:num) (n:num) vn z c p nf vf %s = qfin F T d (qdg vn) F 0 0 F 0 0 F 0 0 z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvfmovd (d:num) (n:num) rn z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qd0 rn) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvfadd (d:num) (n:num) (m:num) vn vm z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qd0 (fadd (qdg vn) (qdg vm))) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append('define qvfmul (d:num) (n:num) (m:num) vn vm z c p nf vf %s = qfin F F 0 0 F 0 0 F 0 0 T d (qd0 (fmul (qdg vn) (qdg vm))) z c (WADD p 4) nf vf 0 0 0 0 0 0 %s;' % (S, S))
    L.append("""theorem qvfmovx_ok: !d n %s. qin %s r h ==> n < 32 ==> qagree (qvfmovx d n %s z c p nf vf %s) (go (Vector (Vfmovx d n)) R W r z c p h nf vf) mb r h
proof
  intro; %s
  have a "dget r n = qdg %s" { unfold [dget_def, qdg_def]; %s; simp [%s] }
  unfold [qvfmovx_def]
  apply qfin_ok { assumption } { intro; simp [%s, qwr_def, a] }
qed""" % (B, S, VN, S, ln('n'), VN, dgs('n'), dgl('n'), SM))
    L.append("""theorem qvfmovd_ok: !d n %s. qin %s r h ==> n < 32 ==> qagree (qvfmovd d n (RG n %s) z c p nf vf %s) (go (Vector (Vfmovd d n)) R W r z c p h nf vf) mb r h
proof
  intro
  note en qrg %s "r" "h" "n"
  rewrite [en]
  have e "setv r d (dput (r n)) = setv r d (\\i. vbyte (qd0 (r n)) i)" { apply setv_eq; intro; apply qd_lane }
  unfold [qvfmovd_def]
  apply qfin_ok { assumption } { intro; simp [%s, qvw_def, e] }
qed""" % (B, S, XS, S, QSG, SM))
    for nm, ctor, op in [('qvfadd', 'Vfadd', 'fadd'), ('qvfmul', 'Vfmul', 'fmul')]:
        L.append("""theorem %s_ok: !d n m %s. qin %s r h ==> n < 32 ==> m < 32 ==> qagree (%s d n m %s %s z c p nf vf %s) (go (Vector (%s d n m)) R W r z c p h nf vf) mb r h
proof
  intro; %s; %s
  have a "dget r n = qdg %s" { unfold [dget_def, qdg_def]; %s; simp [%s] }
  have b "dget r m = qdg %s" { unfold [dget_def, qdg_def]; %s; simp [%s] }
  have e "setv r d (dput (%s (qdg %s) (qdg %s))) = setv r d (\\i. vbyte (qd0 (%s (qdg %s) (qdg %s))) i)" { apply setv_eq; intro; apply qd_lane }
  unfold [%s_def]
  apply qfin_ok { assumption } { intro; simp [%s, qvw_def, a, b, e] }
qed""" % (nm, B, S, nm, VN, VM, S, ctor, ln('n'), ln('m'), VN, dgs('n'), dgl('n'), VM, dgs('m'), dgl('m'), op, VN, VM, op, VN, VM, nm, SM))
    A = '(WADD (r n) (r m))'
    RLs = 'rl1 rh1 rl2 rh2'
    WLs = 'wl1 wh1 wl2 wh2'
    T = """theorem qvldr_ok: !w t n m z c p nf vf @RL @WL @S r h. qin @S r h ==> n < 32 ==> m < 32 ==> qagree (qvldr w t n m (RG n @XS) (RG m @XS) z c p nf vf @RL @WL @S) (go (Vector (Vldr w t n m)) (qR @RL) (qR @WL) r z c p h nf vf) mb r h
proof
  intro
  note en qrg @Q "r" "h" "n"
  note em qrg @Q "r" "h" "m"
  rewrite [en, em]
  unfold [qvldr_def]
  apply qagree_if
  { intro
    have cr "!i. i < w ==> qR @RL (WADD @A i)" { rewrite [qrw_back]; assumption }
    apply qfin_ok { assumption }
    { intro
      have wn "!j. j < w ==> mb <= WADD @A j /\\ WADD @A j < mb + 32" { rewrite [qwinw_back]; simp_at h5; assumption }
      have mbl "!x. x < w ==> MB (DIFF (WADD @A x) mb) @MS < 256"
      { intro; note t qmbr @Q "r" "h" "DIFF (WADD @A x) mb"; have g "mb <= WADD @A x /\\ WADD @A x < mb + 32" { apply wn; assumption }
        have u "h (mb + DIFF (WADD @A x) mb) = MB (DIFF (WADD @A x) mb) @MS /\\ MB (DIFF (WADD @A x) mb) @MS < 256" { apply t; cases g; note d diff_spec "WADD @A x" "mb"; have u "WADD @A x = mb + DIFF (WADD @A x) mb" { apply d; assumption }; arith }
        cases u; assumption }
      have e "setv r t (\\i. if i < w then h (WADD @A i) else 0) = setv r t (\\i. vbyte (qvl 16 0 w @A mb @MS) i)"
      { apply setv_eq; intro
        have q0 "vbyte (qvl 16 0 w @A mb @MS) i = if 0 + i < w then MB (DIFF (WADD @A (0 + i)) mb) @MS else 0" { apply qvl_lane { assumption } { assumption } }
        have z0 "0 + i = i" { arith }
        have q "vbyte (qvl 16 0 w @A mb @MS) i = if i < w then MB (DIFF (WADD @A i) mb) @MS else 0" { unfold_at q0 [z0]; assumption }
        rewrite [q]
        cases "i < w"
        { have g "mb <= WADD @A i /\\ WADD @A i < mb + 32" { apply wn; assumption }
          have hb "h (WADD @A i) = MB (DIFF (WADD @A i) mb) @MS" { apply qbyte @Q "r" "h" "WADD @A i" { assumption } { unfold [qout_def]; cases g; arith } }
          have il "i < w" { assumption }
          simp [il, hb] }
        { have il "~(i < w)" { assumption }; simp [il] } }
      simp [@SM, qvw_def, cr, e] } }
  { intro; apply qfin_ok { assumption } { intro; have nc "~(!j. j < w ==> qR @RL (WADD @A j))" { rewrite [qrw_back]; assumption }; simp [@SM, nc] } }
qed"""
    for k, v in [('@RL', RLs), ('@WL', WLs), ('@XS', XS), ('@MS', MS), ('@SM', SM), ('@Q', QSG), ('@A', A), ('@S', S)]:
        T = T.replace(k, v)
    L.append(T)
    L += neon_leaves(S, WS, XS, QSG, SM, ln)
    return L
