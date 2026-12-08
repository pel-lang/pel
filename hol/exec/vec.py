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
    return L
