from core import *
from lem import lemmas


def finok():
    P = []
    P.append('theorem qfin_ok: !%s %s (r:num -> num) (h:num -> num) s.\n  qin %s r h ==> (~bad ==> s = qmach %s r h) ==> qagree (qfin %s %s) s mb r h' % (FP, S, S, FP[4:], FP, S))
    P.append('proof')
    P.append('  intro; unfold [qfin_def]')
    P.append('  cases "qbad %s"' % QB)
    P.append('  { rewrite [h3, cond_true, qagree_def] }')
    P.append('  { rewrite [h3, cond_false, qagree_def]')
    P.append('    unfold_at h3 [qbad_def]')
    P.append('    have nb "~bad" { intro; apply h3; left; assumption }')
    sel = ['right; ' * i + 'left' for i in range(1, 7)]
    sel[5] = ('right; ' * 6)[:-2]
    for i, (e, d) in enumerate([('e1', 'd1'), ('e2', 'd2'), ('e3', 'd3'), ('ve', 'vd')]):
        P.append('    have g%s "%s ==> %s < 32" { intro; contradiction; apply h3; %s; split { assumption } { arith } }' % (e, e, d, sel[i]))
    for i, (k, a) in enumerate([('k1', 'a1'), ('k2', 'a2')]):
        P.append('    have g%s "%s = 0 \\/ mb <= %s /\\ %s + %s <= mb + 32" { contradiction; apply h3; %s; assumption }' % (k, k, a, a, k, sel[4 + i]))
    P.append('    have es "s = qmach %s r h" { apply h2; assumption }' % FP[4:])
    P.append('    unfold_at h1 [qin_def]')
    P.append('    rewrite [es, qmach_def, qsame_def]')
    P.append('    conjs')
    for i in range(32):
        P.append('    { simp [qwr_pt, qvw_lo, g32_def, g8_def, qw1_def, h1] }')
    R3 = 'qwr (qwr (qwr (qvw r ve vd vv) e1 d1 v1) e2 d2 v2) e3 d3 v3'
    X = '(qvw r ve vd vv)'
    P.insert(-32 - 1, '    have f3 "!j. 32 <= j ==> %s j = %s j" { intro; have a1 "%s j = qwr (qwr %s e1 d1 v1) e2 d2 v2 j" { apply qw_hi >> assumption }; have a2 "qwr (qwr %s e1 d1 v1) e2 d2 v2 j = qwr %s e1 d1 v1 j" { apply qw_hi >> assumption }; have a3 "qwr %s e1 d1 v1 j = %s j" { apply qw_hi >> assumption }; rewrite [a1, a2, a3] }' % (R3, X, R3, X, X, X, X, X))
    for k in range(32):
        B = 64 + 16 * k
        P.append('    { intro; have u "%s (%d + i) = %s (%d + i)" { apply f3; arith }; rewrite [u]; cases "ve /\\ vd = %d" { simp [qvw_at%d, g32_def, g8_def, h1] } { simp [qvw_at%d, g32_def, g8_def, h1] } }' % (R3, B, X, B, k, k, k))
    P.append('    { simp } { simp } { simp } { simp } { simp }')
    for j in range(32):
        P.append('    { simp [store_pt, qnb_def, g32_def, g8_def, h1] }')
    P.append('    { intro; have u "%s i = %s i" { apply f3; cases h131 { arith } { arith } }; rewrite [u]; cases h131 { apply qvw_lo; arith } { apply qvw_far { assumption } { assumption } } }' % (R3, X))
    P.append("""    { intro; rewrite [store_pt, store_pt]
      have n2 "~(a2 <= q /\\ q < a2 + k2)" { intro; cases gk2 { arith } { cases h131 { arith } { arith } } }
      have n1 "~(a1 <= q /\\ q < a1 + k1)" { intro; cases gk1 { arith } { cases h131 { arith } { arith } } }
      rewrite [n1, n2, cond_false] } }""")

    P.append('qed')
    return '\n'.join(P)
