from base import *


def disj(var, lo, n):
    return ' \\/ '.join('%s = %d' % (var, i) for i in range(lo, n))


def split_cases(var, n, body):
    return 'cases c ' + ' '.join('{ have e "%s = %d" { assumption }; %s }' % (var, i, body) for i in range(n))


def pick_case(n):
    out = []
    for i in range(n - 1, 0, -1):
        sel = 'right; ' * i + ('left; ' if i < n - 1 else '')
        out.append('cases "y = %d" { %sassumption } { have l%d "y < %d" { arith }' % (i, sel, i, i))
    out.append('%sarith' % ('left; ' if n > 1 else ''))
    return ' '.join(out) + ' }' * (n - 1)


def regfile():
    X = xvars()
    T = tvars()
    Xu = xs(lambda i: '(if %d = d then x else x%d)' % (i, i), NR)
    Tu = xs(lambda i: '(if %d = d then t else t%d)' % (i, i), NR)
    out = []
    out.append('define gx n %s = %s;' % (xs(lambda i: '(x%d:num)' % i, NR), chain('n', [(i, 'x%d' % i) for i in range(NR - 1)], 'x%d' % (NR - 1))))
    out.append('define gt n %s = %s;' % (xs(lambda i: '(t%d:sx)' % i, NR), chain('n', [(i, 't%d' % i) for i in range(NR - 1)], 't%d' % (NR - 1))))
    out.append('theorem lt%d_cases: !y. y < %d ==> %s\nproof\n  intro\n  %s\nqed' % (NR, NR, disj('y', 0, NR), pick_case(NR)))
    out.append('''theorem gx_upd: !y d (x:num) %s. y < %d ==> gx y %s = (if y = d then x else gx y %s)
proof
  intro
  have c "%s" { apply lt%d_cases; assumption }
  %s
qed''' % (X, NR, Xu, X, disj('y', 0, NR), NR, split_cases('y', NR, 'simp [e, gx_def]')))
    out.append('''theorem gt_upd: !y d (t:sx) %s. y < %d ==> gt y %s = (if y = d then t else gt y %s)
proof
  intro
  have c "%s" { apply lt%d_cases; assumption }
  %s
qed''' % (T, NR, Tu, T, disj('y', 0, NR), NR, split_cases('y', NR, 'simp [e, gt_def]')))
    out.append('define rden e %s = \\y. if y < %d then vden e (gx y %s) (gt y %s) else erb e y;' % (regs_typed(), NR, X, T))
    Su = xs(lambda i: '(if %d = d then xn else x%d) (if %d = d then tn else t%d)' % (i, i, i, i), NR)
    Xn = xs(lambda i: '(if %d = d then xn else x%d)' % (i, i), NR)
    Tn = xs(lambda i: '(if %d = d then tn else t%d)' % (i, i), NR)
    out.append('''theorem rden_get: !e n %s. n < %d ==> rden e %s n = vden e (gx n %s) (gt n %s)
proof intro; have h "n < %d" { assumption }; unfold [rden_def]; simp [h] qed''' % (regs(), NR, regs(), X, T, NR))
    out.append('''theorem rden_set: !e d xn tn %s. d < %d ==> rden e %s = UPDATE (rden e %s) d (vden e xn tn)
proof
  intro; have dl "d < %d" { assumption }
  unfold [rden_def, UPDATE_def]; ext
  cases "x < %d"
  { have yl "x < %d" { assumption }
    have g1 "gx x %s = (if x = d then xn else gx x %s)" { apply gx_upd; assumption }
    have g2 "gt x %s = (if x = d then tn else gt x %s)" { apply gt_upd; assumption }
    rewrite [g1, g2]; cases "x = (d:num)" { have e "x = (d:num)" { assumption }; simp [e, yl, dl] } { have e "~(x = (d:num))" { assumption }; simp [e, yl] } }
  { have yl "~(x < %d)" { assumption }; have e "~(x = (d:num))" { intro; have q "x = (d:num)" { assumption }; have z "x < %d" { rewrite [q]; assumption }; absurd }; simp [e, yl] }
qed''' % (regs(), NR, Su, regs(), NR, NR, NR, Xn, X, Tn, T, NR, NR))
    return '\n\n'.join(out)


def rinit():
    I = xs(lambda i: '%d t%d' % (1 + 4 * i, i), NR)
    X = xs(lambda i: '%d' % (1 + 4 * i), NR)
    return '''theorem rden_init: !e %s. (!i. erb e i < WORD) ==> rden e %s = erb e
proof
  intro; have rb "!i. erb e i < WORD" { assumption }
  unfold [rden_def]; ext
  cases "x < %d"
  { have yl "x < %d" { assumption }; have c "%s" { apply lt%d_cases; assumption }
    have r "erb e x < WORD" { apply rb }
    %s }
  { have yl "~(x < %d)" { assumption }; simp [yl] }
qed''' % (tvars(), I, NR, NR, disj('x', 0, NR), NR,
          'cases c ' + ' '.join('{ have e "x = %d" { assumption }; have r2 "erb e %d < WORD" { apply rb }; simp [e, gx_def, gt_def, vden_def, sk_def, sa_def, so_def, vo_def]; apply mod_lt; assumption }' % (i, i) for i in range(NR)), NR)


def chunkdefs():
    C = chunks()
    out = []
    out.append('define mkp k a n s = if k = 0 then Ro a n s else if k = 1 then Mu a n s else if k = 2 then Wro a n s else Wmu a n s;')
    out.append('define cp e c b l q rest = if MOD c 8 = 4 then rest else Pcons (mkp (MOD c 8) (xval e b) (xval e l) (xseq e q)) rest;')
    body = 'Pend'
    for j in reversed(range(NC)):
        body = 'cp e c%d b%d l%d q%d (%s)' % (j, j, j, j, body)
    out.append('define cden e %s = %s;' % (chunks_typed(), body))
    wf = [('MOD c%d 8 <= 4' % j) for j in range(NC)] + [('(MOD c%d 8 = 4 ==> MOD c%d 8 = 4)' % (j, j + 1)) for j in range(NC - 1)]
    out.append('define cwf %s = (%s);' % (xs(lambda j: '(c%d:num)' % j, NC), ' /\\ '.join(wf)))
    out.append('define ckok e c b = (DIV c 8 = 0 \\/ erb e (DIFF (DIV c 8) 1) = xval e b);')
    for name, v, ty in [('gc', 'c', 'num'), ('gb', 'b', 'sx'), ('gl', 'l', 'sx'), ('gq', 'q', 'sx')]:
        out.append('define %s j %s = %s;' % (name, xs(lambda j: '(%s%d:%s)' % (v, j, ty), NC), chain('j', [(j, '%s%d' % (v, j)) for j in range(NC - 1)], '%s%d' % (v, NC - 1))))
    out.append('theorem lt%d_cases: !y. y < %d ==> %s\nproof\n  intro\n  %s\nqed' % (NC, NC, disj('y', 0, NC), pick_case(NC).replace('y', 'y')))
    cw = xs(lambda j: 'c%d' % j, NC)
    for j in range(NC):
        ne = ' '.join('have n%d "~(MOD c%d 8 = 4)" { %s }' % (i, i, 'assumption' if i == j else 'intro; have w "cwf %s" { assumption }; unfold_at w [cwf_def]; have m "MOD c%d 8 = 4" { assumption }; have o "MOD c%d 8 = 4" { auto }; absurd' % (cw, i, i + 1)) for i in range(j, -1, -1))
        nes = ', '.join('n%d' % i for i in range(j + 1))
        out.append('''theorem cnth%d: !e %s. cwf %s ==> ~(MOD c%d 8 = 4) ==> pnth (cden e %s) %d = mkp (MOD c%d 8) (xval e b%d) (xval e l%d) (xseq e q%d)
proof intro; %s; unfold [cden_def, cp_def]; simp [%s, pnth_def] qed''' % (j, C, cw, j, C, j, j, j, j, j, ne, nes))
        Cq = xs(lambda i: 'c%d b%d l%d %s' % (i, i, i, 'Q' if i == j else 'q%d' % i), NC)
        out.append('''theorem cset%d: !e Q %s. cwf %s ==> MOD c%d 8 = 1 ==> pset (cden e %s) %d (Mu (xval e b%d) (xval e l%d) (xseq e Q)) = cden e %s
proof intro; have k "MOD c%d 8 = 1" { assumption }; %s; unfold [cden_def, cp_def]; simp [%s, k, pset_def, mkp_def] qed''' % (j, C, cw, j, C, j, j, j, Cq, j, ne.replace('{ assumption }', '{ intro; have m "MOD c%d 8 = 4" { assumption }; have z "MOD c%d 8 = 1" { assumption }; arith }' % (j, j), 1) if True else ne, nes))
    return '\n\n'.join(out)
