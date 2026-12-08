from base import *
import exe

QT = '(Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool)'
FT = '(f:num -> instr)'
PARS = 'e f q U V Q'
PT = 'e %s q (U:num -> bool) (V:num -> bool) %s' % (FT, QT)


def CH():
    return chunks()


def RG():
    return regs()


def kcb():
    return xs(lambda j: 'c%d b%d' % (j, j), NC)


def wfc_s():
    return 'wfc e %s' % kcb()


def den_s(k, s):
    return 'den %s %s %s' % (PARS, k, s)


def semantics():
    out = []
    out.append('''theorem fines_regs: !s. fines s ==> !y. regs s y < WORD
proof
  intro1; intro
  use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have a "fines s" { assumption }
  unfold_at a [se, fines_def, fine_def]
  rewrite [se, regs_def]; apply h3
qed''')
    out.append('''theorem cn_regs: !f p r z c nf vf A Q. ((!y. r y < WORD) ==> tri f (cstn p r z c nf vf A) Q) ==> tri f (cstn p r z c nf vf A) Q
proof
  intro
  have t "(!y. r y < WORD) ==> tri f (cstn p r z c nf vf A) Q" { assumption }
  unfold [tri_def]; intro
  have a "cstn p r z c nf vf A s K D E" { assumption }
  unfold_at a [cstn_def, cst_def]
  have er "regs s = r" { assumption }
  have fr "!y. regs s y < WORD" { apply fines_regs; assumption }
  have x "!y. r y < WORD" { unfold_at fr [er]; assumption }
  have tt "tri f (cstn p r z c nf vf A) Q" { apply t; assumption }
  apply tri_at "f" "cstn p r z c nf vf A" "Q" >> { assumption | { unfold [cstn_def, cst_def]; conjs >> assumption } }
qed''')
    out.append('define ewf e = !i. erb e i < WORD;')
    out.append('define wfc e %s = (cwf %s /\\ %s);' % (xs(lambda j: '(c%d:num) (b%d:sx)' % (j, j), NC), xs(lambda j: 'c%d' % j, NC), ' /\\ '.join('ckok e c%d b%d' % (j, j) for j in range(NC))))
    out.append('define dsem %s k r z c nf vf xs kn = (xbool e kn ==> tri f (cstn (q + k) r z c nf vf (stars xs U V)) Q);' % PT)
    out.append('define den %s k %s = dsem %s k (rden e %s) (fden e zk zt (ezf e)) (fden e ck ct (ecf e)) (fden e ngk ngt (enf e)) (fden e ovk ovt (evf e)) (cden e %s) kn;' % (PT, state_typed(), PARS, RG(), CH()))
    out.append('primrec rapp: (!e r. rapp RNil e r = r) /\\ (!y s l e r. rapp (RCons y s l) e r = UPDATE (rapp l e r) y (xval e s));')
    out.append('''theorem rapp_rc_at: !y x t l e r j. rapp (rc y x t l) e r j = (if j = y /\\ ~(x = 1 + 4 * y) then xval e (sxof x t) else rapp l e r j)
proof intro; unfold [rc_def]; cases "x = 1 + 4 * y" { have h "x = 1 + 4 * y" { assumption }; simp [h] } { have h "~(x = 1 + 4 * y)" { assumption }; simp [h, rapp_def, UPDATE_def] } qed''')
    rl = exe.rlist()
    cs = []
    for j in range(NR):
        cs.append('{ have e "x = %d" { assumption }; rewrite [e]; simp [gx_def, gt_def, rapp_rc_at, rapp_def]; cases "x%d = %d" { have h "x%d = %d" { assumption }; simp [h, vden_def, sk_def, sa_def, so_def, vo_def] } { have h "~(x%d = %d)" { assumption }; simp [h, sxof_ok] } }' % (j, j, 1 + 4 * j, j, 1 + 4 * j, j, 1 + 4 * j))
    nes = '; '.join('have n%d "~(x = %d)" { arith }' % (j, j) for j in range(NR))
    out.append('''theorem rden_rl: !e %s. rden e %s = rapp (%s) e (erb e)
proof
  intro; unfold [rden_def]; ext
  cases "x < %d"
  { have yl "x < %d" { assumption }; have c "%s" { apply lt%d_cases; assumption }
    cases c %s }
  { have yl "~(x < %d)" { assumption }; %s; simp [yl, rapp_rc_at, rapp_def, %s] }
qed''' % (regs(), regs(), rl, NR, NR, ' \\/ '.join('x = %d' % j for j in range(NR)), NR, ' '.join(cs), NR, nes, ', '.join('n%d' % j for j in range(NR))))
    for n, v in [('fzk', 'a'), ('fzt', 'b'), ('fck', 'c'), ('fct', 'd'), ('fnk', 'm'), ('fnt', 'n'), ('fvk', 'o'), ('fvt', 'w')]:
        out.append('primrec %s: (!a b c d m n o w. %s (FL a b c d m n o w) = %s);' % (n, n, v))
    out.append('primrec chp: (!a b c d j. chp (CS a b c d) j = %s);' % chain('j', [(0, 'a'), (1, 'b'), (2, 'c')], 'd'))
    for n, v in [('chc', 'a'), ('chb', 'b'), ('chl', 'c'), ('chq', 'd')]:
        out.append('primrec %s: (!a b c d. %s (CH a b c d) = %s);' % (n, n, v))
    sel = '(rapp g e (erb e)) (fden e (fzk fl) (fzt fl) (ezf e)) (fden e (fck fl) (fct fl) (ecf e)) (fden e (fnk fl) (fnt fl) (enf e)) (fden e (fvk fl) (fvt fl) (evf e)) (cden e %s)' % ' '.join('(chc (chp cs %d)) (chb (chp cs %d)) (chl (chp cs %d)) (chq (chp cs %d))' % (j, j, j, j) for j in range(NC))
    out.append('''primrec oks:
  (!r k g fl cs kn e %s q U V %s. oks (Stop r k g fl cs kn) e f q U V Q <=> dsem %s k %s kn) /\\
  (!a b t e %s q U V %s. oks (Need a b t) e f q U V Q <=> (xbool e a ==> xbool e b) /\\ oks t e f q U V Q) /\\
  (!s t e %s q U V %s. oks (Fork s t) e f q U V Q <=> oks s e f q U V Q /\\ oks t e f q U V Q);''' % (FT, QT, PARS, sel, FT, QT, FT, QT))
    out.append('''theorem oks_stp: !r k %s %s. oks (stp r k %s) %s <=> %s
proof intro; unfold [stp_def, oks_def, fzk_def, fzt_def, fck_def, fct_def, fnk_def, fnt_def, fvk_def, fvt_def, chp_def, chc_def, chb_def, chl_def, chq_def, den_def, rden_rl]; simp [] qed''' % (state(), PT.replace('e ', 'e ', 1), state(), PARS, den_s('k', state())))
    return '\n\n'.join(out)


def nextlemmas():
    out = []
    X = xvars()
    T = tvars()
    Su = xs(lambda i: '(if %d = d then xn else x%d) (if %d = d then tn else t%d)' % (i, i, i, i), NR)
    Xn = xs(lambda i: '(if %d = d then xn else x%d)' % (i, i), NR)
    Tn = xs(lambda i: '(if %d = d then tn else t%d)' % (i, i), NR)
    out.append('''theorem rden_keep: !e d xn tn %s. ~(d < %d) ==> rden e %s = rden e %s
proof
  intro; have dl "~(d < %d)" { assumption }
  unfold [rden_def]; ext
  cases "x < %d"
  { have yl "x < %d" { assumption }
    have g1 "gx x %s = (if x = d then xn else gx x %s)" { apply gx_upd; assumption }
    have g2 "gt x %s = (if x = d then tn else gt x %s)" { apply gt_upd; assumption }
    have e "~(x = (d:num))" { intro; arith }
    rewrite [g1, g2]; simp [e] }
  { have yl "~(x < %d)" { assumption }; simp [yl] }
qed''' % (regs(), NR, Su, regs(), NR, NR, NR, Xn, X, Tn, T, NR))
    i = 'i'
    nxt = exe.next_state(i)
    nregs = xs(lambda j: '(if %d = dst i then rx i %s else x%d) (if %d = dst i then rt i %s else t%d)' % (j, state(), j, j, state(), j), NR)
    nch = xs(lambda j: 'c%d b%d l%d (nq %d i %s)' % (j, j, j, j, state()), NC)
    rhs = 'dsem %s k (if dst i < %d then UPDATE (rden e %s) (dst i) (vden e (rx i %s) (rt i %s)) else rden e %s) (fden e (nzk i %s) (nzt i %s) (ezf e)) (fden e (nck i %s) (nct i %s) (ecf e)) (fden e (nngk i %s) (nngt i %s) (enf e)) (fden e (novk i %s) (novt i %s) (evf e)) (cden e %s) (nkn i %s)' % (
        PARS, NR, regs(), state(), state(), regs(), state(), state(), state(), state(), state(), state(), state(), state(), nch, state())
    out.append('''theorem den_next: !%s k i %s. %s <=> %s
proof
  intro; unfold [den_def]
  cases "dst i < %d"
  { have d "dst i < %d" { assumption }
    have r "rden e %s = UPDATE (rden e %s) (dst i) (vden e (rx i %s) (rt i %s))" { apply rden_set; assumption }
    rewrite [r]; simp [d] }
  { have d "~(dst i < %d)" { assumption }
    have r "rden e %s = rden e %s" { apply rden_keep; assumption }
    rewrite [r]; simp [d] }
qed''' % (PT, state_typed(), den_s('k', nxt), rhs, NR, NR, nregs, regs(), state(), state(), NR, nregs, regs()))
    out.append('define cont m (cd:num -> num) kk %s = if MOD (cd kk) 2 = 1 then stp 2 kk %s else srun m cd (cd kk) kk %s;' % (state_typed(), state(), state()))
    out.append('''theorem srun_suc: !m cd w k %s. srun (SUC m) cd w k %s = %s
proof intro; rewrite [srun_def]; unfold [cont_def] qed''' % (state(), state(), exe.body(None)))
    return '\n\n'.join(out)


def step_head(tag, extra=''):
    nxt = exe.next_state('i')
    return '!%s k i %s. ewf e ==> itg i = %d ==> sok i %s ==> f (q + k) = idec i ==> q + k + 4 < WORD ==> q + snk i k %s < WORD ==> %s%s ==> %s' % (
        PT, state_typed(), tag, state(), state(), extra, den_s('(snk i k %s)' % state(), nxt), den_s('k', state()))


def facts(tag, ins, nk, d, flags, regv=None, keepq=True):
    S = state()
    out = ['intro', 'have tg "itg i = %d" { assumption }' % tag,
           'have ew "!i. erb e i < WORD" { have w "ewf e" { assumption }; unfold_at w [ewf_def]; assumption }',
           'have sw "sok i %s" { assumption }; simp_at sw [sok_def, tg]' % S,
           'have di "idec i = %s" { simp [idec_def, tg] }' % ins,
           'have fd "f (q + k) = %s" { have w "f (q + k) = idec i" { assumption }; unfold_at w [di]; assumption }' % ins,
           'have ds "dst i = %s" { simp [dst_def, tg] }' % d, 'have f64 "64 < 16 <=> F" { simp [] }']
    names = ['ds']
    if nk:
        out.append('have nk "snk i k %s = %s" { simp [snk_def, tg] }' % (S, nk))
        names.append('nk')
    for n, v in zip(['nzk', 'nzt', 'nck', 'nct', 'nngk', 'nngt', 'novk', 'novt'], flags):
        out.append('have %s "%s i %s = %s" { simp [%s_def, tg] }' % (n, n, S, v, n))
        names.append(n)
    if keepq:
        for j in range(NC):
            out.append('have nq%d "nq %d i %s = q%d" { simp [nq_def, tg, gq_def] }' % (j, j, S, j))
            names.append('nq%d' % j)
        out.append('have kn "nkn i %s = kn" { simp [nkn_def, tg] }' % S)
        names.append('kn')
    if regv:
        rxv, rtv, val, proof = regv
        out.append('have rv "vden e (rx i %s) (rt i %s) = %s" { have a "rx i %s = %s" { simp [rx_def, tg] }; have b "rt i %s = %s" { simp [rt_def, tg] }; rewrite [a, b]; %s }' % (S, S, val, S, rxv, S, rtv, proof))
        names.append('rv')
    return out, names


def rget(n):
    return 'have g%s "rden e %s (%s) = vden e (gx (%s) %s) (gt (%s) %s)" { apply rden_get; assumption }' % (n.replace(' ', '').replace('if', ''), regs(), n, n, xvars(), n, tvars())


def gname(n):
    return 'g' + n.replace(' ', '').replace('if', '')


def R(n):
    return 'rden e %s (%s)' % (regs(), n)


def G(n):
    return '(gx (%s) %s)' % (n, xvars())


def Tt(n):
    return '(gt (%s) %s)' % (n, tvars())


def finish(names, extra_rules, rule_apply):
    out = ['have nx "%s" { assumption }' % den_s('(snk i k %s)' % state(), exe.next_state('i')),
           'unfold_last [den_next]',
           'unfold_last [%s, cond_true, cond_false, dsem_def]' % ', '.join(names + (extra_rules or ['f64'])),
           'unfold [den_def]; unfold [dsem_def]; intro',
           rule_apply]
    return out


CLOSE = '{ { apply nx; assumption } | assumption | { apply wadd_small >> arith } | { simp [] } }'


def regop(tag, ins, rule, rxv, rtv, val, rproof, args):
    S = state()
    pre, names = facts(tag, ins, 'k + 4', 'if1 i', ['zk', 'zt', 'ck', 'ct', 'ngk', 'ngt', 'ovk', 'ovt'], (rxv, rtv, val, rproof))
    pre.append('have dl "if1 i < %d <=> T" { have w "if1 i < %d" { assumption }; simp [w] }' % (NR, NR))
    body = pre + finish(names, ['dl'], 'apply %s "%s" "q + (k + 4)" "f" "q + k" %s >> %s' % (rule, val, args, CLOSE))
    return 'theorem step_%d: %s\nproof\n  %s\nqed' % (tag, step_head(tag), '\n  '.join(body))


def steps():
    out = []
    out.append('''theorem wtgt: !q k o. q + MOD (k + o) WORD < WORD ==> WADD (q + k) o = q + MOD (k + o) WORD
proof
  intro
  have d "k + o = WORD * DIV (k + o) WORD + MOD (k + o) WORD /\\ MOD (k + o) WORD < WORD" { apply div_mod; apply word_pos }
  unfold [WADD_def]
  apply arith_mod "q + k + o" "WORD" "DIV (k + o) WORD" "q + MOD (k + o) WORD" >> { { cases d; have m "DIV (k + o) WORD * WORD = WORD * DIV (k + o) WORD" { apply arith_mult_comm }; rewrite [m]; arith } | assumption }
qed''')
    g2, g3 = rget('if2 i'), rget('if3 i')
    out.append(regop(1, 'Movz (if1 i) (if3 i)', 'cn_movz', 'sm 0 0 (if3 i)', 'Sl 0', 'if3 i', 'apply vden_lit', '"if1 i" "if3 i"'))
    out.append(regop(2, 'Mov (if1 i) (if2 i)', 'cn_mov', G('if2 i'), Tt('if2 i'), R('if2 i'), '%s; rewrite [%s]' % (g2, gname('if2 i')), '"if1 i" "if2 i"'))
    vs = lambda op: 'vaddx' if op == 'WADD' else 'vsubx'
    vt = lambda op: 'vaddt' if op == 'WADD' else 'vsubt'
    okl = lambda op: 'vadd_ok' if op == 'WADD' else 'vsub_ok'
    for tag, nm, op, rule in [(3, 'Add', 'WADD', 'cn_add'), (5, 'Sub', 'WSUB', 'cn_sub')]:
        out.append(regop(tag, '%s (if1 i) (if2 i) (if3 i)' % nm, rule, '%s %s %s' % (vs(op), G('if2 i'), G('if3 i')),
                         '%s %s %s %s %s' % (vt(op), G('if2 i'), Tt('if2 i'), G('if3 i'), Tt('if3 i')),
                         '%s (%s) (%s)' % (op, R('if2 i'), R('if3 i')),
                         '%s; %s; rewrite [%s, %s]; apply %s; assumption' % (g2, g3, gname('if2 i'), gname('if3 i'), okl(op)), '"if1 i" "if2 i" "if3 i"'))
    for tag, nm, op, rule in [(4, 'Addi', 'WADD', 'cn_addi'), (6, 'Subi', 'WSUB', 'cn_subi')]:
        out.append(regop(tag, '%s (if1 i) (if2 i) (if3 i)' % nm, rule, '%s %s (sm 0 0 (if3 i))' % (vs(op), G('if2 i')),
                         '%s %s %s (sm 0 0 (if3 i)) (Sl 0)' % (vt(op), G('if2 i'), Tt('if2 i')),
                         '%s (%s) (if3 i)' % (op, R('if2 i')),
                         '%s; rewrite [%s]; have l "vden e (sm 0 0 (if3 i)) (Sl 0) = if3 i" { apply vden_lit }; rewrite [%s, l]; apply %s; assumption' % (g2, gname('if2 i'), okl(op).replace('_ok', '_ok'), okl(op)) if False else
                         '%s; have v "%s = %s (vden e %s %s) (vden e (sm 0 0 (if3 i)) (Sl 0))" { apply %s; assumption }; have l "vden e (sm 0 0 (if3 i)) (Sl 0) = if3 i" { apply vden_lit }; rewrite [v, l, %s]' % (
                             g2, 'vden e (%s %s (sm 0 0 (if3 i))) (%s %s %s (sm 0 0 (if3 i)) (Sl 0))' % (vs(op), G('if2 i'), vt(op), G('if2 i'), Tt('if2 i')), op, G('if2 i'), Tt('if2 i'), okl(op), gname('if2 i')),
                         '"if1 i" "if2 i" "if3 i"'))
    return '\n\n'.join(out)


def cmpstep():
    S = state()
    G1, G2, T1, T2 = G('if1 i'), G('if2 i'), Tt('if1 i'), Tt('if2 i')
    zk, zt, ck, ct = 'czk %s %s' % (G1, G2), 'czt %s %s %s %s' % (G1, T1, G2, T2), 'cck %s %s' % (G1, G2), 'cct %s %s %s %s' % (G1, T1, G2, T2)
    pre, names = facts(7, 'Cmp (if1 i) (if2 i)', 'k + 4', '64', [zk, zt, ck, ct, '2', 'Cng (sxof %s %s) (sxof %s %s)' % (G1, T1, G2, T2), '2', 'Cov (sxof %s %s) (sxof %s %s)' % (G1, T1, G2, T2)])
    pre += [rget('if1 i'), rget('if2 i')]
    z1 = 'fden e (%s) (%s) (ezf e)' % (zk, zt)
    c1 = 'fden e (%s) (%s) (ecf e)' % (ck, ct)
    n1 = 'fden e 2 (Cng (sxof %s %s) (sxof %s %s)) (enf e)' % (G1, T1, G2, T2)
    v1 = 'fden e 2 (Cov (sxof %s %s) (sxof %s %s)) (evf e)' % (G1, T1, G2, T2)
    body = pre + finish(names, [], 'apply cn_cmp "%s" "%s" "%s" "%s" "q + (k + 4)" "f" "q + k" "if1 i" "if2 i" >> { { apply nx; assumption } | assumption | { apply wadd_small >> arith } | { rewrite [czk_ok, cck_ok, %s, %s] } | { rewrite [fden_op, xbool_rules, sxof_ok, %s, %s] } }' % (z1, c1, n1, v1, gname('if1 i'), gname('if2 i'), gname('if1 i'), gname('if2 i')))
    return 'theorem step_7: %s\nproof\n  %s\nqed' % (step_head(7), '\n  '.join(body))


def gostep():
    S = state()
    pre, names = facts(12, 'Branch (if3 i)', 'stg i k', '64', ['zk', 'zt', 'ck', 'ct', 'ngk', 'ngt', 'ovk', 'ovt'])
    pre.append('have pt "q + MOD (k + if3 i) WORD < WORD" { have w "q + snk i k %s < WORD" { assumption }; unfold_at w [nk, stg_def]; assumption }' % S)
    body = pre + finish(names, [], 'apply cn_branch "q + stg i k" "f" "q + k" "if3 i" >> { { apply nx; assumption } | assumption | { unfold [stg_def]; apply wtgt; assumption } }')
    return 'theorem step_12: %s\nproof\n  %s\nqed' % (step_head(12), '\n  '.join(body))


BR = {
    8: ('Bne (if3 i)', 'cn_bne', 'zk', 'fden e zk zt (ezf e)', 'p1'),
    9: ('Blo (if3 i)', 'cn_blo', 'ck', 'fden e ck ct (ecf e)', 'p1'),
    10: ('Bhs (if3 i)', 'cn_bhs', 'ck', 'fden e ck ct (ecf e)', 'pt'),
    11: ('Cbz (if1 i) (if3 i)', 'cn_cbz', None, None, 'pt'),
}


def brstep(tag):
    S = state()
    ins, rule, fv, P, adest = BR[tag]
    pre, names = facts(tag, ins, None, '64', ['zk', 'zt', 'ck', 'ct', 'ngk', 'ngt', 'ovk', 'ovt'])
    pre.append('have sf "~sfk i %s" { assumption }; simp_at sf [sfk_def, tg]' % S)
    G1, T1 = G('if1 i'), Tt('if1 i')
    if tag == 11:
        P = '%s = 0' % R('if1 i')
        pre.append(rget('if1 i'))
        pre.append('have sx "sk %s = 0" { assumption }' % G1)
        pre.append('have vx "vden e %s %s = so %s" { apply vden_x0; assumption }' % (G1, T1, G1))
        test = 'so %s = 0' % G1
        prove_p = 'rewrite [%s, vx]; assumption' % gname('if1 i')
        nk_true = 'stg i k'
    else:
        test = '%s = 1' % fv
        prove_p = 'simp [fden_def, ch]'
        nk_true = 'stg i k' if tag == 10 else 'k + 4'
    nk_false = 'k + 4' if nk_true == 'stg i k' else 'stg i k'
    args = '"f" "q + k" "if1 i" "if3 i"' if tag == 11 else '"f" "q + k" "if3 i"'
    p1, pt = 'q + (k + 4)', 'q + stg i k'
    cases = []
    for holds in [True, False]:
        dest = nk_true if holds else nk_false
        c = ['have ch "%s%s" { %s }' % ('' if holds else '~', test, 'assumption' if holds or tag == 11 else 'assumption'),
             'have nk "snk i k %s = %s" { simp [snk_def, tg, ch] }' % (S, dest)]
        if tag != 11 and not holds:
            c[0] = 'have ch "~(%s)" { assumption }' % test
            c.append('have c0 "%s = 0" { arith }' % fv)
            pp = 'simp [fden_def, c0]'
        elif tag == 11 and not holds:
            c[0] = 'have ch "~(%s)" { assumption }' % test
            pp = prove_p
        else:
            pp = prove_p
        c.append('have pp "%s%s" { %s }' % ('' if holds else '~', P if holds else '(%s)' % P, pp))
        if dest == 'stg i k':
            c.append('have pt "q + MOD (k + if3 i) WORD < WORD" { have w "q + snk i k %s < WORD" { assumption }; unfold_at w [nk, stg_def]; assumption }' % S)
            q1, qt = 'WADD (q + k) 4', pt
        else:
            q1, qt = p1, 'WADD (q + k) (if3 i)'
        c += finish(names + ['nk'], [], 'apply %s "%s" "%s" %s >> { { intro; apply nx; assumption } | { intro; absurd } | assumption | { apply wadd_small >> arith } | { unfold [stg_def]; apply wtgt; assumption } | { simp [] } }' % (rule, q1, qt, args))
        cases.append('{ ' + '\n    '.join(c) + ' }')
    body = pre + ['cases "%s"\n  %s' % (test, '\n  '.join(cases))]
    return 'theorem step_%d: %s\nproof\n  %s\nqed' % (tag, step_head(tag, '~sfk i %s ==> ' % S), '\n  '.join(body))


def more_steps():
    return '\n\n'.join([cmpstep(), gostep()] + [brstep(t) for t in (8, 9, 10, 11)])


def fork_head(tag):
    S = state()
    st = exe.with_kn('(Cand kn (sfc i %s))' % S)
    sn = exe.with_kn('(Cand kn (Cnot (sfc i %s)))' % S)
    return '!%s k i %s. ewf e ==> itg i = %d ==> sok i %s ==> sfk i %s ==> f (q + k) = idec i ==> q + k + 4 < WORD ==> q + stg i k < WORD ==> %s ==> %s ==> %s' % (
        PT, state_typed(), tag, S, S, den_s('(stg i k)', st), den_s('(k + 4)', sn), den_s('k', S))


FK = {
    8: ('Bne (if3 i)', 'cn_bne', '~fden e zk zt (ezf e)', 'Cnot (if zk = 2 then zt else Cz)', 'zk'),
    9: ('Blo (if3 i)', 'cn_blo', '~fden e ck ct (ecf e)', 'Cnot (if ck = 2 then ct else Cc)', 'ck'),
    10: ('Bhs (if3 i)', 'cn_bhs', 'fden e ck ct (ecf e)', 'if ck = 2 then ct else Cc', 'ck'),
    11: ('Cbz (if1 i) (if3 i)', 'cn_cbz', None, None, None),
}


def forkstep(tag):
    S = state()
    ins, rule, taken, sfc, fv = FK[tag]
    G1, T1 = G('if1 i'), Tt('if1 i')
    out = ['intro', 'have tg "itg i = %d" { assumption }' % tag,
           'have di "idec i = %s" { simp [idec_def, tg] }' % ins,
           'have fd "f (q + k) = %s" { have w "f (q + k) = idec i" { assumption }; unfold_at w [di]; assumption }' % ins,
           'have sw "sok i %s" { assumption }; simp_at sw [sok_def, tg]' % S,
           'have sf "sfk i %s" { assumption }; simp_at sf [sfk_def, tg]' % S]
    if tag == 11:
        taken = '%s = 0' % R('if1 i')
        out.append(('have sc "xbool e (sfc i %s) <=> %s" { ' % (S, taken)) + rget('if1 i') + ('; have a "sfc i %s = Ceq (sxof %s %s) (Sl 0)" { simp [sfc_def, tg] }; rewrite [a, xbool_rules, sxof_ok, xval_rules, %s] }' % (S, G1, T1, gname('if1 i'))))
    else:
        out.append(('have sc "xbool e (sfc i %s) <=> %s" { have a "sfc i %s = %s" { simp [sfc_def, tg] }; rewrite [a]; cases "%s = 2" '
                    '{ have h "%s = 2" { assumption }; simp [h, xbool_rules, fden_def] } '
                    '{ have h "~(%s = 2)" { assumption }; have h0 "~(%s = 0)" { arith }; have h1 "~(%s = 1)" { arith }; simp [h, h0, h1, xbool_rules, fden_def] } }') % (
            S, taken, S, sfc, fv, fv, fv, fv, fv))
    out.append('have pt "q + MOD (k + if3 i) WORD < WORD" { have w "q + stg i k < WORD" { assumption }; unfold_at w [stg_def]; assumption }')
    st = exe.with_kn('(Cand kn (sfc i %s))' % S)
    sn = exe.with_kn('(Cand kn (Cnot (sfc i %s)))' % S)
    out.append('have nt "%s" { assumption }; unfold_last [den_def]' % den_s('(stg i k)', st))
    out.append('have nf "%s" { assumption }; unfold_last [den_def]' % den_s('(k + 4)', sn))
    out.append('unfold [den_def]; unfold [dsem_def]; intro')
    args = '"f" "q + k" "if1 i" "if3 i"' if tag == 11 else '"f" "q + k" "if3 i"'
    out.append(('apply %s "q + (k + 4)" "q + stg i k" %s >> { assumption | { apply wadd_small >> arith } | { unfold [stg_def]; apply wtgt; assumption } | '
                '{ intro; apply dsem_add "sfc i %s" "e" "kn" >> { assumption | { simp [xbool_rules, sc] } } } | '
                '{ intro; apply dsem_add "Cnot (sfc i %s)" "e" "kn" >> { assumption | { simp [xbool_rules, sc] } } } }') % (rule, args, S, S))
    return 'theorem fork_%d: %s\nproof\n  %s\nqed' % (tag, fork_head(tag), '\n  '.join(out))


def forks():
    out = ['''theorem dsem_add: !b e kn f q U V Q k r z c nf vf xs. dsem e f q U V Q k r z c nf vf xs (Cand kn b) ==> xbool e kn ==> xbool e b ==> tri f (cstn (q + k) r z c nf vf (stars xs U V)) Q
proof intro; have d "dsem e f q U V Q k r z c nf vf xs (Cand kn b)" { assumption }; unfold_last [dsem_def, xbool_rules]; apply d; conjs >> assumption qed''']
    out += [forkstep(t) for t in (8, 9, 10, 11)]
    return '\n\n'.join(out)


def memlemmas():
    out = []
    vo = '''have vv "vo a o = a + o" { unfold [vo_def]; cases "o = 0" { have h "o = 0" { assumption }; simp [h] } { have h "~(o = 0)" { assumption }; simp [h]; apply wadd_small >> arith } }
    have ad "r b + r x = a + (o + v)" { have rr "r b = vo a o /\\ r x = v \\/ r x = vo a o /\\ r b = v" { assumption }; cases rr { arith } { arith } }'''
    out.append('''theorem rs_ldrb: !k a n s o v p1 f p t b x r z c nf vf xs U V Q. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \\/ pnth xs k = Ro a n s) ==> (r b = vo a o /\\ r x = v \\/ r x = vo a o /\\ r b = v) ==> o + v < n ==>
  (sq_at s (o + v) < 256 ==> tri f (cstn p1 (UPDATE r t (sq_at s (o + v))) z c nf vf (stars xs U V)) Q) ==> tri f (cstn p r z c nf vf (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \\/ pnth xs k = Ro a n s" { assumption }
  have lt "o + v < n" { assumption }
  apply cn_know "f" "p" "r" "z" "c" "nf" "vf" "stars xs U V" "Q" "a + n < WORD"
  { intro; have rd "a + n < WORD /\\ (D (a + 0) \\/ E (a + 0)) /\\ h (a + 0) = sq_at s 0" { apply stars_rd "xs" "k" "a" "n" "s" "0" "U" "V" "D" "E" "h" >> { assumption | arith } }; cases rd; assumption }
  { intro
    %s
    apply cn_ldrb "k" "a" "n" "s" "o + v" "p1" "f" "p" "t" "b" "x" >> assumption }
qed''' % vo)
    out.append('''theorem rs_strb: !k a n s o v ys p1 f p t b x r z c nf vf xs U V Q. f p = Strb t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> (r b = vo a o /\\ r x = v \\/ r x = vo a o /\\ r b = v) ==> o + v < n ==> pset xs k (Mu a n (sq_put s (o + v) (MOD (r t) 256))) = ys ==>
  tri f (cstn p1 r z c nf vf (stars ys U V)) Q ==> tri f (cstn p r z c nf vf (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s" { assumption }
  have lt "o + v < n" { assumption }
  apply cn_know "f" "p" "r" "z" "c" "nf" "vf" "stars xs U V" "Q" "a + n < WORD"
  { intro; have rd "a + n < WORD /\\ (D (a + 0) \\/ E (a + 0)) /\\ h (a + 0) = sq_at s 0" { apply stars_rd "xs" "k" "a" "n" "s" "0" "U" "V" "D" "E" "h" >> { assumption | arith | { left; assumption } } }; cases rd; assumption }
  { intro
    %s
    apply cn_strb "k" "a" "n" "s" "o + v" "ys" "p1" "f" "p" "t" "b" "x" >> assumption }
qed''' % vo)
    C = xs(lambda j: 'c%d' % j, NC)
    for side, reg in [(0, 'if2 i'), (1, 'if3 i')]:
        cond = 'sk %s = 1 /\\ fch k (sa %s + 1) %s < %d' % (G(reg), G(reg), C, NC)
        c0 = 'sk %s = 1 /\\ fch k (sa %s + 1) %s < %d' % (G('if2 i'), G('if2 i'), C, NC)
        c1 = 'sk %s = 1 /\\ fch k (sa %s + 1) %s < %d' % (G('if3 i'), G('if3 i'), C, NC)
        if side == 0:
            pf = 'cases "%s" { conjs >> assumption } { have h "~(%s)" { assumption }; cases "%s" { have h2 "%s" { conjs >> assumption }; simp_at w [h, h2] } { have h2 "~(%s)" { assumption }; simp_at w [h, h2] } }' % (c0, c0, c1, c1, c1)
        else:
            pf = 'cases "%s" { have h "%s" { conjs >> assumption }; simp_at w [h] } { have h "~(%s)" { assumption }; cases "%s" { conjs >> assumption } { have h2 "~(%s)" { assumption }; simp_at w [h, h2] } }' % (c0, c0, c0, c1, c1)
        out.append('''theorem lside_%d: !k i %s. lside k i %s = %d ==> %s
proof intro; have w "lside k i %s = %d" { assumption }; unfold_last [lside_def]; %s qed''' % (side, state_typed(), state(), side, cond, state(), side, pf))
    return '\n\n'.join(out)


def qargs(K):
    return ' '.join('"%s"' % a for a in ([str(K), 'i'] + state().split()))


def memstep(tag):
    S = state()
    K = 0 if tag == 13 else 1
    ld = tag == 13
    ins = '%s (if1 i) (if2 i) (if3 i)' % ('Ldrb' if ld else 'Strb')
    Ls = xs(lambda j: 'l%d' % j, NC)
    Qs = xs(lambda j: 'q%d' % j, NC)
    Cs = xs(lambda j: 'c%d' % j, NC)
    pre, names = facts(tag, ins, 'k + 4', 'if1 i' if ld else '64', ['zk', 'zt', 'ck', 'ct', 'ngk', 'ngt', 'ovk', 'ovt'], keepq=ld)
    if ld:
        names.remove('kn')
        pre = [p for p in pre if not p.startswith('have kn ')]
        sat = 'Sat (gq (lsel 0 i %s) %s) (lidx 0 i %s)' % (S, Qs, S)
        pre.append('have kn "nkn i %s = Cand kn (Clt (%s) (Sl 256))" { simp [nkn_def, tg] }' % (S, sat))
        pre.append('have rv "vden e (rx i %s) (rt i %s) = sq_at (xseq e (gq (lsel 0 i %s) %s)) (xval e (lidx 0 i %s))" { have a "rx i %s = 2" { simp [rx_def, tg] }; have b "rt i %s = %s" { simp [rt_def, tg] }; rewrite [a, b, vden_op, xval_rules] }' % (S, S, S, Qs, S, S, S, sat))
        pre.append('have dl "if1 i < %d <=> T" { have w "if1 i < %d" { assumption }; simp [w] }' % (NR, NR))
        names += ['kn', 'rv']
        extra = ['dl']
    else:
        pre.append('have kn "nkn i %s = kn" { simp [nkn_def, tg] }' % S)
        names.append('kn')
        extra = ['f64']
    pre.append(rget('if1 i'))
    nxt = exe.next_state('i')
    pre += ['have nx "%s" { assumption }' % den_s('(snk i k %s)' % S, nxt),
            'unfold_last [den_next]',
            'unfold_last [%s, cond_true, cond_false, dsem_def]' % ', '.join(names + extra),
            'unfold [den_def]; unfold [dsem_def]; take "hk"',
            'have obl "xval e (lidx %d i %s) < xval e (gl (lsel %d i %s) %s)" { have o "sob i ==> xbool e kn ==> xbool e (sobt i %s)" { assumption }; have sb "sob i" { simp [sob_def, tg] }; have sbt "sobt i %s = Clt (lidx %d i %s) (gl (lsel %d i %s) %s)" { simp [sobt_def, tg] }; have x "xbool e (sobt i %s)" { apply o >> assumption }; unfold_last [sbt, xbool_rules]; assumption }' % (
                K, S, K, S, Ls, S, S, K, S, K, S, Ls, S),
            'have wf "wfc e %s" { assumption }; unfold_last [wfc_def]; cases wf' % kcb()]

    def side(sv, B, X):
        GB, TB, GX, TX = G(B), Tt(B), G(X), Tt(X)
        key = 'sa %s + 1' % GB
        out = ['have sd "lside %d i %s = %d" { %s }' % (K, S, sv, 'assumption' if sv == 0 else 'arith'),
               'have skB "sk %s = 1" { have w "sk %s = 1 /\\ fch %d (%s) %s < %d" { apply lside_%d %s; assumption }; cases w; assumption }' % (GB, GB, K, key, Cs, NC, sv, qargs(K)),
               'have fc "fch %d (%s) %s < %d" { have w "sk %s = 1 /\\ fch %d (%s) %s < %d" { apply lside_%d %s; assumption }; cases w; assumption }' % (K, key, Cs, NC, GB, K, key, Cs, NC, sv, qargs(K)),
               'have lb "lbase %d i %s = %s" { unfold [lbase_def]; simp [sd] }' % (K, S, B),
               'have lx "lindx %d i %s = %s" { unfold [lindx_def]; simp [sd] }' % (K, S, X),
               'have li "xval e (lidx %d i %s) = so %s + vden e %s %s" { unfold [lidx_def]; rewrite [lb, lx, ixt_ok] }' % (K, S, GB, GX, TX),
               'have ls0 "lsel %d i %s = fch %d (%s) %s" { unfold [lsel_def]; rewrite [lb] }' % (K, S, K, key, Cs),
               rget(B), rget(X)]

        def leaf(j):
            A, N, Sq = 'xval e b%d' % j, 'xval e l%d' % j, 'xseq e q%d' % j
            Cp = xs(lambda m: 'c%d b%d l%d %s' % (m, m, m, 'SPUT' if m == j else 'q%d' % m), NC)
            sput = 'Sput q%d (lidx 1 i %s) (Smod (sxof %s %s) (Sl 256))' % (j, S, G('if1 i'), Tt('if1 i'))
            o = ['have ls "lsel %d i %s = %d" { rewrite [ls0]; unfold [fch_def]; simp [] }' % (K, S, j),
                 'have cm "MOD c%d 8 %s" { have w "cfit %d c%d (%s)" { assumption }; simp_at w [cfit_def]; assumption }' % (j, '< 2' if ld else '= 1', K, j, key),
                 'have cd "DIV c%d 8 = %s" { have w "cfit %d c%d (%s)" { assumption }; simp_at w [cfit_def]; assumption }' % (j, key, K, j, key),
                 'have ne "~(MOD c%d 8 = 4)" { arith }' % j,
                 'have pn "pnth (cden e %s) %d = mkp (MOD c%d 8) (%s) (%s) (%s)" { apply cnth%d >> assumption }' % (chunks(), j, j, A, N, Sq, j)]
            if ld:
                o.append('have pk "pnth (cden e %s) %d = Mu (%s) (%s) (%s) \\/ pnth (cden e %s) %d = Ro (%s) (%s) (%s)" { rewrite [pn]; unfold [mkp_def]; cases "MOD c%d 8 = 0" { right; have h "MOD c%d 8 = 0" { assumption }; simp [h] } { left; have h1 "MOD c%d 8 = 1" { arith }; simp [h1] } }' % (
                    chunks(), j, A, N, Sq, chunks(), j, A, N, Sq, j, j, j))
            else:
                o.append('have pk "pnth (cden e %s) %d = Mu (%s) (%s) (%s)" { rewrite [pn]; unfold [mkp_def]; simp [cm] }' % (chunks(), j, A, N, Sq))
            o += ['have d1 "DIFF (DIV c%d 8) 1 = sa %s" { rewrite [cd]; diffs; arith }' % (j, GB),
                  'have w "DIV c%d 8 = 0 \\/ erb e (sa %s) = %s" { have w0 "ckok e c%d b%d" { assumption }; unfold_last [ckok_def, d1]; assumption }' % (j, GB, A, j, j),
                  'have ck "erb e (sa %s) = %s" { cases w { have z "DIV c%d 8 = 0" { assumption }; simp_at z [cd]; arith } { assumption } }' % (GB, A, j),
                  'have rb "%s = vo (%s) (so %s)" { rewrite [%s]; unfold [vden_def]; simp [skB, ck] }' % (R(B), A, GB, gname(B)),
                  'have glj "gl %d %s = l%d" { simp [gl_def] }' % (j, Ls, j),
                  'have bd "so %s + vden e %s %s < %s" { have w "xval e (lidx %d i %s) < xval e (gl (lsel %d i %s) %s)" { assumption }; unfold_last [li, ls, glj]; assumption }' % (GB, GX, TX, N, K, S, K, S, Ls)]
            lr = '{ left; conjs >> assumption } | { right; conjs >> assumption }'
            if ld:
                o += ['have gqj "gq %d %s = q%d" { simp [gq_def] }' % (j, Qs, j),
                      'revert nx; unfold [ls, gqj, li]; take "nx"',
                      'apply rs_ldrb "%d" "%s" "%s" "%s" "so %s" "vden e %s %s" "q + (k + 4)" "f" "q + k" "if1 i" "if2 i" "if3 i" >> { { intro; apply nx; simp [xbool_rules, xval_rules, li] } | assumption | { apply wadd_small >> arith } | %s }' % (
                          j, A, N, Sq, GB, GX, TX, lr)]
            else:
                for m in range(NC):
                    o.append('have nq%d "nq %d i %s = %s" { simp [nq_def, tg, ls, gq_def] }' % (m, m, S, sput if m == j else 'q%d' % m))
                o += ['revert nx; unfold [nq0, nq1, nq2, nq3]; take "nx"',
                      'have xsq "xseq e (%s) = sq_put (%s) (so %s + vden e %s %s) (MOD (%s) 256)" { rewrite [xseq_rules, xval_rules, li, sxof_ok, %s] }' % (sput, Sq, GB, GX, TX, R('if1 i'), gname('if1 i')),
                      'have ps "pset (cden e %s) %d (Mu (%s) (%s) (xseq e (%s))) = cden e %s" { apply cset%d >> assumption }' % (chunks(), j, A, N, sput, Cp.replace('SPUT', '(%s)' % sput), j),
                      'unfold_last [xsq]',
                      'apply rs_strb "%d" "%s" "%s" "%s" "so %s" "vden e %s %s" "cden e %s" "q + (k + 4)" "f" "q + k" "if1 i" "if2 i" "if3 i" >> { { apply nx; assumption } | assumption | { apply wadd_small >> arith } | %s }' % (
                          j, A, N, Sq, GB, GX, TX, Cp.replace('SPUT', '(%s)' % sput), lr)]
            return '{ ' + '\n      '.join(o) + ' }'

        tail = 'have ff "fch %d (%s) %s = %d" { unfold [fch_def]; simp [] }; simp_at fc [ff]' % (K, key, Cs, NC)
        for j in reversed(range(NC)):
            tail = 'cases "cfit %d c%d (%s)"\n      %s\n      { %s }' % (K, j, key, leaf(j), tail)
        out.append(tail)
        return '{ ' + '\n    '.join(out) + ' }'

    body = pre + ['cases "lside %d i %s = 0"\n  %s\n  %s' % (K, S, side(0, 'if2 i', 'if3 i'), side(1, 'if3 i', 'if2 i'))]
    extra_h = '(sob i ==> xbool e kn ==> xbool e (sobt i %s)) ==> wfc e %s ==> ' % (S, kcb())
    return 'theorem step_%d: %s\nproof\n  %s\nqed' % (tag, step_head(tag, extra_h), '\n  '.join(body))


def memsteps():
    return memstep(13) + '\n\n' + memstep(14)


def mainproof():
    S = state()
    out = []
    out.append('define cok (f:num -> instr) q (cd:num -> num) = !k. ~(DIV (cd k) 2 = 0) ==> q + k + 4 < WORD /\\ f (q + k) = idec (DIV (cd k) 2);')
    out.append('''theorem sok_nz: !i %s. sok i %s ==> ~(i = 0)
proof intro; have z "i = 0" { assumption }; have w "sok i %s" { assumption }; simp_at w [z, sok_def, itg_def] qed''' % (state_typed(), S, S))
    pick = []
    for t in range(1, 15):
        pick.append('cases "itg i = %d" { %sassumption }' % (t, 'right; ' * (t - 1) + ('left; ' if t < 14 else '')))
    tags = ' \\/ '.join('itg i = %d' % t for t in range(1, 15))
    out.append('''theorem sok_tags: !i %s. sok i %s ==> %s
proof
  intro; have w "sok i %s" { assumption }
  %s { simp_at w [%s] }%s
qed''' % (state_typed(), S, tags, S, ' { '.join(pick), 'sok_def', ' }' * 13))
    out.append('''theorem sfk_tags: !i %s. sfk i %s ==> itg i = 8 \\/ itg i = 9 \\/ itg i = 10 \\/ itg i = 11
proof intro; have w "sfk i %s" { assumption }; unfold_last [sfk_def]; cases w { left; assumption } { right; left; assumption } { right; right; left; assumption } { right; right; right; assumption } qed''' % (state_typed(), S, S))
    out.append('''theorem sob_tags: !i. sob i ==> itg i = 13 \\/ itg i = 14
proof intro; have w "sob i" { assumption }; unfold_last [sob_def]; assumption qed''')
    ih = '!k %s. wfc e %s ==> oks (srun n cd (cd k) k %s) e f q U V Q ==> den e f q U V Q k %s' % (S, kcb(), S, S)
    out.append('''theorem cont_ok: !n cd %s kk %s. (%s) ==> wfc e %s ==> oks (cont n cd kk %s) e f q U V Q ==> den e f q U V Q kk %s
proof
  intro
  have o "oks (cont n cd kk %s) e f q U V Q" { assumption }
  unfold_last [cont_def]
  cases "MOD (cd kk) 2 = 1"
  { have h "MOD (cd kk) 2 = 1" { assumption }; have a "(MOD (cd kk) 2 = 1) <=> T" { simp [h] }; revert o; unfold [a, cond_true, oks_stp]; take "o"; assumption }
  { have h "~(MOD (cd kk) 2 = 1)" { assumption }; have a "(MOD (cd kk) 2 = 1) <=> F" { simp [h] }; revert o; unfold [a, cond_false]; take "o"; have ih "%s" { assumption }; apply ih >> assumption }
qed''' % (PT, state_typed(), ih, kcb(), S, S, S, ih))
    i = 'DIV (cd k) 2'
    c_sok = 'sok (%s) %s' % (i, S)
    c_sfk = 'sfk (%s) %s' % (i, S)
    c_stop = 'DIV (cd (stg (%s) k)) 2 = 0 \\/ DIV (cd (k + 4)) 2 = 0' % i
    c_snk = 'DIV (cd (snk (%s) k %s)) 2 = 0' % (i, S)
    c_sob = 'sob (%s)' % i

    def yes(n, c):
        return 'have h%s "%s" { simp [] }; have a%s "(%s) <=> T" { simp [] }' % (n, c, n, c)

    def no(n, c):
        return 'have h%s "~(%s)" { assumption }; have a%s "(%s) <=> F" { simp [] }' % (n, c, n, c)

    stopped = 'revert o; unfold [%s, cond_true, cond_false, oks_stp]; take "o"; assumption'
    inst = '"e" "f" "q" "U" "V" "Q" "k" "%s"' % i
    alts = '{ assumption | { take "x1"; assumption } | { apply cont_ok "n" "cd" >> assumption } | arith }'
    fk = ' '.join('{ apply fork_%d %s >> %s }' % (t, inst, alts) for t in (8, 9, 10, 11))
    nk_ok = 'have cs "q + snk (%s) k %s + 4 < WORD /\\ f (q + snk (%s) k %s) = idec (DIV (cd (snk (%s) k %s)) 2)" { apply co; assumption }; cases cs' % (i, S, i, S, i, S)
    steps_plain = ' '.join('{ %s }' % ('apply step_%d %s >> %s' % (t, inst, alts) if t not in (13, 14) else 'simp_at hsob [sob_def]') for t in range(1, 15))
    steps_mem = '{ apply step_13 %s >> %s } { apply step_14 %s >> %s }' % (inst, alts, inst, alts)
    sa = ' '.join('"%s"' % a for a in [i] + S.split())
    d = dict(sa=sa, FT=FT, QT=QT, ih=ih, S=S, i=i, c_sok=c_sok, c_sfk=c_sfk, c_stop=c_stop, c_snk=c_snk, c_sob=c_sob,
             ysok=yes('sok', c_sok), ysfk=yes('sfk', c_sfk), ystop=yes('stop', c_stop), nstop=no('stop', c_stop),
             nsfk=no('sfk', c_sfk), ysnk=yes('snk', c_snk), nsnk=no('snk', c_snk), ysob=yes('sob', c_sob), nsob=no('sob', c_sob),
             nsok=no('sok', c_sok), st1=stopped % 'asok, asfk, astop', st2=stopped % 'asok, asfk, asnk', st3=stopped % 'asok',
             tags=tags.replace('itg i', 'itg (%s)' % i), fk=fk, nk_ok=nk_ok, steps_mem=steps_mem, steps_plain=steps_plain)
    out.append('''theorem srun_ok: !e %(FT)s q (U:num -> bool) (V:num -> bool) %(QT)s (cd:num -> num). cok f q cd ==> ewf e ==> !n. %(ih)s
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; take "co"; unfold_last [cok_def]; take "ew"
  apply num_induct "\\n. %(ih)s"
  { intro; have o "oks (srun 0 cd (cd k) k %(S)s) e f q U V Q" { assumption }; unfold_last [srun_def, oks_stp]; assumption }
  { intro1; take "ih"; intro
    have o "oks (srun (SUC n) cd (cd k) k %(S)s) e f q U V Q" { assumption }
    unfold_last [srun_suc]
    cases "%(c_sok)s"
    { %(ysok)s
      have nz "~(%(i)s = 0)" { apply sok_nz %(sa)s; assumption }
      have cf "q + k + 4 < WORD /\\ f (q + k) = idec (%(i)s)" { apply co; assumption }; cases cf
      have tg "%(tags)s" { apply sok_tags %(sa)s; assumption }
      cases "%(c_sfk)s"
      { %(ysfk)s
        cases "DIV (cd (stg (%(i)s) k)) 2 = 0"
        { %(ystop)s; %(st1)s }
        { cases "DIV (cd (k + 4)) 2 = 0"
        { %(ystop)s; %(st1)s }
        { have n1 "~(DIV (cd (stg (%(i)s) k)) 2 = 0)" { assumption }
          have n2 "~(DIV (cd (k + 4)) 2 = 0)" { assumption }
          have astop "(%(c_stop)s) <=> F" { simp [] }
          have c1 "q + stg (%(i)s) k + 4 < WORD /\\ f (q + stg (%(i)s) k) = idec (DIV (cd (stg (%(i)s) k)) 2)" { apply co; assumption }; cases c1
          revert o; unfold [asok, asfk, astop, cond_true, cond_false, oks_def]; take "o"; cases o
          have ft "itg (%(i)s) = 8 \\/ itg (%(i)s) = 9 \\/ itg (%(i)s) = 10 \\/ itg (%(i)s) = 11" { apply sfk_tags %(sa)s; assumption }
          cases ft %(fk)s } } }
      { %(nsfk)s
        cases "%(c_snk)s"
        { %(ysnk)s; %(st2)s }
        { %(nsnk)s
          %(nk_ok)s
          cases "%(c_sob)s"
          { %(ysob)s
            revert o; unfold [asok, asfk, asnk, asob, cond_true, cond_false, oks_def]; take "o"; cases o
            have mt "itg (%(i)s) = 13 \\/ itg (%(i)s) = 14" { apply sob_tags; assumption }
            cases mt %(steps_mem)s }
          { %(nsob)s
            revert o; unfold [asok, asfk, asnk, asob, cond_true, cond_false]; take "o"
            cases tg %(steps_plain)s } } } }
    { %(nsok)s; %(st3)s } }
qed''' % d)
    return '\n\n'.join(out)


def init_state():
    regs0 = xs(lambda y: '%d (Sl 0)' % (1 + 4 * y), NR)
    return '%s 3 Ctrue 3 Ctrue 3 Ctrue 3 Ctrue %s Ctrue' % (regs0, chunks())


def entry():
    S0 = init_state()
    E = '(Env r va sq z c nf vf)'
    regs0 = xs(lambda y: '%d (Sl 0)' % (1 + 4 * y), NR)
    return '''theorem srun_tri: !n cd r va sq z c nf vf %s q (U:num -> bool) (V:num -> bool) %s k p xs %s.
  cok f q cd ==> q + k = p ==> wfc %s %s ==> cden %s %s = xs ==>
  oks (srun n cd (cd k) k %s) %s f q U V Q ==> tri f (cstn p r z c nf vf (stars xs U V)) Q
proof
  intro
  apply cn_regs; take "rw"
  have ew "ewf %s" { unfold [ewf_def, erb_def]; assumption }
  have so "!n k %s. wfc %s %s ==> oks (srun n cd (cd k) k %s) %s f q U V Q ==> den %s f q U V Q k %s" { apply srun_ok >> assumption }
  have d "den %s f q U V Q k %s" { apply so "n" >> assumption }
  have r0 "rden %s %s = r" { have x "rden %s %s = erb %s" { apply rden_init; unfold [erb_def]; assumption }; rewrite [x, erb_def] }
  have z0 "fden %s 3 Ctrue (ezf %s) <=> z" { simp [fden_def, ezf_def] }
  have c0 "fden %s 3 Ctrue (ecf %s) <=> c" { simp [fden_def, ecf_def] }
  have n0 "fden %s 3 Ctrue (enf %s) <=> nf" { simp [fden_def, enf_def] }
  have v0 "fden %s 3 Ctrue (evf %s) <=> vf" { simp [fden_def, evf_def] }
  have cx "cden %s %s = xs" { assumption }
  have pq "q + k = p" { assumption }
  revert d; unfold [den_def, dsem_def, r0, z0, c0, n0, v0, cx, pq, xbool_rules]; take "d"; apply d; simp []
qed''' % (FT, QT, chunks_typed(), E, kcb(), E, chunks(), S0, E, E, state(), E, kcb(), state(), E, E, state(), E, S0,
          E, regs0, E, regs0, E, E, E, E, E, E, E, E, E, E, chunks())
