from base import *

TAGS = [
    (1, 'Movz', ['if1 i', 'if3 i']), (2, 'Mov', ['if1 i', 'if2 i']), (3, 'Add', ['if1 i', 'if2 i', 'if3 i']),
    (4, 'Addi', ['if1 i', 'if2 i', 'if3 i']), (5, 'Sub', ['if1 i', 'if2 i', 'if3 i']), (6, 'Subi', ['if1 i', 'if2 i', 'if3 i']),
    (7, 'Cmp', ['if1 i', 'if2 i']), (8, 'Bne', ['if3 i']), (9, 'Blo', ['if3 i']), (10, 'Bhs', ['if3 i']),
    (11, 'Cbz', ['if1 i', 'if3 i']), (12, 'Branch', ['if3 i']), (13, 'Ldrb', ['if1 i', 'if2 i', 'if3 i']),
    (14, 'Strb', ['if1 i', 'if2 i', 'if3 i']), (15, 'Ret', []), (16, 'Blr', ['if1 i']), (17, 'Lsr8', ['if1 i', 'if2 i']),
    (18, 'Mul', ['if1 i', 'if2 i', 'if3 i']), (19, 'CsetEq', ['if1 i']), (20, 'CsetLo', ['if1 i']),
    (21, 'Ldrq', ['if1 i', 'if2 i', 'if3 i']), (22, 'Strq', ['if1 i', 'if2 i', 'if3 i']), (23, 'Ldrx', ['if1 i', 'if3 i']),
    (24, 'Strx', ['if1 i', 'if3 i']), (25, 'Subsp', ['if3 i']), (26, 'Addsp', ['if3 i']), (27, 'Spadd', ['if1 i', 'if3 i']),
    (28, 'Adr', ['if1 i', 'if3 i']), (29, 'Udiv', ['if1 i', 'if2 i', 'if3 i']), (30, 'Andx', ['if1 i', 'if2 i', 'if3 i']),
    (31, 'Orr', ['if1 i', 'if2 i', 'if3 i']), (32, 'Eor', ['if1 i', 'if2 i', 'if3 i']),
]


def tagchain(items, last):
    return chain('itg i', items, last)


def S():
    return state()


def ST():
    return state_typed()


def X():
    return xvars()


def T():
    return tvars()


def Q():
    return xs(lambda j: 'q%d' % j, NC)


def L():
    return xs(lambda j: 'l%d' % j, NC)


def CC():
    return xs(lambda j: 'c%d' % j, NC)


def rg(n):
    return '(gx (%s) %s)' % (n, X())


def rt(n):
    return '(gt (%s) %s)' % (n, T())


def executor():
    out = []
    out.append('define itg i = MOD i 64;')
    out.append('define if1 i = MOD (DIV i 64) 64;')
    out.append('define if2 i = MOD (DIV i 4096) 64;')
    out.append('define if3 i = DIV i 262144;')
    items = [(t, ('%s %s' % (n, ' '.join('(%s)' % a for a in args))).strip() if args else n) for t, n, args in TAGS]
    out.append('define idec i = %s;' % tagchain(items, 'Undefined'))
    out.append('define cfit k c key = (DIV c 8 = key /\\ (if k = 0 then MOD c 8 < 2 else MOD c 8 = 1));')
    out.append('define fch k key %s = %s;' % (xs(lambda j: '(c%d:num)' % j, NC), ' '.join('if cfit k c%d key then %d else' % (j, j) for j in range(NC)) + ' %d' % NC))
    a, b = 'if2 i', 'if3 i'
    side = 'if sk %s = 1 /\\ fch k (sa %s + 1) %s < %d then 0 else if sk %s = 1 /\\ fch k (sa %s + 1) %s < %d then 1 else 2' % (rg(a), rg(a), CC(), NC, rg(b), rg(b), CC(), NC)
    out.append('define lside k i %s = %s;' % (ST(), side))
    out.append('define lbase k i %s = if lside k i %s = 0 then if2 i else if3 i;' % (ST(), S()))
    out.append('define lindx k i %s = if lside k i %s = 0 then if3 i else if2 i;' % (ST(), S()))
    out.append('define lsel k i %s = fch k (sa %s + 1) %s;' % (ST(), rg('lbase k i %s' % S()), CC()))
    out.append('define lidx k i %s = ixt (so %s) %s %s;' % (ST(), rg('lbase k i %s' % S()), rg('lindx k i %s' % S()), rt('lindx k i %s' % S())))
    r3 = 'if1 i < %d /\\ if2 i < %d /\\ if3 i < %d' % (NR, NR, NR)
    ok = [(1, 'if1 i < %d /\\ if3 i < WORD' % NR), (2, 'if1 i < %d /\\ if2 i < %d' % (NR, NR)), (3, r3),
          (4, 'if1 i < %d /\\ if2 i < %d' % (NR, NR)), (5, r3), (6, 'if1 i < %d /\\ if2 i < %d' % (NR, NR)),
          (7, 'if1 i < %d /\\ if2 i < %d' % (NR, NR)), (8, 'T'), (9, 'T'), (10, 'T'), (11, 'if1 i < %d' % NR), (12, 'T'),
          (13, '%s /\\ lside 0 i %s < 2' % (r3, S())), (14, '%s /\\ lside 1 i %s < 2' % (r3, S()))]
    out.append('define sok i %s = %s;' % (ST(), tagchain(ok, 'F')))
    out.append('define dst i = if itg i = 1 \\/ itg i = 2 \\/ itg i = 3 \\/ itg i = 4 \\/ itg i = 5 \\/ itg i = 6 \\/ itg i = 13 then if1 i else 64;')
    f2, f3 = 'if2 i', 'if3 i'
    rx = [(1, 'sm 0 0 (if3 i)'), (2, rg(f2)), (3, 'vaddx %s %s' % (rg(f2), rg(f3))), (4, 'vaddx %s (sm 0 0 (if3 i))' % rg(f2)),
          (5, 'vsubx %s %s' % (rg(f2), rg(f3))), (6, 'vsubx %s (sm 0 0 (if3 i))' % rg(f2))]
    out.append('define rx i %s = %s;' % (ST(), tagchain(rx, '2')))
    rtl = [(1, 'Sl 0'), (2, rt(f2)), (3, 'vaddt %s %s %s %s' % (rg(f2), rt(f2), rg(f3), rt(f3))), (4, 'vaddt %s %s (sm 0 0 (if3 i)) (Sl 0)' % (rg(f2), rt(f2))),
           (5, 'vsubt %s %s %s %s' % (rg(f2), rt(f2), rg(f3), rt(f3))), (6, 'vsubt %s %s (sm 0 0 (if3 i)) (Sl 0)' % (rg(f2), rt(f2))),
           (13, 'Sat (gq (lsel 0 i %s) %s) (lidx 0 i %s)' % (S(), Q(), S()))]
    out.append('define rt i %s = %s;' % (ST(), tagchain(rtl, 'Sl 0')))
    f1 = 'if1 i'
    out.append('define nzk i %s = if itg i = 7 then czk %s %s else zk;' % (ST(), rg(f1), rg(f2)))
    out.append('define nzt i %s = if itg i = 7 then czt %s %s %s %s else zt;' % (ST(), rg(f1), rt(f1), rg(f2), rt(f2)))
    out.append('define nck i %s = if itg i = 7 then cck %s %s else ck;' % (ST(), rg(f1), rg(f2)))
    out.append('define nct i %s = if itg i = 7 then cct %s %s %s %s else ct;' % (ST(), rg(f1), rt(f1), rg(f2), rt(f2)))
    out.append('define nngk i %s = if itg i = 7 then 2 else ngk;' % ST())
    out.append('define nngt i %s = if itg i = 7 then Cng (sxof %s %s) (sxof %s %s) else ngt;' % (ST(), rg(f1), rt(f1), rg(f2), rt(f2)))
    out.append('define novk i %s = if itg i = 7 then 2 else ovk;' % ST())
    out.append('define novt i %s = if itg i = 7 then Cov (sxof %s %s) (sxof %s %s) else ovt;' % (ST(), rg(f1), rt(f1), rg(f2), rt(f2)))
    out.append('define nq j i %s = if itg i = 14 /\\ j = lsel 1 i %s then Sput (gq j %s) (lidx 1 i %s) (Smod (sxof %s %s) (Sl 256)) else gq j %s;' % (ST(), S(), Q(), S(), rg(f1), rt(f1), Q()))
    out.append('define nkn i %s = if itg i = 13 then Cand kn (Clt (Sat (gq (lsel 0 i %s) %s) (lidx 0 i %s)) (Sl 256)) else kn;' % (ST(), S(), Q(), S()))
    out.append('define stg i k = MOD (k + if3 i) WORD;')
    nk = [(8, 'if zk = 1 then k + 4 else stg i k'), (9, 'if ck = 1 then k + 4 else stg i k'), (10, 'if ck = 1 then stg i k else k + 4'),
          (11, 'if so %s = 0 then stg i k else k + 4' % rg(f1)), (12, 'stg i k')]
    out.append('define snk i k %s = %s;' % (ST(), tagchain(nk, 'k + 4')))
    out.append('define sfk i %s = ((itg i = 8 /\\ 2 <= zk) \\/ (itg i = 9 /\\ 2 <= ck) \\/ (itg i = 10 /\\ 2 <= ck) \\/ (itg i = 11 /\\ ~(sk %s = 0)));' % (ST(), rg(f1)))
    zc = '(if zk = 2 then zt else Cz)'
    cc = '(if ck = 2 then ct else Cc)'
    fc = [(8, 'Cnot %s' % zc), (9, 'Cnot %s' % cc), (10, cc)]
    out.append('define sfc i %s = %s;' % (ST(), tagchain(fc, 'Ceq (sxof %s %s) (Sl 0)' % (rg(f1), rt(f1)))))
    out.append('define sob i = (itg i = 13 \\/ itg i = 14);')
    out.append('define sobt i %s = if itg i = 13 then Clt (lidx 0 i %s) (gl (lsel 0 i %s) %s) else Clt (lidx 1 i %s) (gl (lsel 1 i %s) %s);' % (ST(), S(), S(), L(), S(), S(), L()))
    return '\n\n'.join(out)


def next_state(i):
    regs = xs(lambda j: '(if %d = dst %s then rx %s %s else x%d) (if %d = dst %s then rt %s %s else t%d)' % (j, i, i, S(), j, j, i, i, S(), j), NR)
    fl = ' '.join('(%s %s %s)' % (n, i, S()) for n in ['nzk', 'nzt', 'nck', 'nct', 'nngk', 'nngt', 'novk', 'novt'])
    ch = xs(lambda j: 'c%d b%d l%d (nq %d %s %s)' % (j, j, j, j, i, S()), NC)
    return '%s %s %s (nkn %s %s)' % (regs, fl, ch, i, S())


def with_kn(kn):
    return '%s zk zt ck ct ngk ngt ovk ovt %s %s' % (regs(), chunks(), kn)


def stree():
    out = []
    out.append('datatype rl = RNil | RCons num sx rl;')
    out.append('datatype fl = FL num sx num sx num sx num sx;')
    out.append('datatype ch = CH num sx sx sx;')
    out.append('datatype cs = CS %s;' % ' '.join(['ch'] * NC))
    out.append('datatype stree = Stop num num rl fl cs sx | Need sx sx stree | Fork stree stree;')
    out.append('define rc y x t l = if x = 1 + 4 * y then l else RCons y (sxof x t) l;')
    out.append('define stp r k %s = Stop r k (%s) (FL zk zt ck ct ngk ngt ovk ovt) (%s) kn;' % (state_typed(), rlist(), 'CS %s' % ' '.join('(CH c%d b%d l%d q%d)' % (j, j, j, j) for j in range(NC))))
    return '\n\n'.join(out)


def rlist():
    out = 'RNil'
    for y in reversed(range(NR)):
        out = 'rc %d x%d t%d (%s)' % (y, y, y, out)
    return out


def srun():
    i = '(DIV w 2)'
    st = 'Stop'
    global cont
    def cont(g, kk, s):
        if g is None:
            return '(cont m cd (%s) %s)' % (kk, s)
        return '(if MOD (cd (%s)) 2 = 1 then stp 2 (%s) %s else %s cd (cd (%s)) (%s) %s)' % (kk, kk, s, g, kk, kk, s)
    global body
    def body(g):
        nk = 'snk %s k %s' % (i, S())
        s2 = next_state(i)
        tk = 'stg %s k' % i
        s_t = with_kn('(Cand kn (sfc %s %s))' % (i, S()))
        s_n = with_kn('(Cand kn (Cnot (sfc %s %s)))' % (i, S()))
        c = cont(g, nk, s2)
        return ('if sok %s %s then (if sfk %s %s then (if DIV (cd (%s)) 2 = 0 \\/ DIV (cd (k + 4)) 2 = 0 then stp 1 k %s else Fork %s %s) '
                'else if DIV (cd (%s)) 2 = 0 then stp 1 k %s else if sob %s then Need kn (sobt %s %s) %s else %s) else stp 1 k %s') % (
            i, S(), i, S(), tk, S(), cont(g, tk, s_t), cont(g, 'k + 4', s_n), nk, S(), i, i, S(), c, c, S())
    lam_args = 'cd w k ' + S()
    gty = '(num -> num) -> num -> num -> ' + ' -> '.join(['num -> sx'] * NR) + ' -> num -> sx -> num -> sx -> num -> sx -> num -> sx -> ' + ' -> '.join(['num -> sx -> sx -> sx'] * NC) + ' -> sx -> stree'
    typed = '(cd:num -> num) (w:num) (k:num) ' + ST()
    out = []
    out.append('''theorem srun_exists: ?g. (!%s. g 0 cd w k %s = stp 0 k %s) /\\
  (!n %s. g (SUC n) cd w k %s = %s)
proof
  use num_rec "\\%s. stp 0 k %s" "\\(g:%s) (n:num) %s. %s"
  exists "g"; split >> intro >> simp
qed''' % (typed, S(), S(), lam_args, S(), body('g n'), typed, S(), gty, lam_args, body('g')))
    out.append('specify srun_def srun srun_exists;')
    out.append('''theorem srun_eq: !n %s. srun n cd w k %s = if n = 0 then stp 0 k %s else %s
proof
  intro
  cases "n = 0"
  { have e "n = 0" { assumption }; rewrite [e, srun_def]; simp [] }
  { obtain "?m. n = SUC m" { use num_cases "n"; cases h2 { absurd } { exists "m"; assumption } }
    have e "n = SUC m" { assumption }
    have d "DIFF (SUC m) 1 = m" { rewrite [sq_suc_plus]; diffs; arith }
    rewrite [e, srun_def, d]; simp [] }
qed''' % (lam_args, S(), S(), body('srun (DIFF n 1)')))
    return '\n\n'.join(out)
