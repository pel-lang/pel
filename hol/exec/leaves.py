from core import *

RL = 'rl1 rh1 rl2 rh2'
WL = 'wl1 wh1 wl2 wh2'


def W3(t):
    return '%s %s %s' % t if t else 'F 0 0'


def S3(t):
    return '%s %s %s' % t if t else '0 0 0'


def fin(bad='F', w1=None, w2=None, w3=None, vw=None, z='z', c='c', p='(WADD p 4)', s1=None, s2=None, n='nf', v='vf'):
    return ('fin', 'qfin %s %s %s %s %s %s %s %s %s %s %s %s %s' % (bad, W3(w1), W3(w2), W3(w3), W3(vw), z, c, p, n, v, S3(s1), S3(s2), S))


STUCK = None


def stuck():
    return fin(p='p')


def If(c, a, b):
    return ('if', c, a, b)


def text(t):
    if t[0] == 'fin':
        return t[1]
    return '(if %s then %s else %s)' % (t[1], text(t[2]), text(t[3]))


def put(sf, d, v):
    return ('(~(%s = 31))' % d, d, '(MOD %s (alim %s))' % (v, sf))


def aadd(sf, op, s, sp, d, x, y, ci):
    A = '(asum %s %s %s %s %s)' % (sf, op, x, y, ci)
    L = '(alim %s)' % sf
    pu = put(sf, d, A)
    psp = ('T', d, '(MOD %s %s)' % (A, L))
    first = fin(w1=psp) if sp == 'T' else fin(w1=pu)
    return If('%s = 0' % s, first, fin(w1=pu, z='(MOD %s %s = 0)' % (A, L), c='(%s <= %s)' % (L, A), n='(aneg %s (MOD %s %s))' % (sf, A, L), v='(aov %s %s %s %s %s)' % (sf, op, x, y, ci)))


def alogic(sf, opc, sp, d, x, y):
    L = '(alim %s)' % sf
    other = ('T', d, '(MOD (alog %s %s %s) %s)' % (opc, x, y, L)) if sp == 'T' else put(sf, d, '(alog %s %s %s)' % (opc, x, y))
    return If('%s = 3' % opc, fin(w1=put(sf, d, '(BAND %s %s)' % (x, y)), z='(BAND %s %s = 0)' % (x, y), c='F', n='(aneg %s (BAND %s %s))' % (sf, x, y), v='F'), fin(w1=other))


def qaok(n, a, k, L):
    if n == '0':
        return '%s + %s <= WORD /\\ qrr %s %s %s' % (a, k, k, a, L)
    return '(~(%s = 31) \\/ MOD rs 16 = 0) /\\ %s + %s <= WORD /\\ qrr %s %s %s' % (n, a, k, k, a, L)


def amem(k, kd, t, n, a, wb):
    ld = ('(~(%s = 31))' % t, t, '(MOD (aldv %s %s (qld %s %s mb %s)) (alim 1))' % (kd, k, k, a, MS))
    return If('%s = 0' % kd,
              If(qaok(n, a, k, WL), fin(w1=wb, s1=(k, a, '(qget 1 %s rt)' % t)), stuck()),
              If(qaok(n, a, k, RL), fin(bad='(qout %s %s mb)' % (k, a), w1=wb, w2=ld), stuck()))


def apair(k, kd, l, t, u, n, a, wb):
    k2 = '(2 * %s)' % k
    a2 = '(%s + %s)' % (a, k)
    l1 = ('(~(%s = 31))' % t, t, '(MOD (aldv %s %s (qld %s %s mb %s)) (alim 1))' % (kd, k, k, a, MS))
    l2 = ('(~(%s = 31))' % u, u, '(MOD (aldv %s %s (qld %s %s mb %s)) (alim 1))' % (kd, k, k, a2, MS))
    return If('%s = 0' % l,
              If(qaok(n, a, k2, WL), fin(w1=wb, s1=(k, a, '(qget 1 %s rt)' % t), s2=(k, a2, '(qget 1 %s ru)' % u)), stuck()),
              If(qaok(n, a, k2, RL), fin(bad='(qout %s %s mb)' % (k2, a), w1=wb, w2=l1, w3=l2), stuck()))


def L(name, ctor, reads, body, mem=False, vreads=(), extra=None):
    return dict(name=name, ctor=ctor, reads=list(reads), vreads=list(vreads), body=body, mem=mem, extra=extra or [])


def leaves():
    T = []
    w = lambda d, v: ('T', d, v)
    T.append(L('qmovz', 'Movz d n', [], fin(w1=w('d', 'n'))))
    T.append(L('qmov', 'Mov d n', [('rn', 'n')], fin(w1=w('d', 'rn'))))
    T.append(L('qadd', 'Add d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(WADD rn rm)'))))
    T.append(L('qlsr8', 'Lsr8 d n', [('rn', 'n')], fin(w1=w('d', '(DIV rn 256)'))))
    T.append(L('qcmp', 'Cmp n m', [('rn', 'n'), ('rm', 'm')], fin(z='(rn = rm)', c='(rm <= rn)', n='(aneg 1 (MOD (asum 1 1 rn rm T) (alim 1)))', v='(aov 1 1 rn rm T)')))
    T.append(L('qcseteq', 'CsetEq d', [], fin(w1=w('d', '(if z then 1 else 0)'))))
    T.append(L('qcsetlo', 'CsetLo d', [], fin(w1=w('d', '(if c then 0 else 1)'))))
    T.append(L('qldrb', 'Ldrb t n m', [('rn', 'n'), ('rm', 'm')],
               If('qR %s (WADD rn rm)' % RL, fin(bad='(qout 1 (WADD rn rm) mb)', w1=w('t', '(MB (DIFF (WADD rn rm) mb) %s)' % MS)), stuck()), mem=True,
               extra=['byte (WADD (r n) (r m))']))
    T.append(L('qstrb', 'Strb t n m', [('rt', 't'), ('rn', 'n'), ('rm', 'm')],
               If('qR %s (WADD rn rm)' % WL, fin(s1=('1', '(WADD rn rm)', 'rt')), stuck()), mem=True))
    T.append(L('qcbz', 'Cbz n off', [('rn', 'n')], fin(p='(if rn = 0 then WADD p off else WADD p 4)')))
    T.append(L('qbranch', 'Branch off', [], fin(p='(WADD p off)')))
    T.append(L('qret', 'Ret', [('rx', '30')], fin(p='rx')))
    T.append(L('qund', 'Undefined', [], stuck()))
    T.append(L('qaddi', 'Addi d n i', [('rn', 'n')], fin(w1=w('d', '(WADD rn i)'))))
    T.append(L('qsubi', 'Subi d n i', [('rn', 'n')], fin(w1=w('d', '(WSUB rn i)'))))
    T.append(L('qbne', 'Bne off', [], fin(p='(if z then WADD p 4 else WADD p off)')))
    T.append(L('qblo', 'Blo off', [], fin(p='(if c then WADD p 4 else WADD p off)')))
    T.append(L('qmul', 'Mul d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(WMUL rn rm)'))))
    T.append(L('qsubsp', 'Subsp i', [('rs', '31')], fin(w1=w('31', '(WSUB rs i)'))))
    T.append(L('qaddsp', 'Addsp i', [('rs', '31')], fin(w1=w('31', '(WADD rs i)'))))
    T.append(L('qstrx', 'Strx t i', [('rt', 't'), ('rs', '31')],
               If('MOD rs 16 = 0 /\\ rs + i + 8 < WORD /\\ qrr 8 (rs + i) %s' % WL, fin(s1=('8', '(rs + i)', 'rt')), stuck()), mem=True))
    T.append(L('qldrx', 'Ldrx t i', [('rs', '31')],
               If('MOD rs 16 = 0 /\\ rs + i + 8 < WORD /\\ qrr 8 (rs + i) %s' % RL, fin(bad='(qout 8 (rs + i) mb)', w1=w('t', '(qld 8 (rs + i) mb %s)' % MS)), stuck()), mem=True))
    T.append(L('qadr', 'Adr d off', [], fin(w1=w('d', '(WADD p off)'))))
    T.append(L('qblr', 'Blr n', [('rn', 'n')], fin(w1=w('30', '(WADD p 4)'), p='rn')))
    T.append(L('qsub', 'Sub d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(WSUB rn rm)'))))
    T.append(L('qudiv', 'Udiv d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(WDIV rn rm)'))))
    T.append(L('qandx', 'Andx d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(BAND rn rm)'))))
    T.append(L('qorr', 'Orr d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(BOR rn rm)'))))
    T.append(L('qeor', 'Eor d n m', [('rn', 'n'), ('rm', 'm')], fin(w1=w('d', '(BXOR rn rm)'))))
    T.append(L('qspadd', 'Spadd d i', [('rs', '31')], fin(w1=w('d', '(WADD rs i)'))))
    T.append(L('qldrq', 'Ldrq t n m', [('rn', 'n'), ('rm', 'm')],
               If('rn + 8 * rm + 8 < WORD /\\ qrr 8 (rn + 8 * rm) %s' % RL, fin(bad='(qout 8 (rn + 8 * rm) mb)', w1=w('t', '(qld 8 (rn + 8 * rm) mb %s)' % MS)), stuck()), mem=True))
    T.append(L('qstrq', 'Strq t n m', [('rt', 't'), ('rn', 'n'), ('rm', 'm')],
               If('rn + 8 * rm + 8 < WORD /\\ qrr 8 (rn + 8 * rm) %s' % WL, fin(s1=('8', '(rn + 8 * rm)', 'rt')), stuck()), mem=True))
    T.append(L('qbhs', 'Bhs off', [], fin(p='(if c then WADD p off else WADD p 4)')))
    g = lambda sf, n, rn: '(qget %s %s %s)' % (sf, n, rn)
    T.append(L('qmovw', 'Ext (Movw sf opc d hw v)', [('rd', 'd')],
               fin(w1=put('sf', 'd', '(if opc = 0 then anot sf (v * pow2 (16 * hw)) else if opc = 2 then v * pow2 (16 * hw) else ains %s (16 * hw) 16 v)' % g('sf', 'd', 'rd')))))
    T.append(L('qaddimm', 'Ext (AddI sf op s d n v)', [('rn', 'n')], aadd('sf', 'op', 's', 'T', 'd', '(MOD rn (alim sf))', 'v', '(op = 1)')))
    T.append(L('qlogi', 'Ext (LogI sf opc d n nb ir is)', [('rn', 'n')], alogic('sf', 'opc', 'T', 'd', g('sf', 'n', 'rn'), '(amask sf nb ir is)')))
    T.append(L('qbfm', 'Ext (Bfm sf opc d n ir is)', [('rd', 'd'), ('rn', 'n')], fin(w1=put('sf', 'd', '(abfm sf opc ir is %s %s)' % (g('sf', 'd', 'rd'), g('sf', 'n', 'rn'))))))
    T.append(L('qextr', 'Ext (Extr sf d n m a)', [('rn', 'n'), ('rm', 'm')], fin(w1=put('sf', 'd', '(aextr sf %s %s a)' % (g('sf', 'n', 'rn'), g('sf', 'm', 'rm'))))))
    T.append(L('qpcrel', 'Ext (Pcrel op d off)', [], fin(w1=put('1', 'd', '(if op = 0 then WADD p off else WADD (DIFF p (MOD p 4096)) off)'))))
    T.append(L('qlogr', 'Ext (LogR sf opc ng t d n m a)', [('rn', 'n'), ('rm', 'm')],
               alogic('sf', 'opc', 'F', 'd', g('sf', 'n', 'rn'), '(if ng = 0 then ashift sf t %s a else anot sf (ashift sf t %s a))' % (g('sf', 'm', 'rm'), g('sf', 'm', 'rm')))))
    T.append(L('qaddr', 'Ext (AddR sf op s t d n m a)', [('rn', 'n'), ('rm', 'm')],
               aadd('sf', 'op', 's', 'F', 'd', g('sf', 'n', 'rn'), '(ashift sf t %s a)' % g('sf', 'm', 'rm'), '(op = 1)')))
    T.append(L('qaddx', 'Ext (AddX sf op s d n m opt a)', [('rn', 'n'), ('rm', 'm')],
               aadd('sf', 'op', 's', 'T', 'd', '(MOD rn (alim sf))', '(MOD (aext opt %s * pow2 a) (alim sf))' % g('1', 'm', 'rm'), '(op = 1)')))
    T.append(L('qadc', 'Ext (Adc sf op s d n m)', [('rn', 'n'), ('rm', 'm')], aadd('sf', 'op', 's', 'F', 'd', g('sf', 'n', 'rn'), g('sf', 'm', 'rm'), 'c')))
    A = '(asum sf op %s (if im = 1 then v else %s) (op = 1))' % (g('sf', 'n', 'rn'), g('sf', 'v', 'rv'))
    AV = '(aov sf op %s (if im = 1 then v else %s) (op = 1))' % (g('sf', 'n', 'rn'), g('sf', 'v', 'rv'))
    T.append(L('qccmp', 'Ext (Ccmp sf op im n v cnd f)', [('rn', 'n'), ('rv', 'v')],
               If('aholds cnd z c nf vf', fin(z='(MOD %s (alim sf) = 0)' % A, c='(alim sf <= %s)' % A, n='(aneg sf (MOD %s (alim sf)))' % A, v=AV), fin(z='(afield f 2 1 = 1)', c='(afield f 1 1 = 1)', n='(afield f 3 1 = 1)', v='(afield f 0 1 = 1)'))))
    T.append(L('qcsel', 'Ext (Csel sf op o2 d n m cnd)', [('rn', 'n'), ('rm', 'm')],
               fin(w1=put('sf', 'd', '(if aholds cnd z c nf vf then %s else acs sf op o2 %s)' % (g('sf', 'n', 'rn'), g('sf', 'm', 'rm'))))))
    T.append(L('qdp1', 'Ext (Dp1 sf opc d n)', [('rn', 'n')], fin(w1=put('sf', 'd', '(aone sf opc %s)' % g('sf', 'n', 'rn')))))
    T.append(L('qdp2', 'Ext (Dp2 sf opc d n m)', [('rn', 'n'), ('rm', 'm')], fin(w1=put('sf', 'd', '(atwo sf opc %s %s)' % (g('sf', 'n', 'rn'), g('sf', 'm', 'rm'))))))
    T.append(L('qdp3', 'Ext (Dp3 sf op o0 d n m a)', [('ra', 'a'), ('rn', 'n'), ('rm', 'm')],
               fin(w1=put('sf', 'd', '(adp3 sf op o0 %s %s %s)' % (g('sf', 'a', 'ra'), g('sf', 'n', 'rn'), g('sf', 'm', 'rm'))))))
    T.append(L('qbcond', 'Ext (Bcond cnd off)', [], fin(p='(if aholds cnd z c nf vf then WADD p off else WADD p 4)')))
    T.append(L('qbl', 'Ext (Bl off)', [], fin(w1=w('30', '(WADD p 4)'), p='(WADD p off)')))
    T.append(L('qbreg', 'Ext (Breg op n)', [('rn', 'n')], If('op = 1', fin(w1=w('30', '(WADD p 4)'), p=g('1', 'n', 'rn')), fin(p=g('1', 'n', 'rn')))))
    T.append(L('qcbr', 'Ext (Cbr sf op t off)', [('rt', 't')], fin(p='(if qbeq (%s = 0) (op = 0) then WADD p off else WADD p 4)' % g('sf', 't', 'rt'))))
    T.append(L('qtbr', 'Ext (Tbr op t b off)', [('rt', 't')], fin(p='(if qbeq (afield %s b 1 = 0) (op = 0) then WADD p off else WADD p 4)' % g('1', 't', 'rt'))))
    T.append(L('qldst', 'Ext (Ldst sz kd t n am off)', [('rt', 't'), ('rn', 'n'), ('rs', '31')],
               amem('(pow2 sz)', 'kd', 't', 'n', '(if am = 2 then rn else WADD rn off)', ('(~(am = 0))', 'n', '(WADD rn off)')), mem=True))
    T.append(L('qldsr', 'Ext (Ldsr sz kd t n m opt sh)', [('rt', 't'), ('rn', 'n'), ('rm', 'm'), ('rs', '31')],
               amem('(pow2 sz)', 'kd', 't', 'n', '(WADD rn (MOD (aext opt %s * pow2 (sh * sz)) WORD))' % g('1', 'm', 'rm'), None), mem=True))
    T.append(L('qldlit', 'Ext (Ldlit sz kd t off)', [('rt', 't'), ('rs', '31')],
               amem('(pow2 sz)', 'kd', 't', '0', '(WADD p off)', None), mem=True))
    T.append(L('qldp', 'Ext (Ldp opc l t u n am off)', [('rt', 't'), ('ru', 'u'), ('rn', 'n'), ('rs', '31')],
               apair('(if opc = 2 then 8 else 4)', '(if opc = 1 then 2 else 1)', 'l', 't', 'u', 'n', '(if am = 2 then rn else WADD rn off)', ('(~(am = 0))', 'n', '(WADD rn off)')), mem=True))
    return T


def fields(l):
    parts = l['ctor'].replace('(', ' ').replace(')', ' ').split()
    return [x for x in parts[1:] if x[0].islower()] if parts[0] in ('Ext', 'Vector') else [x for x in parts[1:]]


def params(l):
    ps = fields(l) + [r for r, _ in l['reads']] + [v for v, _ in l['vreads']] + ['z', 'c', 'p', 'nf', 'vf']
    if l['mem']:
        ps += RL.split() + WL.split()
    return ps


def definition(l):
    fs = fields(l)
    ps = ['(%s:num)' % p if p not in ('z', 'c', 'nf', 'vf') else '(%s:bool)' % p for p in params(l)]
    return 'define %s %s %s =\n  %s;' % (l['name'], ' '.join(ps), S, text(l['body']))
