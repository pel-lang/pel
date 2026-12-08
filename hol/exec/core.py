XS = ' '.join('x%d' % i for i in range(32))
WS = ' '.join('w%d' % i for i in range(32))
MS = ' '.join('m%d' % i for i in range(32))
S = XS + ' ' + WS + ' mb ' + MS
YS = ' '.join('y%d' % i for i in range(32))
US = ' '.join('u%d' % i for i in range(32))
NS = ' '.join('n%d' % i for i in range(32))
QB = 'bad e1 d1 e2 d2 e3 d3 ve vd k1 a1 k2 a2 mb'
FP = 'bad e1 d1 v1 e2 d2 v2 e3 d3 v3 ve vd vv z c p nf vf k1 a1 u1 k2 a2 u2'


def q32(xs):
    if isinstance(xs, str):
        xs = xs.split()
    return '(Q32 ' + ' '.join('(Q8 ' + ' '.join(xs[8 * k:8 * k + 8]) + ')' for k in range(4)) + ')'


def ma(j):
    return 'mb' if j == 0 else '(mb + %d)' % j


def chain(var, names):
    s = names[-1]
    for i in range(len(names) - 2, -1, -1):
        s = 'if %s = %d then %s else %s' % (var, i, names[i], s)
    return s


def core():
    L = []
    L.append('datatype q8 = Q8 num num num num num num num num;')
    L.append('datatype q32 = Q32 q8 q8 q8 q8;')
    L.append('datatype qout = Qu | Qs q32 q32 bool bool num q32 bool bool;')
    L.append('define vbyte v i = MOD (DIV v (pow2 (8 * i))) 256;')
    L.append('define RG i (x0:num) %s = %s;' % (XS[3:], chain('i', XS.split())))
    L.append('define VG i (w0:num) %s = %s;' % (WS[3:], chain('i', WS.split())))
    L.append('define MB j (m0:num) %s = %s;' % (MS[3:], chain('j', MS.split())))
    L.append('define qwr (r:num -> num) e d v = if e then UPDATE r d v else r;')
    L.append('define qvw (r:num -> num) e d v = if e then setv r d (\\i. vbyte v i) else r;')
    L.append('define qmach %s (r:num -> num) (h:num -> num) =\n  Mach (qwr (qwr (qwr (qvw r ve vd vv) e1 d1 v1) e2 d2 v2) e3 d3 v3) z c p (store k2 (store k1 h a1 u1) a2 u2) nf vf;' % FP[4:])
    L.append('define qw1 (i:num) e d (v:num) x = if e /\\ i = d then v else x;')
    L.append('define qnb q k1 a1 u1 k2 a2 u2 b = if a2 <= q /\\ q < a2 + k2 then vbyte u2 (DIFF q a2) else if a1 <= q /\\ q < a1 + k1 then vbyte u1 (DIFF q a1) else b;')
    outs = ['(qw1 %d e3 d3 v3 (qw1 %d e2 d2 v2 (qw1 %d e1 d1 v1 x%d)))' % (i, i, i, i) for i in range(32)]
    outs += ['(if ve /\\ vd = %d then vv else w%d)' % (i, i) for i in range(32)]
    outs = [q32(outs[:32]), q32(outs[32:]), 'z c p']
    outs += [q32(['(qnb %s k1 a1 u1 k2 a2 u2 m%d)' % (ma(j), j) for j in range(32)])]
    outs += ['nf vf']
    L.append('define qbad %s =\n  bad \\/ (e1 /\\ 32 <= d1) \\/ (e2 /\\ 32 <= d2) \\/ (e3 /\\ 32 <= d3) \\/ (ve /\\ 32 <= vd) \\/\n    ~(k1 = 0 \\/ mb <= a1 /\\ a1 + k1 <= mb + 32) \\/ ~(k2 = 0 \\/ mb <= a2 /\\ a2 + k2 <= mb + 32);' % QB)
    L.append('define qfin %s %s =\n  if qbad %s then Qu else Qs\n  %s;' % (FP, S, QB, '\n  '.join(outs)))
    qin = ['r %d = x%d' % (i, i) for i in range(32)]
    qin += ['(!i. i < 16 ==> r (%d + i) = vbyte w%d i)' % (64 + 16 * k, k) for k in range(32)]
    qin += ['h %s = m%d /\\ m%d < 256' % (ma(j), j, j) for j in range(32)]
    L.append('define qin %s (r:num -> num) (h:num -> num) =\n  %s;' % (S, ' /\\\n  '.join(qin)))
    L.append('primrec g8: (!a0 a1 a2 a3 a4 a5 a6 a7 i. g8 (Q8 a0 a1 a2 a3 a4 a5 a6 a7) i = %s);' % chain('i', ['a%d' % k for k in range(8)]))
    L.append('primrec g32: (!a b c d i. g32 (Q32 a b c d) i = if i < 8 then g8 a i else if i < 16 then g8 b (DIFF i 8) else if i < 24 then g8 c (DIFF i 16) else g8 d (DIFF i 24));')
    qs = ['r1 %d = g32 ys %d' % (i, i) for i in range(32)]
    qs += ['(!i. i < 16 ==> r1 (%d + i) = vbyte (g32 us %d) i)' % (64 + 16 * k, k) for k in range(32)]
    qs += ['(z1 <=> zz)', '(c1 <=> cc)', 'p1 = pp', '(nf1 <=> nq)', '(vf1 <=> vq)']
    qs += ['h1 %s = g32 ns %d' % (ma(j), j) for j in range(32)]
    qs += ['(!i. 32 <= i /\\ i < 64 \\/ 576 <= i ==> r1 i = (r:num -> num) i)', '(!q. q < mb \\/ mb + 32 <= q ==> h1 q = (h:num -> num) q)']
    L.append('primrec qsame: (!r1 z1 c1 p1 h1 nf1 vf1 ys us zz cc pp ns nq vq mb r h. qsame (Mach r1 z1 c1 p1 h1 nf1 vf1) ys us zz cc pp ns nq vq mb r h <=>\n  %s);' % ' /\\\n  '.join(qs))
    L.append('primrec qagree: (!s mb (r:num -> num) (h:num -> num). qagree Qu s mb r h <=> T) /\\\n  (!ys us zz cc pp ns nq vq s mb r h. qagree (Qs ys us zz cc pp ns nq vq) s mb r h <=> qsame s ys us zz cc pp ns nq vq mb r h);')
    return '\n\n'.join(L) + '\n'
