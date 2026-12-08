import re
from core import *
from leaves import *


def rec(name, args, base, step, ty):
    bind = ' '.join('(%s:num)' % a for a in args)
    lam0 = '\\%s. %s' % (bind, base)
    gty = ' -> '.join(['num'] * len(args) + [ty])
    lam1 = '\\(g:%s) (k:num) %s. %s' % (gty, ' '.join(args), step.replace('REC k ', 'g '))
    A = ' '.join(args)
    return '''theorem %s_exists: ?g. (!%s. g 0 %s = %s) /\\
  (!k %s. g (SUC k) %s = (%s))
proof
  use num_rec "%s" "%s"
  exists "g"; split >> intro >> simp
qed

specify %s_def %s %s_exists;

theorem %s_code: !k %s. %s k %s = if k = 0 then %s else %s
proof
  intro; cases "k = 0"
  { rewrite [h1]; simp [%s_def] }
  { have d "1 <= k" { arith }
    note m diff_spec "k" "1"
    have e "SUC (DIFF k 1) = k" { rewrite [arith_suc_add]; arith }
    have g "%s k %s = %s (SUC (DIFF k 1)) %s" { rewrite [e] }
    have nz "(k = 0) <=> F" { split { intro; absurd } { intro; absurd } }
    rewrite [g, nz, cond_false, %s_def] }
qed''' % (name, A, A, base, A, A, step.replace('REC', 'g'), lam0, lam1, name, name, name,
          name, A, name, A, base, re.sub(r'\bk\b', '(DIFF k 1)', step.replace('REC', name)),
          name, name, A, name, A, name)


def lemmas2():
    L = []
    L.append('define qget sf n rn = MOD (if n = 31 then 0 else rn) (alim sf);')
    L.append('define qR l1 h1 l2 h2 a = (l1 <= a /\\ a < h1) \\/ (l2 <= a /\\ a < h2);')
    L.append('define qout k a mb = ~(mb <= a /\\ a + k <= mb + 32);')
    L.append(rec('qrr', ['a', 'l1', 'h1', 'l2', 'h2'], 'T', 'qR l1 h1 l2 h2 (a + k) /\\ REC k a l1 h1 l2 h2', 'bool'))
    L.append(rec('qld', ['a', 'mb'] + MS.split(), '0', 'MB (DIFF a mb) %s + 256 * REC k (a + 1) mb %s' % (MS, MS), 'num'))
    L.append('''theorem qrr_ok: !k a l1 h1 l2 h2. qrr k a l1 h1 l2 h2 <=> (!j. j < k ==> qR l1 h1 l2 h2 (a + j))
proof
  apply num_induct
  { intro; rewrite [qrr_def]; split { intro; intro; arith } { intro; simp } }
  { intro; rewrite [qrr_def, h1]
    split
    { intro; intro; cases "j = n" { rewrite [h5]; assumption } { apply h3; arith } }
    { intro; split { apply h2; arith } { intro; apply h2; arith } } }
qed''')
    L.append('''theorem qrr_back: !k a l1 h1 l2 h2. (!j. j < k ==> qR l1 h1 l2 h2 (a + j)) <=> qrr k a l1 h1 l2 h2
proof intro; rewrite [qrr_ok] qed''')
    L.append('''theorem aget_q: !sf (r:num -> num) n. aget sf r n = qget sf n (r n)
proof intro; unfold [aget_def, qget_def] qed''')
    L.append('''theorem aput_q: !sf (r:num -> num) d v. aput sf r d v = qwr r (~(d = 31)) d (MOD v (alim sf))
proof intro; unfold [aput_def, qwr_def]; cases "d = 31" >> simp qed''')
    L.append('''theorem aputsp_q: !sf (r:num -> num) d v. aputsp sf r d v = qwr r T d (MOD v (alim sf))
proof intro; unfold [aputsp_def, qwr_def]; simp qed''')
    L.append('''theorem update_q: !(r:num -> num) d v. UPDATE r d v = qwr r T d v
proof intro; unfold [qwr_def]; simp qed''')
    L.append('''theorem awb_q: !(r:num -> num) n am off. awb r n am off = qwr r (~(am = 0)) n (WADD (r n) off)
proof intro; unfold [awb_def, qwr_def]; cases "am = 0" >> simp qed''')
    L.append('''theorem qwr_f: !(r:num -> num) d v. qwr r F d v = r
proof intro; unfold [qwr_def]; simp qed''')
    L.append('''theorem qvw_f: !(r:num -> num) d v. qvw r F d v = r
proof intro; unfold [qvw_def]; simp qed''')
    L.append('''theorem store_zero: !h a v. store 0 h a v = h
proof intro; rewrite [store_def] qed''')
    L.append('''theorem store_one: !h a v. qwr h T a (MOD v 256) = store 1 h a v
proof
  intro; unfold [qwr_def]
  have s "!n (h:num -> num) a v. store (SUC n) h a v = store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { intro; rewrite [store_def] }
  note t s "0" "h" "a" "v"
  unfold_at t [arith_suc_0, store_def]
  rewrite [h1, cond_true]
qed''')
    L.append('''theorem aok_q: !l1 h1 l2 h2 (r:num -> num) n a k. aok (qR l1 h1 l2 h2) r n a k <=> (~(n = 31) \\/ MOD (r 31) 16 = 0) /\\ a + k <= WORD /\\ qrr k a l1 h1 l2 h2
proof intro; unfold [aok_def]; rewrite [qrr_ok] qed''')
    L.append('''theorem qagree_if: !b x y s mb (r:num -> num) (h:num -> num). (b ==> qagree x s mb r h) ==> (~b ==> qagree y s mb r h) ==> qagree (if b then x else y) s mb r h
proof intro; cases "b:bool" { simp; apply h1; assumption } { simp; apply h2; assumption } qed''')
    cases = []
    for i in range(32):
        cases.append(i)
    def split32(var, goal_tac):
        s = ''
        for i in range(31):
            s += '{ have e "%s = %d" { assumption }; rewrite [e]; %s } { ' % (var, i, goal_tac) if False else ''
        return s
    def nested(var, tac, lo=0, hi=32):
        if hi - lo == 1:
            return 'have e "%s = %d" { arith }; rewrite [e]; %s' % (var, lo, tac)
        mid = (lo + hi) // 2
        return 'cases "%s < %d" { %s } { %s }' % (var, mid, nested(var, tac, lo, mid), nested(var, tac, mid, hi))
    L.append('''theorem qrg: !%s (r:num -> num) (h:num -> num) n. qin %s r h ==> n < 32 ==> RG n %s = r n
proof
  intro; unfold_at h1 [qin_def]
  %s
qed''' % (S, S, XS, nested('n', 'simp [RG_def, h1]')))
    L.append('''theorem qmbr: !%s (r:num -> num) (h:num -> num) j. qin %s r h ==> j < 32 ==> h (mb + j) = MB j %s /\\ MB j %s < 256
proof
  intro; unfold_at h1 [qin_def]
  %s
qed''' % (S, S, MS, MS, nested('j', 'simp [MB_def, h1]')))
    QS = ' '.join('"%s"' % x for x in S.split())
    L.append('''theorem qld_ok: !k %s (r:num -> num) (h:num -> num) a. qin %s r h ==> mb <= a /\\ a + k <= mb + 32 ==> load k h a = qld k a mb %s
proof
  apply num_induct
  { intro; rewrite [load_def, qld_def] }
  { intro; rewrite [load_def, qld_def]
    have b "h a = MB (DIFF a mb) %s"
      { note d diff_spec "a" "mb"
        have dd "a = mb + DIFF a mb" { apply d; assumption }
        have e "mb + DIFF a mb = a" { arith }
        note t qmbr %s "r" "h" "DIFF a mb"
        have u "h (mb + DIFF a mb) = MB (DIFF a mb) %s /\\ MB (DIFF a mb) %s < 256" { apply t; arith }
        have v "h (mb + DIFF a mb) = MB (DIFF a mb) %s" { cases u; assumption }
        unfold_at v [e]; assumption }
    have i "load n h (a + 1) = qld n (a + 1) mb %s" { apply h1 %s "r" "h" "a + 1" { assumption } { arith } { arith } }
    rewrite [b, i] }
qed''' % (S, S, MS, MS, QS, MS, MS, MS, MS, QS))
    for nm, kk, aa, prem, K in [('qld_win', 'k', 'a', '~qout k a mb', 'k'), ('qld_lo', 'k', 'a', '~qout (2 * k) a mb', '2 * k'), ('qld_hi', 'k', '(a + k)', '~qout (2 * k) a mb', '2 * k')]:
        L.append('''theorem %s: !k %s (r:num -> num) (h:num -> num) a. qin %s r h ==> %s ==> load %s h %s = qld %s %s mb %s
proof
  intro; unfold_at h2 [qout_def]
  have w1 "mb <= a" { cases "mb <= a" { assumption } { contradiction; apply h2; intro; arith } }
  have w2 "a + %s <= mb + 32" { cases "a + %s <= mb + 32" { assumption } { contradiction; apply h2; intro; arith } }
  note t qld_ok "%s" %s "r" "h" "%s"
  apply t { arith } { arith }
qed''' % (nm, S, S, prem, kk, aa, kk, aa, MS, K, K, kk, QS, aa))
    L.append('''theorem qbyte: !%s (r:num -> num) (h:num -> num) a. qin %s r h ==> ~qout 1 a mb ==> h a = MB (DIFF a mb) %s
proof
  intro; unfold_at h2 [qout_def]
  have w1 "mb <= a" { cases "mb <= a" { assumption } { contradiction; apply h2; intro; arith } }
  have w2 "a + 1 <= mb + 32" { cases "a + 1 <= mb + 32" { assumption } { contradiction; apply h2; intro; arith } }
  note d diff_spec "a" "mb"
  have dd "a = mb + DIFF a mb" { apply d; assumption }
  have e "mb + DIFF a mb = a" { arith }
  note t qmbr %s "r" "h" "DIFF a mb"
  have u "h (mb + DIFF a mb) = MB (DIFF a mb) %s /\\ MB (DIFF a mb) %s < 256" { apply t; arith }
  have v "h (mb + DIFF a mb) = MB (DIFF a mb) %s" { cases u; assumption }
  unfold_at v [e]; assumption
qed''' % (S, S, MS, QS, MS, MS, MS))
    return '\n\n'.join(L) + '\n'


SIMP = 'qbeq_eq, qrr_back, go_def, ago_def, qmach_def, qwr_f, qvw_f, store_zero, aget_q, agetsp_def, aput_q, aputsp_q, update_q, awb_q, aaddr_def, aok_q, store_one, aadd_def, alogic_def, amem_def, apair_def'


QSG = ' '.join('"%s"' % x for x in S.split())


def subst_reads(x, l):
    for rp, e in l['reads']:
        x = re.sub(r'\b%s\b' % rp, '(r %s)' % e, x)
    return x


def balanced(s, i):
    d = 0
    j = i
    while True:
        ch = s[j]
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
            if d < 0:
                return j
        elif ch == ' ' and d == 0:
            return j
        j += 1


def loads_in(t):
    out = []
    for m in re.finditer(r'qld ', t):
        i = m.end()
        j = balanced(t, i)
        k = t[i:j]
        i2 = j + 1
        j2 = balanced(t, i2)
        a = t[i2:j2]
        out.append((k, a))
    return out


def proof_tree(t, l, ctx):
    if t[0] == 'if':
        return 'apply qagree_if { intro; %s } { intro; %s } ' % (proof_tree(t[2], l, ctx), proof_tree(t[3], l, ctx))
    pre = ''
    names = []
    txt = t[1]
    bad = txt.split()[1] if not txt.startswith('qfin (') else None
    m = re.match(r'qfin \(qout (\S+|\(.*?\)) ', txt)
    pair = '(qout (2 *' in txt
    for i, (k, a) in enumerate(loads_in(txt)):
        k2, a2 = subst_reads(k, l), subst_reads(a, l)
        if pair:
            if a2.endswith('+ %s)' % k2):
                base = a2[1:-len(' + %s)' % k2)]
                pre += 'note ld%d qld_hi "%s" %s "r" "h" "%s"; ' % (i, k2, QSG, base)
            else:
                pre += 'note ld%d qld_lo "%s" %s "r" "h" "%s"; ' % (i, k2, QSG, a2)
        else:
            pre += 'note ld%d qld_win "%s" %s "r" "h" "%s"; ' % (i, k2, QSG, a2)
        names.append('ld%d' % i)
    for x in l['extra']:
        kind, arg = x.split(' ', 1)
        if kind == 'byte':
            pre += 'note hb qbyte %s "r" "h" "%s"; ' % (QSG, arg)
            names.append('hb')
    return 'apply qfin_ok { assumption } { intro; %ssimp [%s%s] }' % (pre, SIMP, ''.join(', ' + x for x in names))


def leafthm(l):
    fs = fields(l)
    reads = l['reads']
    args = []
    for p in params(l):
        if p in [r for r, _ in reads]:
            args.append('(RG %s %s)' % (dict(reads)[p], XS))
        elif p in [v for v, _ in l['vreads']]:
            args.append('(VG %s %s)' % (dict(l['vreads'])[p], WS))
        else:
            args.append(p)
    bounds = sorted(set(e for _, e in reads + l['vreads'] if not e.isdigit()))
    prem = ''.join('%s < 32 ==> ' % b for b in bounds)
    R = '(qR %s)' % RL if l['mem'] else 'R'
    Wp = '(qR %s)' % WL if l['mem'] else 'W'
    binders = ' '.join(fs + ['z', 'c', 'p', 'nf', 'vf'] + (RL.split() + WL.split() if l['mem'] else ['R', 'W']) + S.split() + ['r', 'h'])
    stmt = '!%s. qin %s r h ==> %sqagree (%s %s %s) (go (%s) %s %s r z c p h nf vf) mb r h' % (binders, S, prem, l['name'], ' '.join(args), S, l['ctor'], R, Wp)
    pre = []
    seen = set()
    for rp, e in reads:
        if e in seen:
            continue
        seen.add(e)
        if e.isdigit():
            pre.append('have e%s "RG %s %s = r %s" { note t qrg %s "r" "h" "%s"; apply t; arith }' % (e, e, XS, e, QSG, e))
        else:
            pre.append('note e%s qrg %s "r" "h" "%s"' % (e, QSG, e))
    rw = ', '.join('e' + e for e in sorted(seen))
    lines = ['theorem %s_ok: %s' % (l['name'], stmt), 'proof', '  intro']
    lines += ['  ' + x for x in pre]
    if rw:
        lines.append('  rewrite [%s]' % rw)
    lines.append('  unfold [%s_def]' % l['name'])
    lines.append('  ' + proof_tree(l['body'], l, None))
    lines.append('qed')
    return '\n'.join(lines)
