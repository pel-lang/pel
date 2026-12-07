import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'exec'))
from run import decode_lines, args as targs, unparen
from cond import parse, show, atom
from sym import Lin, Straddle, ev2, cases
from forms import F

LINES = [(parse(c), l) for c, l in decode_lines()]
CTEXT = [c for c, l in decode_lines()]


def symb(e, W, ab):
    k = e[0]
    if k == 'and':
        a = tv(e[1], W, ab)
        if a is False:
            return symb(e[1], W, ab)
        return symb(e[1], W, ab) or symb(e[2], W, ab)
    if k == 'or':
        a = tv(e[1], W, ab)
        if a is True:
            return symb(e[1], W, ab)
        return symb(e[1], W, ab) or symb(e[2], W, ab)
    if k == 'not':
        return symb(e[1], W, ab)
    a, b = ev2(e[1], W, ab), ev2(e[2], W, ab)
    return not (a.concrete() and b.concrete())


def tv(e, W, ab):
    k = e[0]
    if k == 'and':
        a = tv(e[1], W, ab)
        if a is False:
            return False
        b = tv(e[2], W, ab)
        if b is False:
            return False
        return True if (a is True and b is True) else ('and', a, b)
    if k == 'or':
        a = tv(e[1], W, ab)
        if a is True:
            return True
        b = tv(e[2], W, ab)
        if b is True:
            return True
        return False if (a is False and b is False) else ('or', a, b)
    if k == 'not':
        a = tv(e[1], W, ab)
        return (not a) if a in (True, False) else ('not', a)
    a, b = ev2(e[1], W, ab), ev2(e[2], W, ab)
    if a.concrete() and b.concrete():
        return {'=': a.c == b.c, '<': a.c < b.c, '<=': a.c <= b.c}[k]
    if k == '=' and b.concrete():
        mask = 0
        for v, pos, wd in a.vs:
            mask |= ((1 << wd) - 1) << pos
        if (b.c & ~mask) != a.c:
            return False
    return ('sym', k, a, b)


def analyse(f, vals, upto):
    parts = [(n, p, w) for n, p, w in f['fields'] if n not in vals]
    c = f['const']
    for n, p, w in f['fields']:
        if n in vals:
            c |= vals[n] << p
    while True:
        ab = {n: p for n, p, w in parts}
        W = Lin(c, list(parts))
        try:
            res = []
            for i, (e, l) in enumerate(LINES[:upto + 1]):
                t = tv(e, W, ab)
                res.append(t)
            leaf = LINES[upto][1]
            for x in subterms_leaf(leaf):
                ev2(x, W, ab)
            return W, parts, res
        except Straddle as s:
            v, cut = s.args[0]
            new = []
            for n, p, w in parts:
                if n == v:
                    new.append((n + 'l', p, cut - p))
                    new.append((n + 'h', cut, p + w - cut))
                else:
                    new.append((n, p, w))
            parts = new


def subterms_leaf(leaf):
    out = []
    for m in find_divmod(parse_leaf_terms(leaf)):
        out.append(m)
    return out


def parse_leaf_terms(leaf):
    import re
    from cond import P
    out = []
    for m in re.finditer(r'\b(DIV|MOD) ', leaf):
        p = P(leaf[m.start():].replace('then', ' ').replace('else', ' '))
        try:
            p.t = [t for t in p.t]
            e = p.app()
            out.append(e)
        except Exception:
            pass
    return out


def find_divmod(es):
    out = []
    for e in es:
        if e[0] in ('DIV', 'MOD'):
            out.append(e)
    return out


def lin(L):
    terms = [str(L.c)] if L.c or not L.vs else []
    for v, pos, wd in L.vs:
        terms.append(v if pos == 0 else '%d * %s' % (1 << pos, v))
    return ' + '.join(terms)


def divmods(e, acc):
    k = e[0]
    if k in ('DIV', 'MOD'):
        divmods(e[1], acc)
        acc.append(e)
    elif k in ('and', 'or', '=', '<', '<=', '+', '*'):
        divmods(e[1], acc)
        divmods(e[2], acc)
    elif k == 'not':
        divmods(e[1], acc)


REC = {}


def ev_rec(e, W, ab):
    v = ev2(e, W, ab)
    return v


def collect(e, W, ab, out):
    k = e[0]
    if k == 'and':
        a = collect(e[1], W, ab, out)
        if a is False:
            return False
        b = collect(e[2], W, ab, out)
        if b is False:
            return False
        return True if (a is True and b is True) else None
    if k == 'or':
        a = collect(e[1], W, ab, out)
        if a is True:
            return True
        b = collect(e[2], W, ab, out)
        if b is True:
            return True
        return False if (a is False and b is False) else None
    if k == 'not':
        a = collect(e[1], W, ab, out)
        return (not a) if a in (True, False) else None
    for x in (e[1], e[2]):
        facts(x, W, ab, out)
    t = tv(e, W, ab)
    return t if t in (True, False) else None


def facts(e, W, ab, out):
    if e[0] in ('DIV', 'MOD'):
        facts(e[1], W, ab, out)
        inner = ev2(e[1], W, ab)
        k = e[2][1]
        q = ev2(('DIV', e[1], e[2]), W, ab)
        r = ev2(('MOD', e[1], e[2]), W, ab)
        x = 'w' if e[1][0] == 'var' else lin(inner)
        key = (x, k)
        if key not in [o[0] for o in out] and not inner.concrete():
            out.append((key, '%s = %s /\\ MOD (%s) %d = %s' % ('DIV (%s) %d' % (x, k), lin(q), x, k, lin(r))))
    elif e[0] in ('+', '*'):
        facts(e[1], W, ab, out)
        facts(e[2], W, ab, out)


def case_lemma(f, vals, own, hyps, name):
    W, parts, res = analyse(f, vals, own)
    out = []
    for i, (e, l) in enumerate(LINES[:own + 1]):
        collect(e, W, ab_of(parts), out)
    for x in parse_leaf_terms(LINES[own][1]):
        facts(x, W, ab_of(parts), out)
    big = [(n, p, w) for n, p, w in f['fields'] if n not in vals]
    sub = {}
    for n, p, w in big:
        sub[n] = [(m, q, ww) for m, q, ww in parts if m == n or (m.startswith(n) and set(m[len(n):]) <= set('lh'))]
    c = f['const']
    for n, p, w in f['fields']:
        if n in vals:
            c |= vals[n] << p
    W0 = ' + '.join([str(c)] + [('%d * %s' % (1 << p, n)) if p else n for n, p, w in big])
    env = dict(vals)
    rhs = f['ctor'].split()
    argv = []
    for a in rhs[1:]:
        ex = f['args'][a]
        for k, v in vals.items():
            ex = subst(ex, k, str(v))
        argv.append('(%s)' % ex)
    goal = 'decode (%s) = Ext (%s %s)' % (W0, rhs[0], ' '.join(argv))
    bnds = ['%s < %d' % (n, 1 << w) for n, p, w in big]
    binders = ' '.join(n for n, p, w in big)
    stmt = 'theorem %s: !%s. %s ==> %s' % (name, binders, ' ==> '.join(bnds + hyps), goal) if big else 'theorem %s: %s' % (name, goal)
    L = [stmt, 'proof']
    L.append('  intro')
    L.append('  obtain "?w. w = %s" { exists "%s"; simp }' % (W0, W0))
    L.append('  have we0 "w = %s" { assumption }' % W0)
    L.append('  have back "%s = w" { rewrite [we0] }' % W0)
    L.append('  rewrite [back]')
    sps = []
    for n, p, w in big:
        sp = splits(n, w, [(m, q - p, ww) for m, q, ww in sub[n]])
        L += sp
        sps += [x.split('"')[0].split()[-1] for x in sp if x.strip().startswith('have s')]
    Wx = lin(W)
    L.append('  have we "w = %s" { rewrite [we0]%s; arith }' % (Wx, ''.join('; rewrite [%s]' % x for x in sps)))
    rnames = []
    for n, p, w in big:
        ps = [(m, q - p, ww) for m, q, ww in sub[n]]
        if len(ps) > 1:
            mine = [x for x in sps if x == 's' + n or x.startswith('s' + n)]
            L.append('  have r%s "%s = %s" { %s; arith }' % (n, lin(Lin(0, sorted(ps, key=lambda x: x[1]))), n, '; '.join('rewrite [%s]' % x for x in mine)))
            rnames.append('r' + n)
    k = len(bnds)
    for h in hyps:
        for j in range(nconj(parse(h))):
            k += 1
            used = [x for x in sps if re_has(conj_part(h, j), x[1:])]
            pass
    names = []
    for i, (key, fact) in enumerate(out):
        L.append('  have v%d "%s" { apply div_is { arith } { arith } }' % (i, fact))
        names.append('v%d' % i)
    K0 = len(bnds) + sum(nconj(parse(h)) for h in hyps)
    eqh = ['h%d' % (K0 + 2 + 3 * j) for j in range(len(sps))]
    L.append('  clear h%d we0 we back%s' % (K0 + 1, ''.join(' ' + x for x in eqh + sps)))
    V = ', '.join(names)
    rw = []
    for i, (e, l) in enumerate(LINES[:own + 1]):
        t = tv(e, W, ab_of(parts))
        if symb(e, W, ab_of(parts)):
            txt = CTEXT[i]
            if i < own:
                L.append('  have n%d "%s <=> F" { simp [%s]; arith }' % (i, txt, V))
            else:
                L.append('  have n%d "%s <=> T" { simp [%s] }' % (i, txt, V))
            rw.append('n%d' % i)
    L.append('  rewrite [decode_def]')
    if rw:
        L.append('  rewrite [%s]' % ', '.join(rw))
    L.append('  simp [reg_def%s]' % ''.join(', ' + x for x in names + rnames))
    L.append('qed')
    return '\n'.join(L)


def re_has(t, v):
    import re
    return re.search(r'\b%s\b' % v, t) is not None


def conj_part(h, j):
    parts = []
    def go(e):
        if e[0] == 'and':
            go(e[1])
            go(e[2])
        else:
            parts.append(show(e))
    go(parse(h))
    return parts[j]


def nconj(e):
    if e[0] == 'and':
        return nconj(e[1]) + nconj(e[2])
    return 1


def ab_of(parts):
    return {n: p for n, p, w in parts}


def subst(ex, k, v):
    import re
    return re.sub(r'\b%s\b' % k, v, ex)


def splits(n, w, pieces):
    if len(pieces) == 1:
        return []
    out = []
    def rec(name, lo, width, ps):
        if len(ps) == 1:
            return
        cut = min(q for m, q, ww in ps if m.startswith(name + 'h'))
        lname, hname = name + 'l', name + 'h'
        K = 1 << (cut - lo)
        H = 1 << (lo + width - cut)
        out.append('  obtain "?%s %s. %s = %s + %d * %s /\\ %s < %d /\\ %s < %d" { exists "MOD %s %d" "DIV %s %d"; have pk "0 < %d" { arith }; note dm div_mod "%s" "%d"; cases dm; split { arith } { split { assumption } { arith } } }'
                   % (lname, hname, name, lname, K, hname, lname, K, hname, H, name, K, name, K, K, name, K))
        out.append('  have s%s "%s = %s + %d * %s" { assumption }' % (name, name, lname, K, hname))
        rec(lname, lo, cut - lo, [x for x in ps if x[0].startswith(lname)])
        rec(hname, cut, lo + width - cut, [x for x in ps if x[0].startswith(hname)])
    rec(n, 0, w, sorted(pieces, key=lambda x: x[1]))
    return out
