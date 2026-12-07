import itertools
from cond import parse, show


class Lin:
    def __init__(self, c, vs):
        self.c = c
        self.vs = vs

    def concrete(self):
        return not self.vs


def ev(e, W):
    k = e[0]
    if k == 'var':
        assert e[1] == 'w'
        return W
    if k == 'num':
        return Lin(e[1], [])
    if k in ('DIV', 'MOD'):
        a = ev(e[1], W)
        b = ev(e[2], W)
        if a is None or b is None or not b.concrete():
            return None
        n = b.c
        kk = n.bit_length() - 1
        if n != 1 << kk:
            if a.concrete():
                return Lin(a.c // n if k == 'DIV' else a.c % n, [])
            return None
        for v, pos, wd in a.vs:
            if pos < kk < pos + wd:
                return None
        if k == 'DIV':
            return Lin(a.c >> kk, [(v, pos - kk, wd) for v, pos, wd in a.vs if pos >= kk])
        return Lin(a.c & (n - 1), [(v, pos, wd) for v, pos, wd in a.vs if pos + wd <= kk])
    if k in ('+', '*'):
        a, b = ev(e[1], W), ev(e[2], W)
        if a and b and a.concrete() and b.concrete():
            return Lin(a.c + b.c if k == '+' else a.c * b.c, [])
        return None
    raise ValueError(k)


def truth(e, W):
    k = e[0]
    if k == 'and':
        a = truth(e[1], W)
        if a is False:
            return False
        b = truth(e[2], W)
        if b is False:
            return False
        if a is True:
            return b
        if b is True:
            return a
        return ('and', a, b)
    if k == 'or':
        a = truth(e[1], W)
        if a is True:
            return True
        b = truth(e[2], W)
        if b is True:
            return True
        if a is False:
            return b
        if b is False:
            return a
        return ('or', a, b)
    if k == 'not':
        a = truth(e[1], W)
        if a in (True, False):
            return not a
        return ('not', a)
    a, b = ev(e[1], W), ev(e[2], W)
    if a is None or b is None:
        return ('?', show(e))
    if a.concrete() and b.concrete():
        return {'=': a.c == b.c, '<': a.c < b.c, '<=': a.c <= b.c}[k]
    if k == '=' and b.concrete():
        mask = 0
        for v, pos, wd in a.vs:
            mask |= ((1 << wd) - 1) << pos
        if (b.c & ~mask) != a.c:
            return False
        return ('fields', tuple((v, (b.c >> pos) & ((1 << wd) - 1)) for v, pos, wd in a.vs))
    if k in ('<', '<=') and b.concrete():
        hi = a.c + sum(((1 << wd) - 1) << pos for v, pos, wd in a.vs)
        if (k == '<' and hi < b.c) or (k == '<=' and hi <= b.c):
            return True
        if (k == '<' and a.c >= b.c) or (k == '<=' and a.c > b.c):
            return False
    if k in ('<', '<=') and a.concrete():
        hi = b.c + sum(((1 << wd) - 1) << pos for v, pos, wd in b.vs)
        if (k == '<' and a.c < b.c) or (k == '<=' and a.c <= b.c):
            return True
        if (k == '<' and a.c >= hi) or (k == '<=' and a.c > hi):
            return False
    return ('rel', k, tuple(a.vs), a.c, tuple(b.vs), b.c)


def word(f, vals):
    c = f['const']
    vs = []
    for name, pos, wd in f['fields']:
        if name in vals:
            c |= vals[name] << pos
        else:
            vs.append((name, pos, wd))
    return Lin(c, vs)


def cases(f):
    widths = {n: wd for n, _, wd in f['fields']}
    sm = f['small']
    for combo in itertools.product(*[range(1 << widths[s]) for s in sm]):
        yield dict(zip(sm, combo))


class Straddle(Exception):
    pass


def ev2(e, W, ab):
    k = e[0]
    if k == 'var':
        return W
    if k == 'num':
        return Lin(e[1], [])
    if k in ('DIV', 'MOD'):
        a = ev2(e[1], W, ab)
        b = ev2(e[2], W, ab)
        n = b.c
        kk = n.bit_length() - 1
        if a.concrete():
            return Lin(a.c // n if k == 'DIV' else a.c % n, [])
        assert n == 1 << kk
        for v, pos, wd in a.vs:
            if pos < kk < pos + wd:
                raise Straddle((v, ab[v] + kk - pos))
        if k == 'DIV':
            return Lin(a.c >> kk, [(v, pos - kk, wd) for v, pos, wd in a.vs if pos >= kk])
        return Lin(a.c & (n - 1), [(v, pos, wd) for v, pos, wd in a.vs if pos + wd <= kk])
    if k in ('+', '*'):
        a, b = ev2(e[1], W, ab), ev2(e[2], W, ab)
        if a.concrete() and b.concrete():
            return Lin(a.c + b.c if k == '+' else a.c * b.c, [])
        raise ValueError('nonlinear')
    raise ValueError(k)


def splitw(f, vals, conds):
    parts = [(n, p, w) for n, p, w in f['fields'] if n not in vals]
    c = f['const']
    for n, p, w in f['fields']:
        if n in vals:
            c |= vals[n] << p
    while True:
        ab = {n: p for n, p, w in parts}
        W = Lin(c, list(parts))
        try:
            for e in conds:
                walk(e, W, ab)
            return W, parts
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


def walk(e, W, ab):
    k = e[0]
    if k in ('and', 'or'):
        walk(e[1], W, ab)
        walk(e[2], W, ab)
    elif k == 'not':
        walk(e[1], W, ab)
    elif k in ('=', '<', '<='):
        ev2(e[1], W, ab)
        ev2(e[2], W, ab)
    else:
        ev2(e, W, ab)
