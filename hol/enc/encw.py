import sys, os, re, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen import all_lemmas, case_list
from forms import F
from wfa import WFA


def word(f):
    return ' + '.join([str(f['const'])] + [('%d * %s' % (1 << p, n)) if p else n for n, p, w in f['fields']])


def ctor_term(f):
    hd = f['ctor'].split()
    return '%s %s' % (hd[0], ' '.join('(%s)' % f['args'][a] for a in hd[1:]))


def fvars(f):
    return [n for n, p, w in f['fields']]


def statement(f):
    rng = ['%s < %d' % (n, 1 << w) for n, p, w in f['fields']]
    hy = rng + ['(%s)' % c for c in WFA[f['name']]]
    return '!%s. %s ==> decode (%s) = Ext (%s)' % (' '.join(fvars(f)), ' ==> '.join(hy), word(f), ctor_term(f))


def concl(text):
    first = text.split('\n')[0]
    return first[first.rindex('==> ') + 4:]


def encw(f, lem):
    name = 'encw_' + f['name']
    small = f['small']
    width = {n: w for n, p, w in f['fields']}
    nr = len(f['fields'])
    nw = len(WFA[f['name']])
    out = ['theorem %s: %s' % (name, statement(f)), 'proof', '  intro_as %s; %s' % (' '.join(fvars(f)), '; '.join('take %s' % x for x in ['r%d' % i for i in range(nr)] + ['q%d' % i for i in range(nw)]))]
    byv0 = [v0 for x, v0 in lem]
    dom = {}
    for s in small:
        dom[s] = list(range(1 << width[s])) if width[s] <= 3 else sorted(set(v[s] for v in byv0))
        tac = 'assumption | arith | ' + ' | '.join('cases q%d >> arith' % j for j in range(nw)) if nw else 'arith'
        out.append('  have c_%s "%s" { %s }' % (s, ' \\/ '.join('%s = %d' % (s, v) for v in dom[s]), tac))
    byv = {tuple(v0[s] for s in small): (vals, nm, txt) for (ff, vals, hy, nm, txt), v0 in lem}

    def rec(i, path, ind):
        if i == len(small):
            key = tuple(path)
            sh = '; '.join('simp_hyp q%d' % j for j in range(nw))
            if key not in byv:
                return [ind + (sh or 'arith')]
            vals, nm, txt = byv[key]
            c = concl(txt)
            w0 = c[len('decode ('):c.index(') = Ext')]
            body = []
            if sh:
                body.append(sh)
            body.append('have t "%s" { apply %s >> assumption | arith | simp }' % (c, nm))
            body.append('have e "%s = %s" { arith }' % (word(f), w0))
            body.append('rewrite [e, t]; simp')
            return [ind + '; '.join(body)]
        s = small[i]
        res = [ind + 'cases c_%s' % s]
        for v in dom[s]:
            res += [ind + '{']
            res += rec(i + 1, path + [v], ind + '  ')
            res += [ind + '}']
        return res
    out += rec(0, [], '  ')
    out.append('qed')
    return '\n'.join(out)


def run(only=None):
    res = []
    for f in F:
        if only and f['name'] not in only:
            continue
        L = all_lemmas([f['name']])
        cl = case_list(f)
        lem = [(x, c[0]) for x, c in zip(L, cl)]
        res.append(([x[-1] for x in L], encw(f, lem)))
    return res


if __name__ == '__main__':
    only = sys.argv[1:] or None
    hdr = open(os.path.join(HERE, '..', '..', 'prover', 'theories', 'decoding.thy')).read().split('\n\n')[0]
    parts = [hdr]
    for ds, e in run(only):
        parts += ds + [e]
    print('\n\n'.join(parts))
