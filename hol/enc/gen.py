import sys, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lemA import case_lemma, LINES
from cond import parse
from sym import cases
from forms import F
from wfa import WFA, peval, resid
from cond import show


def own_line(f):
    head = f['ctor'].split()[0]
    idx = [i for i, (c, l) in enumerate(LINES) if ('Ext (%s ' % head) in l]
    if f['name'] == 'ldstu':
        return idx[0]
    if f['name'] == 'ldst9':
        return idx[1]
    return idx[0]


def subst(t, vals):
    for k, v in vals.items():
        t = re.sub(r'\b%s\b' % k, str(v), t)
    return t


def case_list(f):
    out = []
    for vals0 in cases(f):
        vals = dict(vals0)
        while True:
            hy = []
            ok = True
            fix = None
            for c in WFA[f['name']]:
                r = peval(parse(c), vals)
                if r is False:
                    ok = False
                    break
                if r is None:
                    e = resid(parse(c), vals)
                    for part in conjs(e):
                        if part[0] == '=' and part[1][0] == 'var' and part[2][0] == 'num':
                            fix = (part[1][1], part[2][1])
                    hy.append(show(e))
            if ok and fix:
                vals[fix[0]] = fix[1]
                continue
            break
        if ok:
            out.append((vals0, vals, hy))
    return out


def conjs(e):
    if e[0] == 'and':
        return conjs(e[1]) + conjs(e[2])
    return [e]


def all_lemmas(only=None):
    out = []
    for f in F:
        if only and f['name'] not in only:
            continue
        own = own_line(f)
        for vals0, vals, hy in case_list(f):
            name = 'deca_%s_%s' % (f['name'], '_'.join(str(vals0[s]) for s in f['small'])) if vals0 else 'deca_%s' % f['name']
            out.append((f, vals, hy, name, case_lemma(f, vals, own, ['(%s)' % h for h in hy], name)))
    return out


if __name__ == '__main__':
    only = sys.argv[1:] or None
    L = all_lemmas(only)
    print('\n\n'.join(x[-1] for x in L))
    print(len(L), file=sys.stderr)
