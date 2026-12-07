import sys, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from forms import F, SZ
from wfa import WFA


def sub(t, env):
    def rep(m):
        x = m.group(0)
        if x in env:
            v = env[x]
            return v if re.fullmatch(r'\w+', v) else '(%s)' % v
        return x
    return re.sub(r'\b[a-z]\w*\b', rep, t)


def enc_env(f):
    return {n: f['enc'][n] for n, p, w in f['fields']}


def aword(f):
    e = enc_env(f)
    return ' + '.join([str(f['const'])] + [('%d * %s' % (1 << p, sub(n, e))) if p else sub(n, e) for n, p, w in f['fields']])


def body(f):
    e = enc_env(f)
    hd = f['ctor'].split()
    out = []
    for n, p, w in f['fields']:
        out.append('%s < %d' % (sub(n, e), 1 << w))
    for c in WFA[f['name']]:
        t = sub(c, e)
        if t in ('sf = sf',):
            continue
        out.append('(%s)' % t)
    for a in hd[1:]:
        x = sub(f['args'][a], e)
        if x != a:
            out.append('%s = %s' % (x, a))
    return out


def lhs(f):
    hd = f['ctor'].split()
    return '%s %s' % (hd[0], ' '.join(hd[1:]))


def binders(f):
    return ' '.join(f['ctor'].split()[1:])


LDC = 'am = 0 /\\ MOD off %s = 0 /\\ DIV off %s < 4096 /\\ ~(sz = 3 /\\ kd <= 1 /\\ n = 31)' % (SZ, SZ)


def forms_by_ctor():
    seen = []
    for f in F:
        c = f['ctor'].split()[0]
        if c not in [x[0] for x in seen]:
            seen.append((c, []))
        dict(seen)[c].append(f)
    return seen


def machine_text():
    enc, wf = [], []
    for c, fs in forms_by_ctor():
        f = fs[0]
        if len(fs) == 1:
            enc.append('(!%s. aencode (%s) = %s)' % (binders(f), lhs(f), aword(f)))
            wf.append('(!%s. awf (%s) <=> %s)' % (binders(f), lhs(f), ' /\\ '.join(body(f))))
        else:
            u, n = fs
            enc.append('(!%s. aencode (%s) = if %s then %s else %s)' % (binders(f), lhs(f), LDC, aword(u), aword(n)))
            wf.append('(!%s. awf (%s) <=> if %s then %s else %s)' % (binders(f), lhs(f), LDC, ' /\\ '.join(body(u)), ' /\\ '.join(body(n))))
    return 'primrec aencode:\n  ' + ' /\\\n  '.join(enc) + ';\n\nprimrec awf:\n  ' + ' /\\\n  '.join(wf) + ';\n'


if __name__ == '__main__':
    print(machine_text())


def trip_one(f, ctor):
    e = enc_env(f)
    hd = f['ctor'].split()
    W = aword(f)
    rhs = '%s %s' % (hd[0], ' '.join('(%s)' % sub(f['args'][a], e) for a in hd[1:]))
    eqs = [(sub(f['args'][a], e), a) for a in hd[1:] if sub(f['args'][a], e) != a]
    tac = ['have t "decode (%s) = Ext (%s)" { apply encw_%s >> assumption | simp }' % (W, rhs, f['name'])]
    tac.append('rewrite [t]')
    for i, (x, a) in enumerate(eqs):
        if re.fullmatch(r'\d+', x):
            tac.append('have a%d "%s = %s" { arith }' % (i, a, x))
        else:
            tac.append('have a%d "%s = %s" { assumption }' % (i, x, a))
    if eqs:
        tac.append('rewrite [%s]' % ', '.join('a%d' % i for i in range(len(eqs))))
    return W, tac


PRE = """theorem if_tn: !b (x:num) y. b ==> (if b then x else y) = x
proof intro; have e "b = T" { simp }; rewrite [e]; simp qed

theorem if_fn: !b (x:num) y. ~b ==> (if b then x else y) = y
proof intro; have e "b = F" { simp }; rewrite [e]; simp qed"""


def trip_text(c, fs):
    f = fs[0]
    st = '!%s. awf (%s) ==> decode (encode (Ext (%s))) = Ext (%s)' % (binders(f), lhs(f), lhs(f), lhs(f))
    out = ['theorem trip_%s: %s' % (c, st), 'proof', '  intro_as %s; take h' % binders(f)]
    if len(fs) == 1:
        W, tac = trip_one(f, c)
        out += ['  unfold_at h [awf_def]', '  rewrite [encode_def, aencode_def]']
        out += ['  ' + t for t in tac]
    else:
        u, n = fs
        out += ['  unfold_at h [awf_def, cond_imp]']
        out += ['  have iu "%s ==> %s" { assumption }' % (LDC, ' /\\ '.join(body(u)).replace('\\\\', '\\'))]
        out += ['  have i9 "~(%s) ==> %s" { assumption }' % (LDC, ' /\\ '.join(body(n)).replace('\\\\', '\\'))]
        out += ['  rewrite [encode_def, aencode_def]']
        out += ['  cases "%s"' % LDC]
        for g, lem, which in ((u, 'if_tn', 'iu'), (n, 'if_fn', 'i9')):
            W, tac = trip_one(g, c)
            out += ['  {', '    use %s' % which, '    have q "(if %s then %s else %s) = %s" { apply %s >> assumption }' % (LDC, aword(u), aword(n), W, lem), '    rewrite [q]']
            out += ['    ' + t for t in tac]
            out += ['  }']
    out.append('qed')
    return '\n'.join(out)
