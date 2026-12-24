import os
import re
from core import *
from leaves import leaves, params, fields, RL, WL
from vec import vleaves

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..') + '/'


def decode_lines():
    t = open(ROOT + 'prover/theories/machine.thy').read()
    i = t.index('define decode w =')
    j = t.index('Undefined;', i)
    body = t[i + len('define decode w ='):j].strip().split('\n')
    out = []
    for ln in body:
        ln = ln.strip()
        assert ln.startswith('if ') and ln.endswith(' else'), ln
        ln = ln[3:-5]
        k = ln.index(' then ')
        while not balanced_ok(ln[:k]):
            k = ln.index(' then ', k + 1)
        out.append((ln[:k], ln[k + 6:]))
    return out


def balanced_ok(s):
    return s.count('(') == s.count(')')


def args(s):
    out = []
    i = 0
    s = s.strip()
    while i < len(s):
        if s[i] == ' ':
            i += 1
            continue
        if s[i] == '(':
            d = 0
            j = i
            while True:
                if s[j] == '(':
                    d += 1
                elif s[j] == ')':
                    d -= 1
                    if d == 0:
                        break
                j += 1
            out.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < len(s) and s[j] != ' ':
                j += 1
            out.append(s[i:j])
            i = j
    return out


def unparen(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')') and balanced_ok(s[1:-1]) and _wrap(s):
        s = s[1:-1].strip()
    return s


def _wrap(s):
    d = 0
    for k, ch in enumerate(s):
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
            if d == 0 and k != len(s) - 1:
                return False
    return True


VL = {
    'Vmov': ('qvmov', ['d', 'n'], [], [('vn', 'n')], False),
    'Vceq': ('qvceq', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vmin': ('qvmn', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vminv': ('qvminv', ['d', 'n'], [], [('vn', 'n')], False),
    'Vfadd': ('qvfadd', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vfmul': ('qvfmul', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vfmovd': ('qvfmovd', ['d', 'n'], [('rn', 'n')], [], False),
    'Vfmovx': ('qvfmovx', ['d', 'n'], [], [('vn', 'n')], False),
    'Vldr': ('qvldr', ['w', 't', 'n', 'm'], [('rn', 'n'), ('rm', 'm')], [], True),
    'Vadd4': ('qvadd4', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Veor': ('qveor', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vshl4': ('qvshl4', ['d', 'n', 'k'], [], [('vn', 'n')], False),
    'Vsri4': ('qvsri4', ['n', 'm', 'k'], [], [('va', 'n'), ('vb', 'm')], False),
    'Vext': ('qvext', ['d', 'n', 'm', 'k'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vinsh': ('qvinsh', ['n', 'm'], [('rm', 'm')], [('va', 'n')], False),
    'Vmovh': ('qvmovh', ['d', 'n'], [], [('vn', 'n')], False),
    'Vand': ('qvand', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vhi': ('qvhi', ['d', 'n', 'm'], [], [('vn', 'n'), ('vm', 'm')], False),
    'Vshrn': ('qvshrn', ['d', 'n'], [], [('vn', 'n')], False),
}
NONE = 'wdecode w'


def leafmap():
    M = {}
    for l in leaves():
        head = l['ctor'].replace('(', ' ').split()
        h = head[1] if head[0] in ('Ext',) else head[0]
        fs = fields(l)
        M[h] = (l['name'], fs, l['reads'], l['vreads'], l['mem'])
    M.update(VL)
    return M


def leaf_call(term, M):
    term = 'Undefined' if term == NONE else unparen(term)
    a = args(term)
    if a[0] == 'reg':
        return '(if %s = 31 then %s else %s)' % (a[1], leaf_call('Undefined', M), leaf_call(a[2], M))
    if a[0] in ('Ext', 'Vector'):
        return leaf_call(a[1], M)
    name, fs, reads, vreads, mem = M[a[0]]
    vals = a[1:]
    assert len(vals) == len(fs), (term, fs)
    env = dict(zip(fs, vals))
    ps = list(vals)
    for rp, e in reads:
        ps.append('(RG %s %s)' % (env.get(e, e), XS))
    for vp, e in vreads:
        ps.append('(VG %s %s)' % (env.get(e, e), WS))
    ps += ['z', 'c', 'p', 'nf', 'vf']
    if mem:
        ps += RL.split() + WL.split()
    ps.append(S)
    return '(%s %s)' % (name, ' '.join(ps))


def qrun_def():
    M = leafmap()
    lines = []
    for c, l in decode_lines():
        lines.append('if %s then %s else' % (c, leaf_call(l, M)))
    lines.append(leaf_call('Undefined', M))
    return 'define qrun w z c p %s %s %s nf vf =\n  %s;' % (RL, WL, S, '\n  '.join(lines))


def leaf_tac(term, M):
    if term == NONE:
        return 'rewrite [none]; ' + leaf_tac('Undefined', M)
    term = unparen(term)
    a = args(term)
    if a[0] == 'reg':
        return 'apply qgo_if { intro; %s } { intro; %s }' % (leaf_tac('Undefined', M), leaf_tac(a[2], M))
    if a[0] in ('Ext', 'Vector'):
        if a[0] == 'Vector':
            return leaf_tac(a[1], M)
        return leaf_tac(a[1], M)
    name, fs, reads, vreads, mem = M[a[0]]
    if a[0] in VL:
        nb = len([x for x in ['n', 'm'] if x in fs])
    else:
        nb = len(set(e for _, e in reads + vreads if not e.isdigit()))
    return 'apply %s_ok { assumption }%s' % (name, ' { apply m32 }' * nb)


def qrun_thm():
    M = leafmap()
    L = []
    L.append('''theorem m32: !a. MOD a 32 < 32
proof intro; have p "0 < 32" { arith }; note t div_mod "a" "32"; cases t; assumption qed''')
    L.append('''theorem qgo_if: !b x y i j R W (r:num -> num) z c p (h:num -> num) nf vf mb. (b ==> qagree x (go i R W r z c p h nf vf) mb r h) ==> (~b ==> qagree y (go j R W r z c p h nf vf) mb r h) ==> qagree (if b then x else y) (go (if b then i else j) R W r z c p h nf vf) mb r h
proof intro; cases "b" { simp [h3]; apply h1; assumption } { simp [h3]; apply h2; assumption } qed''')
    L.append(qrun_def())
    tac = leaf_tac('Undefined', M)
    for c, l in reversed(decode_lines()):
        tac = 'apply qgo_if { intro; %s } { intro; %s }' % (leaf_tac(l, M), tac)
    L.append('''theorem qrun_go: !w z c p %s %s %s r h nf vf. wdecode w = Undefined ==> qin %s r h ==> qagree (qrun w z c p %s %s %s nf vf) (go (decode w) (qR %s) (qR %s) r z c p h nf vf) mb r h
proof
  intro
  have none "wdecode w = Undefined" { assumption }
  unfold [qrun_def, decode_def, reg_def]
  %s
qed''' % (RL, WL, S, S, RL, WL, S, RL, WL, tac))
    return '\n\n'.join(L)
