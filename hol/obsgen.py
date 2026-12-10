import re, sys
root = sys.argv[1]
skip = {'cs_call', 'cs_callp', 'cs_ret'}
extra = {'tri_ex'}
names = {'tri_def': 'tro_def', 'tri_at': 'tro_at', 'tri_conseq': 'tro_conseq', 'tri_ex': 'tro_ex', 'cst_go': 'cst_go_o'}
picked = []
for fn in ['logic', 'pieces', 'closing']:
    s = open('%s/prover/theories/%s.thy' % (root, fn)).read()
    for p in re.split(r'\n(?=theorem |define |primrec |datatype |inductive )', s):
        if not p.startswith('theorem '):
            continue
        name = p.split(':')[0].split()[1]
        if (name.startswith('cs_') and name not in skip) or name in extra:
            picked.append((name, p.rstrip()))
            names.setdefault(name, name + '_o')
def rename(t):
    return re.sub(r'\b(tri_[a-z0-9_]+|cs_[a-z0-9_]+|cst_go)\b', lambda m: names.get(m.group(1), m.group(1)), t)
out = [open('%s/hol/obs_core.thy' % root).read().rstrip()]
for name, p in picked:
    i = p.find('\nproof')
    st, pr = p[:i], p[i:]
    head, rest = st.split(':', 1)
    m = re.match(r'\s*!([^.]*)\.', rest)
    rest = rest[:m.end() - 1] + ' ox oy' + rest[m.end() - 1:]
    body = rest + pr
    step = re.search(r'\bf p = ([^=]*?) ==>', rest)
    four = re.search(r'\bf \(WADD p 8\) = (Fad|Fml) 0 0 1 ==>', rest)
    if four:
        def obs(x, y):
            r1 = 'setv r 0 (dput %s)' % x
            r2 = 'setv (%s) 1 (dput %s)' % (r1, y)
            r3 = 'setv (%s) 0 (dput v)' % r2
            return 'lk (Fmx d 0) (%s) (WADD p 12) (lk (%s 0 0 1) (%s) (WADD p 8) (lk (Fmd 1 m) (%s) (WADD p 4) (lk (Fmd 0 n) r p ox)))' % (r3, four.group(1), r2, r1)
        body = re.sub(r'\btri f \(cst p r ', 'tro f ox oy (cst p r ', body)
        body = re.sub(r'\btri f \((?=cst p4 \(UPDATE \(fclob r a b v\))', 'tro f (%s) oy (' % obs('a', 'b'), body)
        body = re.sub(r'\btri f \(', 'tro f (%s) oy (' % obs('(r n)', '(r m)'), body)
    elif step:
        ins = step.group(1).strip()
        body = re.sub(r'\btri f \(cst p r ', 'tro f ox oy (cst p r ', body)
        body = re.sub(r'\btri f \(', 'tro f (lk (%s) r p ox) oy (' % ins.replace('\\', '\\\\'), body)
    else:
        body = re.sub(r'\btri f ', 'tro f ox oy ', body)
    h, b = body.split('\nproof', 1)
    out.append('theorem ' + names[name] + ':' + h + '\nproof' + rename(b))
out.append(open('%s/hol/obs_calls.thy' % root).read().rstrip())
out.append(open('%s/hol/obs_link.thy' % root).read().rstrip())
open('%s/prover/theories/obs.thy' % root, 'w').write('\n\n'.join(out) + '\n')
