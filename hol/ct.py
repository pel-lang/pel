import hashlib
import os, re, shutil, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEFT = [a[len('--without='):] for a in sys.argv[1:] if a.startswith('--without=')]
build = os.path.abspath([a for a in sys.argv[1:] if not a.startswith('--')][0])
prover = os.environ.get('PEL_PROVER', os.path.join(ROOT, 'target', 'release', 'pel-prover'))
out = os.path.join(build, 'ct')
os.makedirs(out, exist_ok=True)


def read(path):
    with open(path) as f:
        return f.read()


def write(path, text):
    with open(path, 'w') as f:
        f.write(text)


digests = {}


def digest(path):
    stat = os.stat(path)
    key = (path, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    if key not in digests:
        h = hashlib.sha256()
        with open(path, 'rb') as f:
            for block in iter(lambda: f.read(1 << 20), b''):
                h.update(block)
        digests[key] = h.hexdigest()
    return digests[key]


def proof_key(files):
    return hashlib.sha256(''.join(digest(f) for f in files).encode()).hexdigest()


def prove(name, uses, save=True):
    thy = os.path.join(out, name + '.thy')
    cmd = [sys.executable, '-I', os.path.join(ROOT, 'hol', 'guard.py'), prover]
    for u in uses:
        cmd += ['--use', u]
    if save:
        cmd += ['--save', os.path.join(out, name + '.lib')]
        write(os.path.join(out, name + '.uses'), '\n'.join(uses) + '\n')
    cmd += [thy, '--export', os.path.join(out, name + '.holproof')]
    start = time.monotonic()
    env = dict(os.environ)
    unit = name[:-3] if name.endswith('_ct') else name[:-4] if name.endswith('_ctx') else None
    if unit and os.path.exists(os.path.join(build, unit + '_body.thy')):
        cert = os.path.join(build, unit + '.cert')
        if os.path.exists(cert):
            shutil.copyfile(cert, os.path.join(out, unit + '.cert'))
            env['PEL_LABEL_CERT'] = os.path.join(out, unit + '.cert')
        if os.path.exists(os.path.join(build, unit + '.places')):
            env['PEL_PLACES'] = os.path.join(build, unit + '.places')
        if os.path.exists(os.path.join(build, unit + '_body.given')):
            env['PEL_LABEL_GIVEN'] = os.path.join(build, unit + '_body.given')
            env['PEL_GIVEN_REUSE'] = '1'
        env.setdefault('PEL_LABEL_STEPS', '360000000')
    products = [os.path.join(out, name + ext) for ext in ('.lib', '.holproof')] if save else [os.path.join(out, unit + '.leak')]
    stamp = os.path.join(out, name + '.sha256')
    extra = [env[k] for k in ('PEL_LABEL_CERT', 'PEL_PLACES', 'PEL_LABEL_GIVEN') if env.get(k)]
    key = proof_key([__file__, prover, thy, *uses, *extra])
    if name != 'program_ct' and env.get('PEL_FRESH') != '1' and os.path.isfile(stamp) and all(os.path.isfile(f) for f in products):
        if read(stamp) == key + '\n' + proof_key(products):
            print('  kept %s (same proof inputs and outputs)' % name, flush=True)
            return
    if os.path.isfile(stamp):
        os.remove(stamp)
    if not save and os.path.isfile(products[0]):
        os.remove(products[0])
    r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    write(os.path.join(out, name + '.out'), r.stdout + r.stderr)
    if r.returncode != 0:
        lines = [l for l in (r.stdout + r.stderr).splitlines() if not l.startswith('    ') and l.strip()]
        sys.exit('ct: %s does not prove\n  %s' % (name, '\n  '.join(l[:900] for l in lines[-4:])))
    if not save:
        os.remove(os.path.join(out, name + '.holproof'))
    if name != 'program_ct':
        write(stamp, key + '\n' + proof_key(products))
    print('  proved %s (%.0f s)' % (name, time.monotonic() - start), flush=True)


requested = os.environ.get('PEL_CT_FUNCTIONS')
names = sorted(requested.split(',')) if requested else sorted(
    f[:-len('_body.thy')] for f in os.listdir(build) if f.endswith('_body.thy'))
body = {n: read(os.path.join(build, n + '_body.thy')) for n in names}
callees, hyps = {}, {}
given = set()
for n in names:
    m = re.search(r'meets f \(q \+ pel_%s_size\) n (.*?) ==> r 31 = ' % n, body[n])
    if not m and 'theorem pel_%s_pro:' % n in body[n] and os.path.exists(os.path.join(build, n + '_code.thy')) and 'pel_%s_tri' % n not in body[n]:
        given.add(n)
        callees[n] = []
        continue
    if not m:
        sys.exit('ct: %s: no body theorem of the driver (build with PEL_OLD=0 PEL_LEAF=drive)' % n)
    hyps[n] = m.group(1)
    callees[n] = [] if 'none_spec' in m.group(1) else re.findall(r'pel_([a-z0-9_]+)_spec', m.group(1))
order = []


def visit(n):
    if n in order:
        return
    for c in callees[n]:
        visit(c)
    order.append(n)


for n in names:
    visit(n)

any_uses = read(os.path.join(build, names[0] + '_body.uses')).splitlines()
model = os.path.dirname([u for u in any_uses if u.endswith('/closing.lib')][0])
obs_uses = read(os.path.join(model, 'closing.uses')).splitlines() + [os.path.join(model, 'closing.lib')]
write(os.path.join(out, 'obs.thy'), read(os.path.join(ROOT, 'prover', 'theories', 'obs.thy')))
prove('obs', obs_uses)
obs_lib = os.path.join(out, 'obs.lib')
given_lib = os.path.join(out, 'obsgiven.lib')
if given:
    write(os.path.join(out, 'obsgiven.thy'), read(os.path.join(ROOT, 'prover', 'theories', 'obsgiven.thy')))
    prove('obsgiven', obs_uses + [obs_lib])
regs, depth = {}, {}


def lam(c, fn):
    return '(\\a o. %s o %s)' % (fn, ' '.join('(a %s)' % k for k in regs[c]))


def bundle(cs, fn):
    if len(cs) == 1:
        return lam(cs[0], fn(cs[0]))
    return '(pickl %s %s)' % (lam(cs[0], fn(cs[0])), bundle(cs[1:], fn))


def tree(items, what):
    items = list(dict.fromkeys(items))
    if len(set(x for _, x in items)) == 1:
        return items[0][1]
    if any(not c for c, _ in items):
        sys.exit('ct: %s: different observations on one path' % what)
    c0 = items[0][0][0][1:]
    pos = [(c[1:], x) for c, x in items if c[0] == '+' + c0]
    neg = [(c[1:], x) for c, x in items if c[0] == '-' + c0]
    if len(pos) + len(neg) != len(items):
        sys.exit('ct: %s: paths do not split on one condition' % what)
    if not neg:
        return tree(pos, what)
    if not pos:
        return tree(neg, what)
    return '(if %s then %s else %s)' % (c0, tree(pos, what), tree(neg, what))


def function_given(name):
    sys.path.insert(0, os.path.join(ROOT, 'hol'))
    import ctgiven
    count = ctgiven.make(build, name, os.path.join(out, name + '_ct.thy'))
    uses = read(os.path.join(build, name + '_body.uses')).splitlines() + [os.path.join(build, name + '_body.lib'), obs_lib, given_lib]
    prove(name + '_ct', uses)
    regs[name] = [0, 2, 30]
    depth[name] = 'given'
    print('  %s is given code: %d instructions in a line, observed one by one' % (name, count))


def function(name):
    s = body[name]
    i = s.index('theorem pel_%s_tri:' % name)
    t = s[i:].split('\nqed\n')[0] + '\nqed\n'
    cs = callees[name]
    hyp = 'meets f (q + pel_%s_size) n %s' % (name, hyps[name])
    lcq = ''.join(' (lc_%s:seq -> %sseq)' % (c, 'num -> ' * len(regs[c])) for c in cs)
    lca = ''.join(' lc_%s' % c for c in cs)
    newhyp = hyp
    if cs:
        w, z = re.match(r'(\(pickm .*\)|\S+) (\(pick .*\)|\S+)$', hyps[name]).groups()
        newhyp = 'meets2 (oarm f) arm_std n %s obs_any (obs_z %s %s) (q + pel_%s_size)' % (w, z, bundle(cs, lambda c: 'lc_' + c), name)
        t = t.replace(hyp, newhyp)
    head, proof = t.split('\nproof\n', 1)
    m = re.match(r'theorem pel_%s_tri: !([^.]*)\.' % name, head)
    proof = re.sub(r'\bapply (cs_[a-z0-9_]+)\b', lambda x: 'apply ' + x.group(1) + '_o', proof)
    uses = read(os.path.join(build, name + '_body.uses')).splitlines() + [os.path.join(build, name + '_body.lib'), obs_lib]
    leakf = os.path.join(out, name + '.leak')
    h1 = head.replace(m.group(0), 'theorem pel_%s_trox: !%s%s (ox:seq) (oy:seq). (!a b:seq. a = b) ==>' % (name, m.group(1), lcq))
    h1 = h1.replace('\n  tri f (cst', '\n  tro f ox oy (cst')
    p1 = 'intro\n  have anyobs "!a b:seq. a = b" { assumption }\n' + proof.split('intro\n', 1)[1]
    p1 = p1.replace('"join=', '"leak=%s" "join=' % leakf)
    write(os.path.join(out, name + '_ctx.thy'), h1 + '\nproof\n' + p1)
    prove(name + '_ctx', uses, save=False)
    ent, back, end, ext = {}, {}, {}, []
    for l in read(leakf).splitlines():
        f = l.split('\t')
        w = f[0].split()
        item = (tuple(f[2:]), f[1])
        if w[0] == 'enter':
            ent.setdefault(w[1], []).append(item)
        elif w[0] == 'back':
            back.setdefault(w[1], []).append(item)
        elif w[0] == 'end':
            end.setdefault(w[1], []).append(item)
        elif w[0] == 'exit':
            ext.append(item)

    def under(item):
        for n in set(re.findall(r'\bob(\d+)\b', item[1])):
            paths = list(dict.fromkeys(c for c, _ in ent[n]))
            if len(paths) == 1:
                return (paths[0] + item[0], item[1])
        return item

    def loop(n):
        return '(\\cj%s ob%s. %s)' % (n, n, expand(tree(back[n], '%s: loop at %s' % (name, n)), {n}))

    def expand(text, bound):
        def rep(x):
            n = x.group(1)
            if n in bound:
                return x.group(0)
            return '(oiter %s (%s) (%s))' % (loop(n), tree(end[n], '%s: end of the loop at %s' % (name, n)), expand(tree(ent[n], '%s: entry of the loop at %s' % (name, n)), bound))
        return re.sub(r'\bob(\d+)\b', rep, text)

    term = expand(tree([under(x) for x in ext], name + ': return'), set())
    lin = os.path.join(out, name + '.leakin')
    write(lin, ''.join('loop %s\t%s\n' % (n, loop(n)) for n in back))
    restore = []
    for param, reg in re.findall(r'\bsq_len (s_\w+) = r (\d+)\b', head):
        term, changed = re.subn(r'\bsq_len ' + param + r'\b', 'r ' + reg, term)
        if changed:
            restore.append(f'  have len{reg} "r {reg} = sq_len {param}" {{ arith }}\n  rewrite [len{reg}]\n  clear len{reg}\n')
    reads = sorted(set(re.findall(r'\bsq_at (s_\w+)\b', term)))
    if reads:
        sys.exit(f"ct: {name}: unresolved slice reads in the observation expression for {', '.join(reads)}")
    regs[name] = sorted(set(int(k) for k in re.findall(r'\br (\d+)\b', term)))
    xterm = re.sub(r'\br (\d+)\b', lambda x: 'x' + x.group(1), term)
    pre = 'define pel_%s_leak%s (q:num) (ox:seq) %s = %s;\n\n' % (name, lcq, ' '.join('(x%d:num)' % k for k in regs[name]), xterm)
    stated = 'pel_%s_leak%s q ox %s' % (name, lca, ' '.join('(r %d)' % k for k in regs[name]))
    h2 = head.replace(m.group(0), 'theorem pel_%s_tro: !%s%s (ox:seq).' % (name, m.group(1), lcq))
    h2 = h2.replace('\n  tri f (cst', '\n  tro f ox (%s) (cst' % stated)
    p2 = proof.replace('"join=', '"leakin=%s" "join=' % lin)
    p2 = p2.replace('intro\n', 'intro\n' + ''.join(restore), 1)
    j = s.index('theorem pel_%s_contract:' % name)
    c = s[j:].split('\nqed\n')[0] + '\nqed\n'
    lk = '(\\a o. pel_%s_leak%s q o %s)' % (name, lca, ' '.join('(a %d)' % k for k in regs[name]))
    c = c.replace('theorem pel_%s_contract: !f q n.' % name, 'theorem pel_%s_ct: !f q n%s.' % (name, lcq))
    if cs:
        c = c.replace(hyp, newhyp)
    else:
        c = c.replace(' /\\\n  ' + hyp + ' ==>', ' ==>').replace(' /\\ ' + hyp + ' ==>', ' ==>')
    mm = re.search(r'==> meets f q \((.*?)\) (\S+) (\S+)\nproof', c)
    me = re.search(r'  apply meets_eq "f" "q" "(.*?)" >> \{ \{ arith \} \| \{\n', c)
    depth[name] = me.group(1)
    c = c.replace(mm.group(0), '==> meets2 (oarm f) arm_std (%s) %s obs_any (obs_z %s %s) q\nproof' % (me.group(1), mm.group(2), mm.group(3), lk))
    c = c.replace(me.group(0), '')
    k = c.index('  apply tri_fn ')
    e = c.index('\n', k)
    c = c[:k] + c[k:e].replace('apply tri_fn', 'apply tro_fn') + ' "%s"' % lk + c[e:]
    c = c.replace('apply pel_%s_tri >> { assumption | simp [] }' % name, 'apply pel_%s_tro >> { assumption | simp [] | apply meets_none }' % name)
    if not c.rstrip().endswith('} }\nqed'):
        sys.exit('ct: %s: the contract proof has an unknown shape' % name)
    c = c.rstrip()[:-len(' } }\nqed')] + '\nqed\n'
    write(os.path.join(out, name + '_ct.thy'), pre + h2 + '\nproof\n' + p2 + '\n' + c)
    prove(name + '_ct', uses)


for n in order:
    if n in LEFT:
        done = [x for x in order if x != n and os.path.exists(os.path.join(out, x + '_ct.lib'))]
        print('constant time: %d functions have their theorem pel_F_ct (%s); %s is left out, so there is no program_ct' % (len(done), ' '.join(done), n))
        sys.exit(0)
    meta = os.path.join(out, n + '.meta')
    if n in given:
        function_given(n)
    else:
        function(n)
    write(meta, '%s\n%s' % (' '.join(str(k) for k in regs[n]), depth[n]))
print('constant time, one function at a time: %s' % ' '.join(order))
print('  registers each leak function reads: %s' % '; '.join('%s: %s' % (n, ' '.join('x%d' % k for k in regs[n])) for n in order))


def balanced(text, at, count):
    got = []
    i = at
    for _ in range(count):
        while text[i] == ' ':
            i += 1
        j = i
        if text[i] == '(':
            d = 0
            while True:
                d += {'(': 1, ')': -1}.get(text[j], 0)
                j += 1
                if d == 0:
                    break
        else:
            while j < len(text) and text[j] not in ' "':
                j += 1
        got.append(text[i:j])
        i = j
    return got, i


def inner(t):
    return t[1:-1] if t.startswith('(') and t.endswith(')') else t


def push(node, pcs):
    if node[0] == 'pick':
        return ('pick', push(node[1], pcs), push(node[2], pcs))
    return ('one', put(node[1], pcs))


def put(n, pcs):
    if n[0] == 'hole':
        for pc in reversed(pcs):
            n = ('sc', pc, n)
        return n
    if n[0] == 'sc':
        return ('sc', n[1], put(n[2], pcs))
    if n[0] == 'call':
        return ('call', n[1], n[2], put(n[3], pcs))
    return ('fn', n[1], n[2], n[3], put(n[4], pcs))


def show(n, reg, hole):
    if n[0] == 'hole':
        return hole
    if n[0] == 'sc':
        return '(SCons (%s) %s)' % (n[1], show(n[2], reg, hole))
    if n[0] == 'call':
        return '(l%d %s %s)' % (n[1], show(n[3], reg, hole), ' '.join(reg(k) for k in regs[n[2]]))
    lcs = ''.join(' ' + abstract(c, x) for c, x in zip(callees[n[1]], n[2]))
    return '(pel_%s_leak%s (%s) %s %s)' % (n[1], lcs, n[3], show(n[4], reg, hole), ' '.join(reg(k) for k in regs[n[1]]))


def abstract(c, one):
    n = one[1]
    if n[0] == 'call':
        head, child = 'l%d' % n[1], n[3]
    else:
        head, child = '(pel_%s_leak%s (%s))' % (n[1], ''.join(' ' + abstract(c2, x) for c2, x in zip(callees[n[1]], n[2])), n[3]), n[4]
    if child[0] == 'hole':
        return head
    return '(\\o. %s %s)' % (head, show(child, lambda k: 'x%d' % k, 'o'))


def render(node):
    if node[0] == 'pick':
        return '(pickl %s %s)' % (render(node[1]), render(node[2]))
    return '(\\g o. %s)' % show(node[1], lambda k: '(g %d)' % k, 'o')


def flat(node):
    return [node] if node[0] == 'one' else [node[1]] + flat(node[2])


def fill(n, targets, addr):
    if n[0] == 'hole':
        return n
    at = lambda t: re.sub(r'\ba\b', '(%s)' % addr, t)
    if n[0] == 'sc':
        return ('sc', at(n[1]), fill(n[2], targets, addr))
    if n[0] == 'call':
        return graft(targets[n[1]][1], fill(n[3], targets, addr))
    return ('fn', n[1], [('one', fill(x[1], targets, addr)) for x in n[2]], at(n[3]), fill(n[4], targets, addr))


def graft(n, child):
    if n[0] == 'hole':
        return child
    if n[0] == 'sc':
        return ('sc', n[1], graft(n[2], child))
    if n[0] == 'call':
        return ('call', n[1], n[2], graft(n[3], child))
    return ('fn', n[1], n[2], n[3], graft(n[4], child))


OLD = 'meets2 (arm '


def restate(text, leak_at):
    res, i, k = '', 0, 0
    while True:
        j = text.find(OLD, i)
        if j < 0:
            return res + text[i:]
        (code, _std, d, w, _quiet, lz, at), e = balanced(text, j + len('meets2 (arm') - 4, 7)
        z = inner(lz)[len('lift_z'):].strip()
        res += text[i:j] + 'meets2 (oarm %s) arm_std %s %s obs_any (obs_z %s %s) %s' % (inner(code)[len('arm '):], d, w, z, leak_at(k, z), at)
        i, k = e, k + 1


def first(text):
    j = text.find(OLD)
    (code, _std, d, w, _quiet, lz, at), _ = balanced(text, j + len('meets2 (arm') - 4, 7)
    return inner(code)[len('arm '):], d, w, inner(lz)[len('lift_z'):].strip(), at


packed = [os.path.basename(line) for line in read(os.path.join(build, 'program.uses')).splitlines()]
program = ''.join(read(os.path.join(build, name[:-4] + '.thy')) for name in reversed(packed)
                  if re.fullmatch(r'program_pack\d+\.lib', name)) + read(os.path.join(build, 'program.thy'))
groups = {}
made = []
for g in re.finditer(r'theorem program_g(\d+)_link: (.*?)\nproof\n(.*?)\nqed\n', program, re.S):
    num, stmt, proof = g.group(1), g.group(2), g.group(3)
    targets = re.findall(r'a \+ \d+ = (t\d+) /\\ \1 <= hi /\\ meets2 \(arm \(within lo hi \(fetch h\)\)\) arm_std \(\d+\) \S+ quiet \(lift_z pel_(\w+)_spec\) \1', stmt)
    facts = {}
    for i, (_, c) in enumerate(targets):
        facts['pel_%s_spec' % c] = ('one', ('call', i, c, ('hole',)))
    blocks = re.split(r'\n(?=  have |  \{)', proof)
    done, fixed = [], None
    for b in blocks:
        if OLD not in b:
            b = b if not fixed else b.replace(fixed[0], fixed[1])
            b = re.sub(r'\{ have dd "(.*?) = \d+" \{ simp \}; unfold_at last \[dd\]; assumption \}', lambda x: '{ apply obs_depth "%s" >> { assumption | simp | arith } }' % x.group(1), b)
            done.append(b)
            continue
        code, d, w, z, at = first(b)
        src = None
        if 'apply pel_far2' in b or 'apply stub2' in b:
            src = facts[z]
            new = push(src, [inner(at)])
            k = re.search(r'apply pel_far2 "[^"]*" "[^"]*" "(\d+)"', b)
            call = 'apply far_o "%s" "%s" "%s" "%s" "%s" "%s" "%s"' % (code, inner(at), k.group(1) if k else '4', inner(d), w, z, render(src))
            b = re.sub(r'apply pel_far2 "[^"]*" "[^"]*" "\d+"', lambda _: call, b)
            b = b.replace('apply stub2 >> { assumption | arith | apply arm_std_moves | apply quiet_refl }', call + ' >> { assumption | arith }')
        elif 'apply deeper2' in b:
            new = facts[z]
            b = b.replace('apply deeper2', 'apply deeper_o')
        elif 'apply pick2_lifted' in b:
            (z1, y), _ = balanced(inner(z), len('pick'), 2)
            (m1, m2), _ = balanced(inner(w), len('pickm'), 2)
            q = inner(at)
            s3 = ['%s + 8' % q, '%s + 4' % q, q]
            new = ('pick', push(facts[z1], [q]), push(facts[y], s3))
            sz = re.search(r'apply pick2_lifted "[^"]*" "[^"]*" "([^"]*)"', b).group(1)
            call = 'apply pick_o "%s" "%s" "%s" "%s" "%s" "%s" "%s" "%s" "%s" "%s" >> { assumption | arith }' % (code, q, sz, inner(d), m1, m2, z1, y, render(facts[z1]), render(facts[y]))
            k = b.index('apply pick2_lifted')
            e = b.index('}', b.index('>> {', k)) + 1
            if facts[y][0] == 'pick':
                wrap = '(SCons (%s) (SCons (%s) (SCons (%s) o)))' % tuple(s3)
                raw2 = '(\\g o. %s g %s)' % (render(facts[y]), wrap)
                rawl = '(pickl %s %s)' % (render(push(facts[z1], [q])), raw2)
                old = 'meets2 (oarm %s) arm_std %s %s obs_any (obs_z %s %s) %s' % (code, d, w, z, rawl, at)
                call = 'have raw "%s" { %s }\n      have e "%s = %s" { ext; ext; simp [pickl_def] }\n      unfold_at raw [e]; assumption' % (old, call, raw2, render(new[2]))
            b = b[:k] + call + b[e:]
        elif re.search(r'apply pel_\w+_accepted', b):
            f = re.search(r'apply pel_(\w+)_accepted', b).group(1)
            parts = []
            if callees[f]:
                (cw, cz), _ = balanced(hyps[f], 0, 2)
                parts = flat(facts[cz])
            new = ('one', ('fn', f, parts, inner(at), ('hole',)))
            if f in given:
                b = re.sub(r'apply pel_\w+_accepted', lambda _: 'apply pel_%s_ct "%s" "%s" "%s"' % (f, code, inner(at), inner(d)), b)
            else:
                low = inner(d).split(' + ')[0]
                deep = '%s + 8 * %s' % (low, depth[f].split('8 * ')[1])
                fixed = (inner(d), deep)
                lcs = ''.join(' "%s"' % abstract(c, x) for c, x in zip(callees[f], parts))
                b = re.sub(r'apply pel_\w+_accepted', lambda _: 'apply pel_%s_ct "%s" "%s" "%s"%s' % (f, code, inner(at), low, lcs), b)
                b = b.replace(fixed[0], fixed[1])
        else:
            new = facts[z]
            if fixed:
                b = b.replace(fixed[0], fixed[1])
        pick = lambda k, zz, new=new, src=src: render(new if k == 0 or src is None else src)
        done.append(restate(b, pick))
        facts[z] = new
    code, d, w, z, at = first(stmt.split('==>')[-1])
    groups[num] = (facts[z], [c for _, c in targets])
    lq = ''.join(' (l%d:seq -> %sseq)' % (i, 'num -> ' * len(regs[c])) for i, (_, c) in enumerate(targets))
    k = 0

    def leak_in_statement(i, zz, facts=facts, targets=targets):
        if i < len(targets):
            return render(('one', ('call', i, targets[i][1], ('hole',))))
        return render(facts[zz])

    stmt2 = restate(stmt, leak_in_statement)
    stmt2 = re.sub(r'^(![^.]*)\.', lambda x: x.group(1) + lq + '.', stmt2, count=1)
    made.append('theorem program_g%s_ct: %s\nproof\n%s\nqed\n' % (num, stmt2, '\n'.join(done)))

pc = re.search(r'theorem program_contract: (.*?)\nproof\n(.*?)\nqed\n', program, re.S)
stmt, proof = pc.group(1), pc.group(2)
at_addr = {}
lines = []
blocks = re.split(r'\n(?=  have |  unfold_at )', proof)
final = None
for b in blocks:
    if OLD not in b:
        lines.append(b.replace('unfold_at last [depth]; assumption', 'assumption'))
        continue
    code, d, w, z, at = first(b)
    link = re.search(r'apply program_g(\d+)_link ((?:"[^"]*" ?)+)', b)
    if link:
        args = re.findall(r'"([^"]*)"', link.group(2))
        tmpl, cs = groups[link.group(1)]
        ts = [at_addr[a] for a in args[4:]]
        node = ('one', fill(tmpl[1], ts, args[3]))
        at_addr[args[3]] = node
        ls = ''.join(' "%s"' % abstract(c, t) for c, t in zip(cs, ts))
        b = b.replace(link.group(0), 'apply program_g%s_ct %s%s ' % (link.group(1), link.group(2).rstrip(), ls))
        final = node
    b = restate(b, lambda k, zz: render(final))
    lines.append(b)
main_regs = regs[re.search(r'lift_z pel_(\w+)_spec', stmt.split('==>')[-1]).group(1)]
stmt2 = restate(stmt, lambda k, zz: '(program_leak p)')
text = 'define program_leak (p:num) = %s;\n\n' % render(final)
text += ''.join(m + '\n' for m in made)
fold = '  have fold "%s = program_leak p" { simp [program_leak_def] }\n  unfold_at last [fold]; assumption' % render(final)
if lines[-1].strip() != 'assumption':
    sys.exit('ct: the program proof has an unknown end')
text += 'theorem program_ct: %s\nproof\n%s\n%s\nqed\n\n' % (stmt2, '\n'.join(lines[:-1]), fold)
same = ' /\\ '.join('g %d = k %d' % (r, r) for r in main_regs)
text += 'theorem program_leak_reads: !p (g:num -> num) (k:num -> num) o. %s ==> program_leak p g o = program_leak p k o\nproof\n  intro; unfold [program_leak_def]; simp []\nqed\n' % same
public = (0, 1, 2, 3, 30, 31)
if set(main_regs).issubset(public):
    fixed = ' /\\ '.join('g %d = k %d' % (r, r) for r in public)
    text += '\ntheorem program_observations: ?leak.\n  (%s) /\\\n' % stmt2.replace('(program_leak p)', '(leak p)')
    text += '  (!p (g:num -> num) (k:num -> num) o. %s ==> leak p g o = leak p k o)\n' % fixed
    text += 'proof\n  exists "program_leak"\n  split { intro; apply program_ct >> assumption } { intro; apply program_leak_reads >> assumption }\nqed\n'
write(os.path.join(out, 'program_ct.thy'), text)
uses = read(os.path.join(build, 'program.uses')).splitlines() + [os.path.join(build, 'program.lib'), obs_lib] + [os.path.join(out, n + '_ct.lib') for n in order]
prove('program_ct', uses)
print('theorem: program_ct in %s' % os.path.join(out, 'program_ct.thy'))
print('  what the whole program lets be observed is program_leak p, a function of the registers %s at entry' % ' '.join('x%d' % r for r in main_regs))
