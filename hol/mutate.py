import concurrent.futures, hashlib, json, os, re, shutil, signal, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERSION = 'mutate-1'
PEL = os.environ.get('PEL', os.path.join(ROOT, 'target', 'release', 'pel'))
OUT = os.path.join(ROOT, 'build', 'mutate')
SECS = int(os.environ.get('MUTATE_SECS', '150'))
SPEC = ('requires', 'ensures', 'invariant', 'decreases', 'within', 'free')


def read(p):
    with open(p) as f:
        return f.read()


def ghosts(d):
    names = set()
    for f in sorted(os.listdir(d)):
        if f.endswith('.pel') or f.endswith('.peli'):
            for m in re.finditer(r'\b(?:spec|proof)\s+fn\s+(\w+)|\blemma\s+(\w+)', read(os.path.join(d, f))):
                names.add(m.group(1) or m.group(2))
    return names


def split_args(text):
    parts, depth, cur = [], 0, ''
    for ch in text:
        if ch in '([':
            depth += 1
        if ch in ')]':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur)
            cur = ''
        else:
            cur += ch
    parts.append(cur)
    return [p.strip() for p in parts]


def call_at(s, ghost):
    for m in re.finditer(r'\b([a-z_]\w*)\(', s):
        name = m.group(1)
        if name in ghost or name in ('old', 'forall', 'exists', 'len'):
            continue
        if m.start() > 0 and s[m.start() - 1] == '.':
            continue
        depth, j = 0, m.end() - 1
        while j < len(s):
            depth += {'(': 1, ')': -1}.get(s[j], 0)
            if depth == 0:
                break
            j += 1
        if j >= len(s):
            continue
        args = split_args(s[m.end():j])
        for a in range(len(args) - 1):
            if args[a] != args[a + 1] and args[a] and args[a + 1]:
                new = args[:a] + [args[a + 1], args[a]] + args[a + 2:]
                return s[:m.end()] + ', '.join(new) + s[j:]
    return None


def mutants(d):
    ghost = ghosts(d)
    found = []
    for f in sorted(os.listdir(d)):
        if not f.endswith('.pel'):
            continue
        lines = read(os.path.join(d, f)).split('\n')
        i = 0
        while i < len(lines):
            m = re.match(r'\s*(?:pub )?fn (\w+)\(', lines[i])
            if not m:
                i += 1
                continue
            name = m.group(1)
            j = i
            while j < len(lines) and lines[j].strip() != '{' and not lines[j].rstrip().endswith('{') and not lines[j].lstrip().startswith('='):
                j += 1
            if j >= len(lines) or lines[j].lstrip().startswith('='):
                i = j + 1
                continue
            e = j + 1
            while e < len(lines) and lines[e] != '}':
                e += 1
            per = {'W': [], 'R': [], 'B': [], 'S': [], 'C': []}
            spec, skip = False, False
            for k in range(j + 1, e):
                raw = lines[k]
                s = raw.strip()
                pad = raw[:len(raw) - len(raw.lstrip())]
                if skip:
                    skip = not s.endswith(';')
                    continue
                if s.startswith(SPEC):
                    spec = True
                    continue
                if spec:
                    if s.startswith('{'):
                        spec = False
                    continue
                if s.startswith('assert'):
                    skip = not s.endswith(';')
                    continue
                if not s or s.startswith('//'):
                    continue
                head = re.match(r'([a-z_]\w*)\(', s)
                if head and head.group(1) in ghost:
                    continue
                if re.match(r'[A-Za-z_][\w.]*\[[^=]*\] = .*;$', s):
                    per['W'].append((k, '', 'drop the write `%s`' % s))
                r = re.match(r'return (.+);$', s)
                if r:
                    v = r.group(1).strip()
                    new = 'return %d;' % (int(v) + 1) if v.isdigit() else 'return %s;' % {'true': 'false', 'false': 'true'}.get(v, '0')
                    per['R'].append((k, pad + new, '`%s` becomes `%s`' % (s, new)))
                if s.startswith('while ') and ' < ' in s:
                    new = s.replace(' < ', ' + 1 < ', 1)
                    per['B'].append((k, pad + new, '`%s` becomes `%s`' % (s, new)))
                elif s.startswith('if ') or s.startswith('} else if '):
                    for a, b in ((' <= ', ' < '), (' < ', ' <= '), (' >= ', ' > '), (' > ', ' >= '), (' == ', ' != '), (' != ', ' == ')):
                        if a in s:
                            new = s.replace(a, b, 1)
                            per['B'].append((k, pad + new, '`%s` becomes `%s`' % (s, new)))
                            break
                if not s.startswith(('while ', 'if ', '} else', 'return ')):
                    new = call_at(s, ghost)
                    if new:
                        per['S'].append((k, pad + new, '`%s` becomes `%s`' % (s, new)))
                    c = re.match(r'((?:let (?:mut )?\w+(?:: \w+)? = |[\w.\[\] +*-]+ = )[^"]*?)\b(\d+)\b(.*;)$', s)
                    if c and '[' not in c.group(1).split('=')[0].split(':')[-1]:
                        new = c.group(1) + str(int(c.group(2)) + 1) + c.group(3)
                        per['C'].append((k, pad + new, '`%s` becomes `%s`' % (s, new)))
            for op, limit in (('W', 2), ('R', 2), ('B', 2), ('S', 1), ('C', 1)):
                got = per[op]
                pick = got[:1] + (got[-1:] if limit > 1 and len(got) > 1 else [])
                for n, (k, new, what) in enumerate(pick):
                    found.append({'id': '%s/%s%d' % (name, op, n + 1), 'file': f, 'line': k + 1, 'new': new, 'what': what, 'fn': name})
            i = e + 1
    return found


def spread(ms, cap):
    if len(ms) <= cap:
        return ms
    by = {}
    for m in ms:
        by.setdefault(m['fn'], []).append(m)
    out = []
    while len(out) < cap:
        for fn in list(by):
            if by[fn] and len(out) < cap:
                out.append(by[fn].pop(0))
        if not any(by.values()):
            break
    keep = set(m['id'] for m in out)
    return [m for m in ms if m['id'] in keep]


def run(d, fast):
    env = dict(os.environ)
    env['PEL_CACHE'] = os.path.join(ROOT, 'build', 'cache')
    if fast:
        env['PEL_FAST'] = '1'
    p = subprocess.Popen([sys.executable, '-I', os.path.join(ROOT, 'hol', 'guard.py'), PEL, 'build', d], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env, start_new_session=True)
    try:
        text, _ = p.communicate(timeout=SECS if fast else int(os.environ.get("MUTATE_BASE_SECS", "3600")))
        return p.returncode, text
    except subprocess.TimeoutExpired:
        p.terminate()
        try:
            p.communicate(timeout=20)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
        return None, ''


def verdict(code, text):
    if code is None:
        return 'timeout', 'no proof in %d s' % SECS
    if code == 0 and 'proved and linked' in text:
        return 'survived', 'the build proves it'
    m = re.search(r'^\s+line (\d+): (.*)$', text, re.M)
    if m:
        return 'killed', 'line %s: %s' % (m.group(1), m.group(2).strip()[:160])
    m = re.search(r'\[source: line (\d+): ([^\]]+)\]', text)
    if m:
        return 'killed', 'line %s: %s' % (m.group(1), m.group(2))
    m = re.search(r'run_to: .*the next state needs ([RW]) ', text)
    if m:
        return 'killed', 'a %s outside the memory the function may use' % ('read' if m.group(1) == 'R' else 'write')
    for mark in ('_body.thy', 'no proof on the new path', 'longer than', 'the logic stage', 'does not meet', 'exact mode', 'worse than', 'approved'):
        if mark in text:
            errs = [l.strip() for l in text.splitlines() if 'error' in l]
            return 'killed', (errs[0] if errs else mark)[:200]
    errs = [l.strip() for l in text.splitlines() if l.strip() and not l.startswith('guard:')]
    return 'invalid', (errs[-1] if errs else 'no output')[:200]


def clone(a, b):
    shutil.rmtree(b, ignore_errors=True)
    if subprocess.run(['cp', '-c', '-R', a, b], capture_output=True).returncode != 0:
        shutil.rmtree(b, ignore_errors=True)
        shutil.copytree(a, b)


def one(ex, base, m):
    d = os.path.join(OUT, ex, m['id'].replace('/', '.'))
    clone(base, d)
    p = os.path.join(d, m['file'])
    lines = read(p).split('\n')
    lines[m['line'] - 1] = m['new']
    with open(p, 'w') as f:
        f.write('\n'.join(lines))
    start = time.monotonic()
    code, text = run(d, True)
    v, why = verdict(code, text)
    shutil.rmtree(d, ignore_errors=True)
    return dict(m, verdict=v, why=why, seconds=round(time.monotonic() - start, 1))


def key(src):
    h = hashlib.sha256(VERSION.encode())
    for f in sorted(os.listdir(src)):
        p = os.path.join(src, f)
        if os.path.isfile(p) and f != 'mutants.pin':
            h.update(f.encode())
            h.update(open(p, 'rb').read())
    return h.hexdigest()


def pins(src):
    out = {}
    p = os.path.join(src, 'mutants.pin')
    if os.path.exists(p):
        for l in read(p).splitlines():
            if l.strip() and not l.startswith('#'):
                a, _, b = l.partition(' ')
                out[a] = b.strip()
    return out


def marks(src, m):
    lines = read(os.path.join(src, m['file'])).split('\n')
    i = m['line'] - 1
    while i >= 0 and not re.match(r'\s*(?:pub )?fn (\w+)\(', lines[i]):
        i -= 1
    head = []
    while 0 <= i < len(lines):
        head.append(lines[i])
        if lines[i].rstrip().endswith('{'):
            break
        i += 1
    found = re.search(r'\bfree\b([^{;]*?)(?=\s+(?:reads|decreases|within|requires|ensures)\b|\s*[{;]|$)', ' '.join(head))
    return found.group(1).strip().rstrip(',') if found else None


def loose(src):
    p = os.path.join(src, 'pel.toml')
    return os.path.exists(p) and re.search(r'^\s*exact\s*=\s*false', read(p), re.M) is not None


def explain(src, m, pin):
    if m['id'] in pin:
        return 'pinned', 'Pinned: ' + pin[m['id']]
    mark = marks(src, m)
    if mark is not None:
        if m['fn'] in pin:
            return 'pinned', 'Inside `free %s` of %s. Pinned: %s' % (mark, m['fn'], pin[m['fn']])
        return 'open', '**Not explained.** %s is marked `free %s`; say in mutants.pin why.' % (m['fn'], mark)
    if loose(src):
        if m['fn'] in pin:
            return 'pinned', 'The project is built with exact = false. Pinned: %s' % pin[m['fn']]
        return 'open', '**Not explained.** The project is built with exact = false.'
    return 'same', 'Same results: %s has no `free` mark and the build is in exact mode, so its contract fixes every result and every written byte, for this variant too.' % m['fn']


def example(name, cap, jobs):
    ex, _, only = name.partition('+')
    src = os.path.join(ROOT, 'examples', ex)
    kept = os.path.join(OUT, name + '.json')
    k = key(src)
    if os.path.exists(kept) and not os.environ.get('MUTATE_FRESH'):
        old = json.load(open(kept))
        if old.get('key') == k and old.get('cap') == cap:
            return old
    base = os.path.join(OUT, ex, 'base')
    shutil.rmtree(os.path.join(OUT, ex), ignore_errors=True)
    os.makedirs(base)
    for f in os.listdir(src):
        if os.path.isfile(os.path.join(src, f)):
            shutil.copy(os.path.join(src, f), base)
    start = time.monotonic()
    code, text = run(base, False)
    res = {'key': k, 'cap': cap, 'example': ex, 'base': round(time.monotonic() - start, 1), 'mutants': []}
    if code != 0 or 'proved and linked' not in text:
        res['error'] = 'the example does not build as it is'
    else:
        found = re.search(r'checking \d+ function\(s\): (.*)', text)
        built = set(found.group(1).replace(' ', '').split(',')) if found else set()
        idle = sorted(set(m['file'] for m in mutants(base) if built and m['fn'] not in built))
        if idle:
            res['error'] = 'not part of the program: ' + ', '.join(idle)
    if not res.get('error'):
        ms = spread([m for m in mutants(base) if m['fn'].startswith(only)], cap)
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            res['mutants'] = list(pool.map(lambda m: one(ex, base, m), ms))
    shutil.rmtree(os.path.join(OUT, ex), ignore_errors=True)
    if not res.get('error'):
        with open(kept, 'w') as f:
            json.dump(res, f, indent=1)
    return res


def main():
    args = sys.argv[1:]
    cap, jobs = 24, 3
    names = []
    while args:
        a = args.pop(0)
        if a == '--max':
            cap = int(args.pop(0))
        elif a == '--jobs':
            jobs = int(args.pop(0))
        else:
            names.append(a)
    os.makedirs(OUT, exist_ok=True)
    lines = ['# Mutation report', '', '| example | variants | killed | no proof in time | survived, same results | survived, pinned | survived, not explained |', '|---|---|---|---|---|---|---|']
    detail, bad, tot = [], 0, [0, 0, 0, 0, 0, 0]
    for ex in names:
        r = example(ex, cap, jobs)
        if r.get('error'):
            lines.append('| %s | %s | | | | |' % (ex, r['error']))
            print('%s: %s' % (ex, r['error']), flush=True)
            continue
        src = os.path.join(ROOT, 'examples', ex.partition('+')[0])
        pin = pins(src)
        ms = [m for m in r['mutants'] if m['verdict'] != 'invalid']
        killed = [m for m in ms if m['verdict'] == 'killed']
        slow = [m for m in ms if m['verdict'] == 'timeout']
        lived = [(m, explain(src, m, pin)) for m in ms if m['verdict'] == 'survived']
        groups = [[m for m, e in lived if e[0] == k] for k in ('same', 'pinned', 'open')]
        bad += len(groups[2])
        for n, x in enumerate([ms, killed, slow] + groups):
            tot[n] += len(x)
        lines.append('| %s | %d | %d | %d | %d | %d | %d |' % (ex, len(ms), len(killed), len(slow), len(groups[0]), len(groups[1]), len(groups[2])))
        print('%s: %d variants, %d killed, %d without a proof in time, %d survived (%d same results, %d pinned, %d not explained), base %s s' % (ex, len(ms), len(killed), len(slow), len(lived), len(groups[0]), len(groups[1]), len(groups[2]), r['base']), flush=True)
        for m, e in lived:
            detail.append('- %s `%s` (%s line %d): %s. %s' % (ex, m['id'], m['file'], m['line'], m['what'], e[1]))
            if e[0] == 'open':
                print('  survived: %s (%s line %d): %s' % (m['id'], m['file'], m['line'], m['what']), flush=True)
        for m in slow:
            detail.append('- %s `%s` (%s line %d): %s. No proof in %d s.' % (ex, m['id'], m['file'], m['line'], m['what'], SECS))
    lines.append('| **all** | %d | %d | %d | %d | %d | %d |' % tuple(tot))
    with open(os.path.join(OUT, 'report.md'), 'w') as f:
        f.write('\n'.join(lines + ['', '## Survivors and variants without a verdict', ''] + detail) + '\n')
    print('mutation: %d variants, %d killed, %d without a proof in time, %d survived with the same results, %d survived and pinned, %d survived and not explained (build/mutate/report.md)' % tuple(tot))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
