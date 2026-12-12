import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
START = re.compile(r'^\s*(?:pub\s+)?(?:opaque\s+)?(spec fn|spec type|struct|enum|const)\s+(\w+)')
WORD = re.compile(r'[A-Za-z_]\w*')


def files(src):
    out = []
    for d in (src, os.path.join(ROOT, 'lib')):
        for f in sorted(os.listdir(d)):
            if f.endswith('.pel') or f.endswith('.peli'):
                out.append(os.path.join(d, f))
    return out


def block(lines, i):
    depth, seen, j = 0, False, i
    while j < len(lines):
        for ch in lines[j]:
            if ch == '{':
                depth += 1
                seen = True
            elif ch == '}':
                depth -= 1
        if (seen and depth == 0) or (not seen and lines[j].rstrip().endswith(';')):
            return j + 1
        j += 1
    return j


def definitions(src):
    defs = {}
    for p in files(src):
        lines = open(p).read().split('\n')
        i = 0
        while i < len(lines):
            m = START.match(lines[i])
            if m and m.group(2) not in defs:
                j = block(lines, i)
                defs[m.group(2)] = (os.path.relpath(p, ROOT), lines[i:j])
                i = j
            else:
                i += 1
    return defs


def header(src):
    for name in ('main.peli', 'main.pel'):
        p = os.path.join(src, name)
        if not os.path.exists(p):
            continue
        lines = open(p).read().split('\n')
        for i, l in enumerate(lines):
            if re.match(r'\s*pub (?:trust )?fn main\(', l):
                j = i
                while j < len(lines) and not lines[j].rstrip().endswith(('{', ';')):
                    j += 1
                head = lines[i:j + 1]
                if head[-1].strip() == '{':
                    head = head[:-1]
                return head
    return []


def count(src):
    defs = definitions(src)
    head = header(src)
    todo = [w for l in head for w in WORD.findall(l)]
    used = {}
    while todo:
        w = todo.pop()
        if w in defs and w not in used:
            used[w] = defs[w]
            todo += [x for l in defs[w][1] for x in WORD.findall(l)]
    spec = sum(len([l for l in body if l.strip()]) for _, body in used.values())
    extra = 0
    toml = os.path.join(src, 'pel.toml')
    if os.path.exists(toml):
        extra += len([l for l in open(toml) if l.startswith('constant_time') or l.startswith('exact')])
    pin = os.path.join(src, 'mutants.pin')
    pins = len([l for l in open(pin) if l.strip() and not l.startswith('#')]) if os.path.exists(pin) else 0
    return len(head), spec, len(used), extra, pins


def main():
    names = sys.argv[1:] or sorted(d for d in os.listdir(os.path.join(ROOT, 'examples')) if os.path.exists(os.path.join(ROOT, 'examples', d, 'main.pel')))
    print('| example | header of main | definitions it names (lines) | pel.toml | mutants.pin | lines to read |')
    print('|---|---|---|---|---|---|')
    total = 0
    for n in names:
        h, s, k, e, p = count(os.path.join(ROOT, 'examples', n))
        total += h + s + e + p
        print('| %s | %d | %d (%d) | %d | %d | %d |' % (n, h, k, s, e, p, h + s + e + p))
    print('| **all %d** | | | | | %d |' % (len(names), total))


if __name__ == '__main__':
    main()
