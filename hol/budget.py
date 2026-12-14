import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE = os.path.join(ROOT, 'hol', 'budget.json')
EDITS = {
    'derive': ('step.pel', '    if i >= c {\n        return 0;\n    }\n', '    if j >= c {\n        return 0;\n    }\n'),
    'regions': ('drive.pel', '    let mut head: u64 = 0;\n', '    let mut n: u64 = 0;\n'),
    'chacha20': ('main.pel', '    let m = input.len() - 48;\n', '    let ctr = le32(input, 44) as usize;\n'),
}


def build(work, stats, cap=None):
    if os.path.exists(stats):
        os.remove(stats)
    env = dict(os.environ)
    env.pop('PEL_FRESH', None)
    env['PEL_STATS'] = stats
    env['PEL_PROOF_CACHE_MB'] = '0'
    env['PEL_CACHE'] = os.path.join(ROOT, 'build', 'cache')
    cmd = [sys.executable, '-I', os.path.join(ROOT, 'hol', 'guard.py'), os.path.join(ROOT, 'target', 'release', 'pel'), 'build', work]
    start = time.monotonic()
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    stopped = False
    try:
        text, _ = p.communicate(timeout=cap)
    except subprocess.TimeoutExpired:
        p.terminate()
        try:
            text, _ = p.communicate(timeout=20)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            text, _ = p.communicate()
        stopped = True
    took = time.monotonic() - start
    if p.returncode != 0 and not stopped:
        print(text)
        print('budget: the build of %s failed' % work)
        sys.exit(1)
    made = runs = 0
    if os.path.exists(stats):
        for line in open(stats):
            m = re.search(r' made=(\d+)', line)
            if m:
                made += int(m.group(1))
                runs += 1
    return {'inferences': made, 'seconds': round(took, 1), 'provers': runs, 'stopped': stopped}


def measure(name, caps):
    src = os.path.join(ROOT, 'examples', name)
    work = os.path.join(ROOT, 'build', 'budget', name)
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    for f in sorted(os.listdir(src)):
        if f.endswith('.pel') or f.endswith('.peli'):
            shutil.copyfile(os.path.join(src, f), os.path.join(work, f))
    toml = os.path.join(src, 'pel.toml')
    if os.path.exists(toml):
        lines = [l for l in open(toml) if not l.startswith('constant_time')]
        open(os.path.join(work, 'pel.toml'), 'w').write(''.join(lines))
    cold = build(work, work + '.cold.stats', caps.get('cold'))
    if cold['stopped']:
        return {'cold': cold}
    path, first, second = EDITS[name]
    text = open(os.path.join(work, path)).read()
    if first + second not in text:
        print('budget: the edit of %s does not apply to %s' % (name, path))
        sys.exit(1)
    open(os.path.join(work, path), 'w').write(text.replace(first + second, second + first, 1))
    edit = build(work, work + '.edit.stats', caps.get('edit'))
    return {'cold': cold, 'edit': edit}


def main():
    args = sys.argv[1:]
    record = '--record' in args
    names = [a for a in args if not a.startswith('--')] or sorted(EDITS)
    kept = json.load(open(FILE)) if os.path.exists(FILE) else None
    caps = {}
    if kept and not record:
        for n in names:
            caps[n] = {run: max(60, 4 * kept['limits']['seconds'] * kept['examples'][n][run]['seconds']) for run in ('cold', 'edit')}
    got = {n: measure(n, caps.get(n, {})) for n in names}
    for n in names:
        for run in got[n]:
            r = got[n][run]
            print('budget: %s %s: %d kernel inferences, %.1f s, %d prover runs%s' % (n, run, r['inferences'], r['seconds'], r['provers'], ' (stopped: four times over the limit in seconds)' if r['stopped'] else ''))
            del r['stopped']
    if record:
        old = kept if kept else {'limits': {'inferences': 1.05, 'seconds': 2.5}, 'examples': {}}
        old['examples'].update(got)
        open(FILE, 'w').write(json.dumps(old, indent=2, sort_keys=True) + '\n')
        print('budget: recorded in hol/budget.json')
        return
    bad = 0
    for n in names:
        for run in got[n]:
            want, have = kept['examples'][n][run], got[n][run]
            for key in ('inferences', 'seconds'):
                limit = want[key] * kept['limits'][key]
                if have[key] > limit:
                    print('budget: %s %s: %s %s is over the budget %s (limit %s, %.0f%% above)' % (n, run, have[key], key, want[key], round(limit, 1), 100 * (have[key] / want[key] - 1)))
                    bad += 1
    if bad:
        print('budget: %d over; make the proofs cheaper, or record a new budget with --record and say why in the commit' % bad)
        sys.exit(1)
    print('budget: within hol/budget.json (inferences x%.2f, seconds x%.1f)' % (kept['limits']['inferences'], kept['limits']['seconds']))


if __name__ == '__main__':
    main()
