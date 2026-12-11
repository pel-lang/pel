import os, re, sys


def make(build, name, out):
    s = open(os.path.join(build, name + '_body.thy')).read()
    code = open(os.path.join(build, name + '_code.thy')).read()
    m = re.search(r'define pel_%s_code = (.*?);' % name, code, re.S)
    ins = re.findall(r'Cons (\((?:[^()]|\([^()]*\))*\)|[A-Z][a-z]+)', m.group(1))
    ins = [i[1:-1] if i.startswith('(') else i for i in ins]
    N = len(ins)
    i = s.index('theorem pel_%s_pro:' % name)
    pro = s[i:].split('\nqed\n')[0] + '\nqed\n'
    head, proof = pro.split('\nproof\n', 1)
    hyp = head.split('==>\n  ?u. reaches')[0].split(':', 1)[1]
    concl = head.split('?u. reaches f R W (Mach r z c q h nf vf) u /\\ ', 1)[1]
    t = ''
    t += 'theorem pel_%s_exact:%s==>\n  ?u. spentx 0 %d f R W (Mach r z c q h nf vf) u /\\ %s\nproof\n' % (name, hyp, N, concl)
    a = 'apply reach_here; simp [at_def]'
    assert proof.count(a) == 1
    k = proof.index(a)
    rest = proof[k + len(a):]
    j = rest.rindex('}' * 20)
    closing = rest[j:]
    mid = rest[:j]
    depth = len(re.match(r'\}+', closing.strip()).group(0))
    t += proof[:k] + 'apply reach_here_x { arith } { simp [at_def]' + mid + '}\n' + closing
    G = concl.strip()
    assert G.startswith('(at u (') and G.endswith('))')
    G = G[len('(at u '):-1]
    open(out, 'w').write(t)
    runs = s[s.index('theorem pel_%s_runs:' % name):].split('\nqed\n')[0]
    rhead = runs.split('\nproof\n')[0]
    rconcl = rhead.split('==>\n  ', 1)[1]
    vars_ = re.match(r'theorem pel_%s_runs: !([^.]*)\.' % name, rhead).group(1)
    names = [re.sub(r'[():]|num -> num|seq', '', v).strip() for v in re.findall(r'\([^)]*\)|\S+', vars_)]
    args = ' '.join('"%s"' % v for v in names)
    x = '\ntheorem pel_%s_runx:%s==>\n  %s\nproof\n  intro\n' % (name, hyp, rconcl.replace('reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1)', 'reaches_in f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) %d' % N))
    x += '  obtain "?u. spentx 0 %d f R W (Mach r z c q h nf vf) u /\\ at u %s" { apply pel_%s_exact %s >> assumption }\n' % (N, G, name, args)
    x += '  have all "?w. reaches_in f R W (Mach r z c q h nf vf) w %d /\\ at w %s"\n    { apply spentx_run "f" "R" "W" "Mach r z c q h nf vf" "\\w. at w %s" "%d"; exists "u"; split >> assumption }\n' % (N, G, G, N)
    x += '  obtain "?w. reaches_in f R W (Mach r z c q h nf vf) w %d /\\ at w %s" { assumption }\n' % (N, G)
    x += '  apply at_run_in "f" "R" "W" "Mach r z c q h nf vf" "%d" "w" >> assumption\nqed\n' % N
    open(out, 'a').write(x)
    c9 = []
    cur = 'a9'
    for ix in ins:
        c9.append(cur)
        mm = re.match(r'Movz 9 (\d+)$', ix)
        if mm:
            cur = mm.group(1)
    d = ''
    for j in reversed(range(N)):
        p = 'q + %d' % (4 * j) if j else 'q'
        ix = ins[j]
        if ix == 'Ret':
            body = 'SCons (%s) (SCons a30 o)' % p
        else:
            if ix.startswith('Ldrq'):
                ob = 'SCons (%s) (SCons (a0 + 8 * %s) o)' % (p, c9[j])
            elif ix.startswith('Strq'):
                ob = 'SCons (%s) (SCons (a2 + 8 * %s) o)' % (p, c9[j])
            else:
                ob = 'SCons (%s) o' % p
            body = 'pel_%s_lk%d q a0 a2 a30 (%s)' % (name, j + 1, ob)
        d += 'define pel_%s_lk%d (q:num) (a0:num) (a2:num) (a30:num) (o:seq) = %s;\n' % (name, j, body)
    d += 'define pel_%s_leak (q:num) (ox:seq) (x0:num) (x2:num) (x30:num) = pel_%s_lk0 q x0 x2 x30 ox;\n' % (name, name)
    w = '\n' + d + '\ntheorem pel_%s_weak: !f R W q a0 a2 a30 a9. installed pel_%s_code f q /\\ q + %d < WORD /\\ a0 + 128 < WORD /\\ (!p. a0 <= p /\\ p < a0 + 128 ==> R p) /\\ a2 + 128 < WORD /\\ (!p. a2 <= p /\\ p < a2 + 128 ==> W p) ==>\n  owk f R W a0 a2 a30 a9 q (pel_%s_lk0 q a0 a2 a30) %d\nproof\n  intro\n' % (name, name, 4 * N, name, N)
    w += '  have ins "installed pel_%s_code f q" { assumption }\n  unfold_at ins [pel_%s_code_def, installed_def, add_assoc]\n' % (name, name)
    w += '  have rr "!p. a0 <= p /\\ p < a0 + 128 ==> R p" { assumption }\n  have wr "!p. a2 <= p /\\ p < a2 + 128 ==> W p" { assumption }\n'
    rule = {'Vfmovd': 'vfmovd', 'Vext': 'vext', 'Vadd4': 'vadd4', 'Veor': 'veor', 'Vshl4': 'vshl4', 'Vsri4': 'vsri4'}
    for j in reversed(range(N)):
        p = 'q + %d' % (4 * j) if j else 'q'
        p1 = 'q + %d' % (4 * j + 4)
        ix = ins[j]
        L = 'pel_%s_lk%d q a0 a2 a30' % (name, j)
        L1 = 'pel_%s_lk%d q a0 a2 a30' % (name, j + 1)
        st = 'owk f R W a0 a2 a30 %s (%s) (%s) %d' % (c9[j], p, L, N - j)
        alts = '{ assumption | arith | { intro; simp [pel_%s_lk%d_def] } | { intro; apply rr; arith } | { intro; apply wr; arith } }' % (name, j)
        if ix == 'Ret':
            w += '  have w%d "%s" { apply owk_ret >> %s }\n' % (j, st, alts)
            continue
        base = '"f" "R" "W" "a0" "a2" "a30" "%s" "%s" "%s" "%s" "%d" "%d" "%s"' % (c9[j], p, L, L1, N - j - 1, N - j, p1)
        parts = ix.replace('Vector (', '').replace(')', '').split()
        if parts[0] == 'Movz' and parts[1] == '9':
            r, extra = 'movz9', ' "%s"' % parts[2]
        elif ix == 'Ldrq 10 0 9':
            r, extra = 'ldrq', ''
        elif ix == 'Strq 10 2 9':
            r, extra = 'strq', ''
        elif parts[0] == 'Vfmovx' and parts[1] == '10':
            r, extra = 'vfmovx10', ' "%s"' % parts[2]
        elif parts[0] in rule:
            r, extra = rule[parts[0]], ''.join(' "%s"' % a for a in parts[1:])
        else:
            sys.exit('ct: %s is given code and has no observation rule for the instruction %s' % (name, ix))
        w += '  have w%d "%s" { apply owk_%s %s%s >> %s }\n' % (j, st, r, base, extra, alts)
    w += '  assumption\nqed\n'
    open(out, 'a').write(w)
    c = s[s.index('theorem pel_%s_contract:' % name):].split('\nqed\n')[0]
    chead, cproof = c.split('\nproof\n', 1)
    mw = re.search(r'meets f q n (\S+) (\S+)$', chead)
    lk = '(\\a o. pel_%s_leak q o (a 0) (a 2) (a 30))' % name
    o = '\n' + chead.replace('theorem pel_%s_contract:' % name, 'theorem pel_%s_obs:' % name).replace(mw.group(0), 'meets_o %s f q n %s %s' % (lk, mw.group(1), mw.group(2))) + '\nproof\n'
    k1 = cproof.index('  obtain "?k z1 c1 p1 h1 nf1 vf1. reaches f R W')
    k2 = cproof.index('  exists "k" "z1" "c1" "h1" "nf1" "vf1"')
    pre = cproof[:k1].replace('unfold [meets_def]', 'unfold [meets_o_def]')
    ob = cproof[k1:k2].replace('reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1)', 'reaches_in f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) %d' % N).replace('apply pel_%s_runs' % name, 'apply pel_%s_runx' % name)
    post = cproof[k2:]
    o += pre + ob
    o += '  have wk "owk f R W (r 0) (r 2) (r 30) (r 9) q (pel_%s_lk0 q (r 0) (r 2) (r 30)) %d"\n    { have rq "pel_%s_requires s_ini s_ks" { assumption }\n      unfold_at rq [pel_%s_requires_def]\n      have n1 "r 1 = 16" { arith }\n      have n3 "r 3 = 16" { arith }\n      apply pel_%s_weak >> { assumption | arith | { intro; auto } } }\n' % (name, N, name, name, name)
    o += '  unfold_at wk [owk_def]\n'
    o += '  have wkk "!(r1:num -> num) z c h nf vf o. r1 0 = r 0 /\\ r1 2 = r 2 /\\ r1 30 = r 30 /\\ r1 9 = r 9 ==> ?t. oreach f R W (Mach r1 z c q h nf vf) o t (pel_%s_lk0 q (r 0) (r 2) (r 30) o) %d" { assumption }\n' % (name, N)
    o += '  obtain "?t. oreach f R W (Mach r z c q h nf vf) o t (pel_%s_lk0 q (r 0) (r 2) (r 30) o) %d" { apply wkk; simp }\n' % (name, N)
    o += '  have tu "t = Mach k z1 c1 p1 h1 nf1 vf1" { apply oreach_join "f" "R" "W" "Mach r z c q h nf vf" "o" "t" "pel_%s_lk0 q (r 0) (r 2) (r 30) o" "%d" "Mach k z1 c1 p1 h1 nf1 vf1" >> assumption }\n' % (name, N)
    o += '  have pe "p1 = r 30" { assumption }\n'
    o += '  have orun "oreach f R W (Mach r z c q h nf vf) o (Mach k z1 c1 (r 30) h1 nf1 vf1) (pel_%s_lk0 q (r 0) (r 2) (r 30) o) %d"\n    { have e2 "Mach k z1 c1 p1 h1 nf1 vf1 = t" { rewrite [tu] }; have e3 "Mach k z1 c1 (r 30) h1 nf1 vf1 = Mach k z1 c1 p1 h1 nf1 vf1" { rewrite [pe] }; rewrite [e3]; rewrite [e2]; assumption }\n' % (name, N)
    post = post.replace('exists "k" "z1" "c1" "h1" "nf1" "vf1"', 'exists "%d" "k" "z1" "c1" "h1" "nf1" "vf1"' % N)
    post = post.replace('  have pe "p1 = r 30" { assumption }\n', '')
    post = post.replace('{ have e "r 30 = p1" { rewrite [pe] }; rewrite [e]; assumption }', '{ rewrite [pel_%s_leak_def]; assumption }' % name)
    o += post + '\nqed\n'
    o += '\ntheorem pel_%s_ct: !f q n. installed pel_%s_code f q /\\ q + pel_%s_size < WORD ==>\n  meets2 (oarm f) arm_std n %s obs_any (obs_z %s %s) q\nproof\n  intro; apply meets_o_meets2; apply pel_%s_obs >> assumption\nqed\n' % (name, name, name, mw.group(1), mw.group(2), lk, name)
    open(out, 'a').write(o)
    return N
