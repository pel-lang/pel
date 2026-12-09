import re, sys
root = sys.argv[1]
s = open(root + '/prover/theories/logic.thy').read()
def thm(name):
    m = re.search(r'\ntheorem %s:.*?\nqed\n' % name, s, re.S)
    return m.group(0).strip() + '\n'
def must(t, a, b, n=1):
    if t.count(a) < 1:
        raise SystemExit('obscalls: missing: ' + a[:90])
    return t.replace(a, b) if n == 0 else t.replace(a, b, n)
LK = 'lk (Blr x) r p ox'
U30 = 'UPDATE r 30 (WADD p 4)'
out = []
out.append('''define obs_any (a:num -> num) (h:num -> num) (t:seq) (t1:seq) = T;

define obs_z (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (L:(num -> num) -> seq -> seq) U V a h (t:seq) (Q:num -> (num -> num) -> seq -> bool) =
  Z U V a h (\\v h1. Q v h1 (L a t));
''')
t = thm('evs_arm_fines')
t = must(t, 'evs_arm_fines', 'evs_oarm_fines')
t = must(t, '(P:mach -> elog -> bool)', '(P:mach -> seq -> bool)')
t = must(t, 'evs (arm f R W)', 'evs (oarm f R W)', 0)
t = must(t, 'have a "arm f R W s\' t\' s1 (t1:elog)" { assumption }; unfold_at a [arm_def]', 'have a "oarm f R W s\' t\' s1 (t1:seq)" { assumption }; unfold_at a [oarm_def]')
out.append(t)
t = thm('tri_callmid')
t = must(t, 'theorem tri_callmid: !f p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> bool).', 'theorem tro_callmid: !f p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> bool) (L:(num -> num) -> seq -> seq) ox.')
t = must(t, '  meets f qc n M Z ==> (!q. tame', '  meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==> (!q. tame')
t = must(t, '  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (cmid', '  tro f ox (L (%s) (%s)) (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (cmid' % (U30, LK))
t = must(t, '  have mt0 "meets f qc n M Z" { assumption }\n  have mt "meets2 (arm f) arm_std n M quiet (lift_z Z) qc" { apply lift2; assumption }', '  have mt "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc" { assumption }')
t = must(t, 'unfold [tri_def]; intro', 'unfold [tro_def]; intro')
post = '(\\v h1 (t2:elog). ?zs. (Post:num -> pieces -> bool) v zs /\\ stars zs U V (feet_d ys) (feet_e ys) h1)'
posto = '(\\v h1 (t2:seq). t2 = L (%s) (%s) /\\ (?zs. (Post:num -> pieces -> bool) v zs /\\ stars zs U V (feet_d ys) (feet_e ys) h1))' % (U30, LK)
t = must(t, post, posto, 0)
t = must(t, post[1:-1], posto[1:-1], 0)
t = must(t, 'have run "evs (arm f R W) (quiet (', 'have run "evs (oarm f R W) (obs_any (')
i = t.index('have run "evs')
j = t.index('\n', i)
line = t[i:j]
line = must(line, ' t) (\\u t1. c_leave', ' (%s)) (\\u t1. c_leave' % LK)
assert line.endswith(' t"'), line[-80:]
line = line[:-3] + ' (%s)"' % LK
t = t[:i] + line + t[j:]
t = must(t, 'apply meets2_at "arm f" "arm_std" "n" "M" "quiet" "lift_z Z" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t"', 'apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "%s"' % LK)
t = must(t, '{ rewrite [arm_std_parts, regs_def, memory_def, lift_z_def, r31]; apply zz }', '{ rewrite [arm_std_parts, regs_def, memory_def, obs_z_def, r31]; simp []; unfold_at zz [rb]; assumption }')
i = t.index('  have run2 "evs')
j = t.index('  apply evs_rule2;', i)
body = '(\\u t1. ((mpc u = WADD p 4 /\\ abi (regs u) (%s)) /\\ (t1 = L (%s) (%s) /\\ (?zs. (Post:num -> pieces -> bool) (regs u 0) zs /\\ stars zs U V (feet_d ys) (feet_e ys) (memory u))) /\\ (!q. ~(r 31 <= q + n /\\ q < r 31) /\\ ~M (%s) q ==> memory u q = x4 q)) /\\ fines u)' % (U30, U30, LK, U30)
guard = 'obs_any (%s) x4 (%s)' % (U30, LK)
run2 = '  have run2 "evs (oarm f R W) (%s) %s (Mach (%s) x1 x2 qc x4 x5 x6) (%s)"\n    { apply evs_oarm_fines >> assumption }\n' % (guard, body, U30, LK)
t = t[:i] + run2 + t[j:]
t = must(t, 'apply evs_rule2; conjs >> { { unfold [canstep_def, arm_def]; exists "step s f R W" "t"; simp } | {', 'apply evs_rule2; conjs >> { simp | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) ox"; simp } | {')
t = must(t, '''    intro; have a "arm f R W s (t:elog) s1 t1" { assumption }; unfold_at a [arm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et1 "t1 = (t:elog)" { assumption }
    rewrite [es1, et1, stp]''', '''    intro; have a "oarm f R W s ox s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et0 "t1 = lk (f (mpc s)) (regs s) (mpc s) ox" { assumption }
    have et1 "t1 = %s" { rewrite [et0, ps, rg, fp] }
    rewrite [es1, et1, stp]''' % LK)
i = t.index('    apply evs_weak "arm f R W"')
j = t.index(' >> {', i)
t = t[:i] + '    apply evs_weak "oarm f R W" "%s" "\\x:seq. T" "%s"' % (guard, body.replace('"', '\\"')) + t[j:]
t = must(t, '{ { intro1; take "qq"; unfold_at qq [quiet_def]; assumption } | assumption | {', '{ { intro; simp [] } | assumption | {')
out.append(t)
t = thm('cs_call')
t = must(t, 'theorem cs_call: !p1 f p x qc n M Z r z c b s0 ys ws U V Q (Post:num -> pieces -> bool).', 'theorem cs_call_o: !p1 f p x qc n M Z r z c b s0 ys ws U V Q (Post:num -> pieces -> bool) (L:(num -> num) -> seq -> seq) ox oy.')
t = must(t, 'meets f qc n M Z ==>', 'meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==>')
MID = 'L (UPDATE r 30 p1) (%s)' % LK
t = must(t, 'tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q', 'tro f (%s) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q' % MID, 0)
t = must(t, '  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) Q\nproof', '  tro f ox oy (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) Q\nproof')
t = must(t, 'apply tri_seq "f" "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)" "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post" "Q"', 'apply tro_seq "f" "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)" "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post" "Q" "ox" "%s" "oy"' % MID)
t = must(t, '{ apply tri_callmid "f" "p" "x" "qc" "n" "M" "Z" >> { assumption | { rewrite [e1]; assumption } } }', '{ have e2 "p1 = WADD p 4" { rewrite [e1] }; rewrite [e2]; apply tro_callmid "f" "p" "x" "qc" "n" "M" "Z" >> { assumption | { rewrite [e1]; assumption } } }')
t = must(t, '{ unfold [tri_def]; intro', '{ unfold [tro_def]; intro')
t = must(t, 'apply tri_at "f" "cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)" >> assumption', 'apply tro_at "f" "cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)" "Q" >> assumption')
out.append(t)
t = thm('cs_callp')
t = must(t, 'theorem cs_callp: !ys ws (Post:num -> pieces -> bool) qc n M Z p1 x xs f p r z c b s0 U V Q.', 'theorem cs_callp_o: !ys ws (Post:num -> pieces -> bool) qc n M Z (L:(num -> num) -> seq -> seq) p1 x xs f p r z c b s0 U V Q ox oy.')
t = must(t, 'meets f qc n M Z ==>', 'meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==>')
t = must(t, 'tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q', 'tro f (%s) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q' % MID)
t = must(t, '  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) Q\nproof', '  tro f ox oy (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) Q\nproof')
t = must(t, 'apply cs_call "p1" "f" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Q" "Post"', 'apply cs_call_o "p1" "f" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Q" "Post" "L" "ox" "oy"')
out.append(t)
t = thm('tri_meets2')
t = must(t, 'theorem tri_meets2: !f q n M Z (P:', 'theorem tro_meets2: !f q n M Z (Lk:(num -> num) -> seq -> seq) (P:')
t = must(t, '  (!s0 G. tri f (P s0 G) (Q s0 G)) ==>', '  (!s0 G o. tro f o (Lk (regs s0) o) (P s0 G) (Q s0 G)) ==>')
t = must(t, '  meets2 (arm f) arm_std n M quiet (lift_z Z) q\nproof', '  meets2 (oarm f) arm_std n M obs_any (obs_z Z Lk) q\nproof')
t = must(t, 'have tr "!s0 G. tri f (', 'have tr "!s0 G o. tro f o (Lk (regs s0) o) (')
t = must(t, 'unfold [meets2_def, arm_std_parts, lift_z_def]; intro', 'unfold [meets2_def, arm_std_parts, obs_z_def]; intro')
t = must(t, "(\\v h1. Q' v h1 t)", "(\\v h1. Q' v h1 (Lk (regs s) t))", 0)
t = must(t, '"\\v h1. Q\' v h1 t"', '"\\v h1. Q\' v h1 (Lk (regs s) t)"', 0)
t = must(t, 'have e "evs (arm f R W) (\\x. x = t) (\\u x. x = t /\\ fines u', 'have e "evs (oarm f R W) (\\x. T) (\\u x. x = Lk (regs s) t /\\ fines u')
t = must(t, 's t"\n    { apply tri_at "f" "P s (\\v h1. Q\' v h1 (Lk (regs s) t))" >> { apply tr | assumption } }', 's t"\n    { apply tro_at "f" "P s (\\v h1. Q\' v h1 (Lk (regs s) t))" "Q s (\\v h1. Q\' v h1 (Lk (regs s) t))" "t" "Lk (regs s) t" >> { apply tr | assumption } }')
t = must(t, 'apply evs_weak "arm f R W" "\\x. x = t" "quiet (regs s) (memory s) t" "\\u x. x = t /\\ fines u', 'apply evs_weak "oarm f R W" "\\x:seq. T" "obs_any (regs s) (memory s) t" "\\u x. x = Lk (regs s) t /\\ fines u')
t = must(t, '>> { assumption | { intro; unfold [quiet_def]; assumption } | {', '>> { assumption | { intro; simp [obs_any_def] } | {')
t = must(t, "Q' (regs s' 0) (memory s') t\"", "Q' (regs s' 0) (memory s') (Lk (regs s) t)\"")
t = must(t, 'have tt "t\' = t" { assumption }', 'have tt "t\' = Lk (regs s) t" { assumption }')
out.append(t)
t = thm('tri_fn')
t = must(t, "(B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool).\n", "(B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (Lk:(num -> num) -> seq -> seq).\n")
t = must(t, 'theorem tri_fn:', 'theorem tro_fn:')
t = must(t, '  (!r z c x U V G b cs fr. B r x G', '  (!r z c x U V G b cs fr o. B r x G')
t = must(t, '     tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (fpost r G)) ==>', '     tro f o (Lk r o) (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (fpost r G)) ==>')
t = must(t, '  meets f q (n + 8 * N) M Z\nproof', '  meets2 (oarm f) arm_std (n + 8 * N) M obs_any (obs_z Z Lk) q\nproof')
t = must(t, 'have t1 "!r z c x U V G b cs fr. (B:', 'have t1 "!r z c x U V G b cs fr o. (B:')
t = must(t, "sq_len fr = N ==> tri f (cst q r z c", "sq_len fr = N ==> tro f o (Lk r o) (cst q r z c")
t = must(t, '  apply any_meets\n  have m "meets2 (arm f) arm_std (n + 8 * N) M quiet (lift_z Z) q" {\n    apply tri_meets2 "f" "q" "n + 8 * N" "M" "Z" "', '  have m "meets2 (oarm f) arm_std (n + 8 * N) M obs_any (obs_z Z Lk) q" {\n    apply tro_meets2 "f" "q" "n + 8 * N" "M" "Z" "Lk" "')
t = must(t, '{ intro1; intro1; unfold [tri_def]; intro\n      apply tri_at "f" ', '{ intro1; intro1; intro1; unfold [tro_def]; intro\n      apply tro_at "f" ')
t = must(t, '"fpost (regs s0) G" >> { { apply t1 >> assumption } | assumption } }', '"fpost (regs s0) G" "o" "Lk (regs s0) o" >> { { apply t1 >> assumption } | assumption } }')
t = must(t, '  unfold_at m [arm_any]; assumption\nqed', '  assumption\nqed')
out.append(t)
open(root + '/hol/obs_calls.thy', 'w').write('\n'.join(out))
