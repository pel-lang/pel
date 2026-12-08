from lem2 import rec


def code_for(name, args, base, step):
    A = ' '.join(args)
    import re
    st = re.sub(r'\bk\b', '(DIFF k 1)', step)
    return '''theorem %s_code: !k %s. %s k %s = if k = 0 then %s else %s
proof
  intro; cases "k = 0"
  { rewrite [h1]; simp [%s_def] }
  { have d "1 <= k" { arith }
    note m diff_spec "k" "1"
    have e "SUC (DIFF k 1) = k" { rewrite [arith_suc_add]; arith }
    have g "%s k %s = %s (SUC (DIFF k 1)) %s" { rewrite [e] }
    have nz "(k = 0) <=> F" { split { intro; absurd } { intro; absurd } }
    rewrite [g, nz, cond_false, %s_def] }
qed''' % (name, A, name, A, base, st, name, name, A, name, A, name)


def ceqs():
    L = []
    L.append(code_for('pow2', [], '1', '2 * pow2 k'))
    L.append(code_for('arev', ['b', 'x', 'a'], 'a', 'arev k b (DIV x b) (a * b + MOD x b)'))
    L.append(code_for('alen', ['x'], '0', 'if x = 0 then 0 else 1 + alen k (DIV x 2)'))
    for nm, f, e in [('qband', 'and_bit', 'MOD a 2 * MOD b 2'), ('qbor', 'or_bit', 'DIFF (MOD a 2 + MOD b 2) (MOD a 2 * MOD b 2)'), ('qbxor', 'xor_bit', 'MOD (MOD a 2 + MOD b 2) 2')]:
        L.append(rec(nm, ['a', 'b'], '0', '%s + 2 * REC k (DIV a 2) (DIV b 2)' % e, 'num'))
        L.append('''theorem %s_bitw: !k a b. bitw %s k a b = %s k a b
proof
  apply num_induct
  { intro; rewrite [%s_def, bitw_zero] }
  { intro; rewrite [%s_def, bitw_suc, h1, %s_def] }
qed''' % (nm, f, nm, nm, nm, f))
        B = {'qband': 'BAND', 'qbor': 'BOR', 'qbxor': 'BXOR'}[nm]
        L.append('''theorem %s_code: !a b. %s a b = %s 64 a b
proof intro; rewrite [%s_def, %s_bitw] qed''' % (B, B, nm, B, nm))
    L.append('define qbeq a b = if a then b else ~b;')
    L.append('''theorem qbeq_eq: !a b. qbeq a b <=> (a <=> b)
proof intro; unfold [qbeq_def]; cases "a" { simp [h1] } { simp [h1] } qed''')
    L.append('''theorem asgn_code: !sf x y. asgn sf x y <=> ~qbeq (aneg sf x) (aneg sf y)
proof intro; rewrite [asgn_def, qbeq_eq] qed''')
    L.append('''theorem aov_code: !sf op x y ci. aov sf op x y ci <=>
  qbeq (aneg sf (MOD x (alim sf))) (aneg sf (MOD (if op = 0 then y else anot sf y) (alim sf))) /\\
  ~qbeq (aneg sf (MOD (asum sf op x y ci) (alim sf))) (aneg sf (MOD x (alim sf)))
proof intro; rewrite [aov_def, qbeq_eq] qed''')
    L.append('''theorem aholds_code: !cnd z c nf vf. aholds cnd z c nf vf <=>
  if cnd = 0 then z else if cnd = 1 then ~z else if cnd = 2 then c else if cnd = 3 then ~c
  else if cnd = 4 then nf else if cnd = 5 then ~nf else if cnd = 6 then vf else if cnd = 7 then ~vf
  else if cnd = 8 then c /\\ ~z else if cnd = 9 then ~(c /\\ ~z)
  else if cnd = 10 then qbeq nf vf else if cnd = 11 then ~qbeq nf vf
  else if cnd = 12 then ~z /\\ qbeq nf vf else if cnd = 13 then ~(~z /\\ qbeq nf vf) else T
proof intro; rewrite [aholds_def, qbeq_eq] qed''')
    L.append('''theorem adp3_code: !sf op o0 a x y. adp3 sf op o0 a x y =
  if op = 0 then (if o0 = 0 then a + x * y else a + DIFF (alim sf) (MOD (x * y) (alim sf)))
  else if op = 1 then
    a + (if qbeq (asgn 0 (MOD x 4294967296) (MOD y 4294967296)) (o0 = 0)
         then DIFF WORD (amag 0 (MOD x 4294967296) * amag 0 (MOD y 4294967296))
         else amag 0 (MOD x 4294967296) * amag 0 (MOD y 4294967296))
  else if op = 5 then
    a + (if o0 = 0 then MOD x 4294967296 * MOD y 4294967296 else DIFF WORD (MOD x 4294967296 * MOD y 4294967296))
  else if op = 2 then
    (if asgn 1 x y then DIFF WORD (DIV (amag 1 x * amag 1 y + DIFF WORD 1) WORD) else DIV (amag 1 x * amag 1 y) WORD)
  else DIV (x * y) WORD
proof intro; rewrite [adp3_def, qbeq_eq] qed''')
    return L
