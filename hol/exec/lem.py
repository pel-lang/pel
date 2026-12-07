from core import *

def lemmas():
    L = []
    L.append('''theorem qwr_pt: !(r:num -> num) e d v i. qwr r e d v i = if e /\\ i = d then v else r i
proof intro; unfold [qwr_def, UPDATE_def]; cases "e:bool" >> simp qed''')
    L.append('''theorem qvw_lo: !(r:num -> num) e d v i. i < 64 ==> qvw r e d v i = r i
proof
  intro; unfold [qvw_def, setv_def, splice_def]
  cases "e:bool" { have n "~(64 + 16 * d <= i)" { arith }; simp [n] } { simp }
qed''')
    L.append('''theorem qvw_far: !(r:num -> num) e d v i. (e ==> d < 32) ==> 576 <= i ==> qvw r e d v i = r i
proof
  intro; unfold [qvw_def, setv_def, splice_def]
  cases "e:bool" { have dl "d < 32" { apply h1; assumption }; have n "~(i < 64 + 16 * d + 16)" { arith }; simp [n] } { simp }
qed''')
    L.append('''theorem qvw_at: !(r:num -> num) e d v k i. i < 16 ==> qvw r e d v (64 + 16 * k + i) = if e /\\ d = k then vbyte v i else r (64 + 16 * k + i)
proof
  intro; unfold [qvw_def, setv_def, splice_def]
  cases "e:bool"
  { cases "d = k"
    { have a "64 + 16 * k <= 64 + 16 * k + i /\\ 64 + 16 * k + i < 64 + 16 * k + 16" { split >> arith }
      have b "DIFF (64 + 16 * k + i) (64 + 16 * k) = i" { apply arith_diff; arith }
      rewrite [h3]; simp [a, b] }
    { have a "~(64 + 16 * d <= 64 + 16 * k + i /\\ 64 + 16 * k + i < 64 + 16 * d + 16)"
        { intro; cases "d < k" { arith } { arith } }
      simp [a] } }
  { simp }
qed''')
    L.append('''theorem pow2_add: !a b. pow2 (a + b) = pow2 a * pow2 b
proof
  apply num_induct
  { intro; simp; arith }
  { intro; have e "SUC n + b = SUC (n + b)" { arith }; rewrite [e, pow2_suc, h1]; simp [arith_mult_assoc] }
qed''')
    L.append('''theorem qdd_aux: !b c x q s. x = c * q + s ==> b * x = q * (b * c) + b * s
proof
  intro; rewrite [h1]
  note t arith_mult_add "b" "c * q" "s"
  note u arith_mult_assoc "b" "c" "q"
  note v arith_mult_comm "b * c" "q"
  rewrite [t, u, v]
qed''')
    L.append('''theorem div_div: !a b c. 0 < b ==> 0 < c ==> DIV (DIV a b) c = DIV a (b * c)
proof
  intro
  note d1 div_mod "a" "b"
  note d2 div_mod "DIV a b" "c"
  have m1 "a = b * DIV a b + MOD a b /\\ MOD a b < b" { apply d1; assumption }
  have m2 "DIV a b = c * DIV (DIV a b) c + MOD (DIV a b) c /\\ MOD (DIV a b) c < c" { apply d2; assumption }
  have e "b * DIV a b = DIV (DIV a b) c * (b * c) + b * MOD (DIV a b) c" { apply qdd_aux; cases m2; assumption }
  have g "DIV a (b * c) = DIV (DIV a b) c"
  { apply arith_div "a" "b * c" "DIV (DIV a b) c" "b * MOD (DIV a b) c + MOD a b"
    { arith }
    { have l "MOD (DIV a b) c + 1 <= c" { arith }
      note t arith_le_mul "b" "MOD (DIV a b) c + 1" "c"
      have u "b * (MOD (DIV a b) c + 1) <= b * c" { apply t; assumption }
      have v "b * (MOD (DIV a b) c + 1) = b * MOD (DIV a b) c + b" { note w arith_mult_add "b" "MOD (DIV a b) c" "1"; rewrite [w]; arith }
      arith } }
  rewrite [g]
qed''')
    L.append('''theorem vbyte_suc: !v j. vbyte v (j + 1) = vbyte (DIV v 256) j
proof
  intro; unfold [vbyte_def]
  have p "pow2 (8 * (j + 1)) = 256 * pow2 (8 * j)" { have e "8 * (j + 1) = 8 + 8 * j" { arith }; rewrite [e, pow2_add, pow2_8] }
  have q "0 < pow2 (8 * j)" { apply pow2_pos }
  have r "DIV (DIV v 256) (pow2 (8 * j)) = DIV v (256 * pow2 (8 * j))" { apply div_div { arith } { assumption } }
  rewrite [p, r]
qed''')
    L.append('''theorem vbyte_zero: !v. vbyte v 0 = MOD v 256
proof intro; unfold [vbyte_def]; simp; have e "DIV v 1 = v" { apply arith_div "v" "1" "v" "0" >> arith }; rewrite [e] qed''')
    L.append('''theorem store_pt: !k h a v q. store k h a v q = if a <= q /\\ q < a + k then vbyte v (DIFF q a) else h q
proof
  apply num_induct
  { intro; rewrite [store_def]; have n "~(a <= q /\\ q < a)" { arith }; simp [n] }
  { intro; rewrite [store_def, h1]
    cases "a + 1 <= q /\\ q < a + 1 + n"
    { have a1 "a <= q /\\ q < a + SUC n" { split >> arith }
      have e "DIFF q a = DIFF q (a + 1) + 1" { note d diff_spec "q" "a + 1"; apply arith_diff; arith }
      have nq "~(q = a)" { arith }
      have c1 "q < SUC (a + n)" { arith }
      simp [a1, c1, e, vbyte_suc, UPDATE_def, nq] }
    { cases "q = a"
      { rewrite [h3]
        have f1 "(a + 1 <= a) <=> F" { split { intro; arith } { intro; absurd } }
        have f2 "a < SUC (a + n)" { arith }
        have f3 "DIFF a a = 0" { apply arith_diff; arith }
        simp [f1, f2, f3, arith_le_refl, vbyte_zero, UPDATE_def] }
      { have a1 "(a <= q /\\ q < SUC (a + n)) <=> F"
          { split
            { intro; cases "a + 1 <= q"
              { have y "a + 1 <= q /\\ q < a + 1 + n" { split >> arith }; absurd }
              { arith } }
            { intro; absurd } }
        simp [a1, UPDATE_def] } } }
qed''')
    L.append("""theorem qw_hi: !(r:num -> num) e d v j. (e ==> d < 32) ==> 32 <= j ==> qwr r e d v j = r j
proof intro; unfold [qwr_def, UPDATE_def]; cases "e:bool" { have dl "d < 32" { apply h1; assumption }; have n "~(j = d)" { arith }; simp [n] } { simp } qed""")
    for k in range(32):
        L.append("""theorem qvw_at%d: !(r:num -> num) e d v i. i < 16 ==> qvw r e d v (%d + i) = if e /\\ d = %d then vbyte v i else r (%d + i)
proof intro; note t qvw_at "r" "e" "d" "v" "%d" "i"; have a "64 + 16 * %d + i = %d + i" { arith }; unfold_at t [a]; apply h2; assumption qed""" % (k, 64 + 16 * k, k, 64 + 16 * k, k, k, 64 + 16 * k))
    return '\n\n'.join(L) + '\n'
