theorem digit_suc: !k x. DIV x (pow2 (SUC k)) = DIV (DIV x 2) (pow2 k)
proof
  intro; rewrite [pow2_suc]
  have p "0 < pow2 k" { apply pow2_pos }
  have two "0 < 2" { arith }
  note a div_mod "x" "2"
  note b div_mod "DIV x 2" "pow2 k"
  note c mul_two "DIV (DIV x 2) (pow2 k)" "pow2 k"
  apply arith_div "x" "2 * pow2 k" "DIV (DIV x 2) (pow2 k)" "MOD x 2 + 2 * MOD (DIV x 2) (pow2 k)" >> arith
qed

theorem digit_zero: !x. MOD (DIV x (pow2 0)) 2 = MOD x 2
proof intro; rewrite [pow2_zero]; have one "DIV x 1 = x" { arith }; rewrite [one] qed

theorem digits_equal: !n a b. a < pow2 n ==> b < pow2 n ==>
  (!k. k < n ==> MOD (DIV a (pow2 k)) 2 = MOD (DIV b (pow2 k)) 2) ==> a = b
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; unfold_at h2 [pow2_zero]; arith }
  { intro
    unfold_at h2 [pow2_suc]; unfold_at h3 [pow2_suc]
    have low "MOD (DIV a (pow2 0)) 2 = MOD (DIV b (pow2 0)) 2" { apply h4; arith }
    unfold_at low [digit_zero]
    have high "DIV a 2 = DIV b 2"
    { apply h1
      { apply half_below; assumption }
      { apply half_below; assumption }
      { intro
        have eq "MOD (DIV a (pow2 (SUC k))) 2 = MOD (DIV b (pow2 (SUC k))) 2" { apply h4; arith }
        unfold_at eq [digit_suc]; assumption } }
    have two "0 < 2" { arith }
    note d div_mod "a" "2"
    note e div_mod "b" "2"
    arith }
qed

theorem digit_bitw: !f. (!u v. u < 2 /\ v < 2 ==> f u v < 2) ==>
  !n k x y. k < n ==> MOD (DIV (bitw f n x y) (pow2 k)) 2 =
  f (MOD (DIV x (pow2 k)) 2) (MOD (DIV y (pow2 k)) 2)
proof
  intro1; intro1; apply num_induct
  { intro; arith }
  { intro
    have two "0 < 2" { arith }
    note dx div_mod "x" "2"
    note dy div_mod "y" "2"
    have fit "f (MOD x 2) (MOD y 2) < 2" { apply h1; arith }
    cases "k = 0"
    { have z "k = 0" { assumption }
      rewrite [z, digit_zero, bitw_suc]
      apply arith_mod "f (MOD x 2) (MOD y 2) + 2 * bitw f n (DIV x 2) (DIV y 2)" "2" "bitw f n (DIV x 2) (DIV y 2)" "f (MOD x 2) (MOD y 2)" >> arith }
    { have pos "1 <= k" { arith }
      note km diff_spec "k" "1"
      obtain "?j. k = SUC j" { exists "DIFF k 1"; rewrite [arith_suc_add]; arith }
      have kj "k = SUC j" { assumption }
      have drop "DIV (bitw f (SUC n) x y) 2 = bitw f n (DIV x 2) (DIV y 2)"
      { rewrite [bitw_suc]
        apply arith_div "f (MOD x 2) (MOD y 2) + 2 * bitw f n (DIV x 2) (DIV y 2)" "2" "bitw f n (DIV x 2) (DIV y 2)" "f (MOD x 2) (MOD y 2)" >> arith }
      rewrite [kj, digit_suc, drop]; apply h2; arith } }
qed

theorem digit_small: !k a. MOD (DIV a (pow2 k)) 2 < 2
proof intro; have two "0 < 2" { arith }; note d div_mod "DIV a (pow2 k)" "2"; arith qed

theorem digit_nil: !k. MOD (DIV 0 (pow2 k)) 2 = 0
proof
  intro
  have p "0 < pow2 k" { apply pow2_pos }
  have z "DIV 0 (pow2 k) = 0" { apply arith_div "0" "pow2 k" "0" "0" >> arith }
  rewrite [z]; simp
qed

theorem digit_prefix: !n k. k < n ==> MOD (DIV (DIFF (pow2 n) 1) (pow2 k)) 2 = 1
proof
  apply num_induct
  { intro; arith }
  { intro
    note p pow2_pos "n"
    note m mask_half "pow2 n"
    cases "k = 0"
    { have z "k = 0" { assumption }; rewrite [z, digit_zero, pow2_suc]; arith }
    { have pos "1 <= k" { arith }
      note km diff_spec "k" "1"
      obtain "?j. k = SUC j" { exists "DIFF k 1"; rewrite [arith_suc_add]; arith }
      have kj "k = SUC j" { assumption }
      have half "DIV (DIFF (2 * pow2 n) 1) 2 = DIFF (pow2 n) 1" { arith }
      rewrite [kj, digit_suc]; rewrite [pow2_suc, half]; apply h1; arith } }
qed

theorem digit_all: !k. k < 64 ==> MOD (DIV 18446744073709551615 (pow2 k)) 2 = 1
proof
  intro
  have row "MOD (DIV (DIFF (pow2 64) 1) (pow2 k)) 2 = 1" { apply digit_prefix; assumption }
  simp_at row [pow2_64]; assumption
qed

theorem word_digits: !x y. x < 18446744073709551616 ==> y < 18446744073709551616 ==>
  (!k. k < 64 ==> MOD (DIV x (pow2 k)) 2 = MOD (DIV y (pow2 k)) 2) ==> x = y
proof intro; apply digits_equal "64" "x" "y" { rewrite [pow2_64]; assumption } { rewrite [pow2_64]; assumption } { assumption } qed

theorem digit_and: !k x y. k < 64 ==> MOD (DIV (BAND x y) (pow2 k)) 2 =
  and_bit (MOD (DIV x (pow2 k)) 2) (MOD (DIV y (pow2 k)) 2)
proof intro; unfold [BAND_def]; apply digit_bitw { apply and_bit2 } { assumption } qed

theorem digit_or: !k x y. k < 64 ==> MOD (DIV (BOR x y) (pow2 k)) 2 =
  or_bit (MOD (DIV x (pow2 k)) 2) (MOD (DIV y (pow2 k)) 2)
proof intro; unfold [BOR_def]; apply digit_bitw { apply or_bit2 } { assumption } qed

theorem digit_xor: !k x y. k < 64 ==> MOD (DIV (BXOR x y) (pow2 k)) 2 =
  xor_bit (MOD (DIV x (pow2 k)) 2) (MOD (DIV y (pow2 k)) 2)
proof intro; unfold [BXOR_def]; apply digit_bitw { apply xor_bit2 } { assumption } qed

theorem digit_displace: !n k x. DIV x (pow2 (n + k)) = DIV (DIV x (pow2 n)) (pow2 k)
proof
  apply num_induct
  { intro; have z "0 + k = k" { arith }; have one "DIV x 1 = x" { arith }; rewrite [z, pow2_zero, one] }
  { intro; have s "SUC n + k = SUC (n + k)" { arith }; rewrite [s, digit_suc]; apply h1 }
qed

theorem digit_modulo: !n k x. k < n ==>
  MOD (DIV (MOD x (pow2 n)) (pow2 k)) 2 = MOD (DIV x (pow2 k)) 2
proof
  apply num_induct
  { intro; arith }
  { intro
    note p pow2_pos "n"
    have d "MOD x (pow2 (SUC n)) = MOD x 2 + 2 * MOD (DIV x 2) (pow2 n)" { rewrite [pow2_suc]; apply mod_double; assumption }
    have two "0 < 2" { arith }
    note lo div_mod "x" "2"
    cases "k = 0"
    { have z "k = 0" { assumption }; rewrite [z, digit_zero, d]; arith }
    { have pos "1 <= k" { arith }
      note km diff_spec "k" "1"
      obtain "?j. k = SUC j" { exists "DIFF k 1"; rewrite [arith_suc_add]; arith }
      have kj "k = SUC j" { assumption }
      have half "DIV (MOD x (pow2 (SUC n))) 2 = MOD (DIV x 2) (pow2 n)" { rewrite [d]; arith }
      rewrite [kj, digit_suc, half]; apply h1; arith } }
qed

theorem digit_block: !x lo n k. lo <= k ==> k < lo + n ==>
  MOD (DIV x (pow2 k)) 2 = MOD (DIV (MOD (DIV x (pow2 lo)) (pow2 n)) (pow2 (DIFF k lo))) 2
proof
  intro
  note off arith_diff_ge "k" "lo"
  have step "DIV x (pow2 k) = DIV (DIV x (pow2 lo)) (pow2 (DIFF k lo))"
  { have e "lo + DIFF k lo = k" { arith }; note d digit_displace "lo" "DIFF k lo" "x"; unfold_at d [e]; assumption }
  rewrite [step]
  have t "MOD (DIV (MOD (DIV x (pow2 lo)) (pow2 n)) (pow2 (DIFF k lo))) 2 = MOD (DIV (DIV x (pow2 lo)) (pow2 (DIFF k lo))) 2" { apply digit_modulo; arith }
  rewrite [t]
qed

theorem digit_zeros: !x lo n k. lo <= k ==> k < lo + n ==> MOD (DIV x (pow2 lo)) (pow2 n) = 0 ==> MOD (DIV x (pow2 k)) 2 = 0
proof
  intro
  have e "MOD (DIV x (pow2 k)) 2 = MOD (DIV (MOD (DIV x (pow2 lo)) (pow2 n)) (pow2 (DIFF k lo))) 2" { apply digit_block >> assumption }
  rewrite [e, h3, digit_nil]
qed

theorem digit_ones: !x lo n k. lo <= k ==> k < lo + n ==> MOD (DIV x (pow2 lo)) (pow2 n) = DIFF (pow2 n) 1 ==> MOD (DIV x (pow2 k)) 2 = 1
proof
  intro
  have e "MOD (DIV x (pow2 k)) 2 = MOD (DIV (MOD (DIV x (pow2 lo)) (pow2 n)) (pow2 (DIFF k lo))) 2" { apply digit_block >> assumption }
  note off arith_diff_ge "k" "lo"
  rewrite [e, h3]; apply digit_prefix; arith
qed

theorem digit_mask: !n m c x. n <= 64 ==> pow2 n = m ==> DIFF m 1 = c ==> MOD x m = BAND x c
proof
  intro
  have v "BAND x (DIFF (pow2 n) 1) = MOD x (pow2 n)" { apply band_mask; assumption }
  unfold_at v [h2, h3]; arith
qed

theorem branch_apply: !op (c:bool) (x:num) y z a b d e p q.
  x = (if c then a else b) ==> y = (if c then d else e) ==> z = (if c then p else q) ==>
  op a d = p ==> op b e = q ==> op x y = z
proof intro; rewrite [h1,h2,h3]; cases "c" >> simp qed

theorem branch_bit: !n. n < 2 ==> n = (if n = 0 then 0 else 1)
proof intro; cases "n = 0" { simp } { have one "n = 1" { arith }; rewrite [one]; simp } qed

theorem branch_same: !c (n:num). n = (if c then n else n)
proof intro; cases "c" >> simp qed
