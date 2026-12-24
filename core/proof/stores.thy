define put (h:num -> num) a v = UPDATE h a v;

theorem store_form: !t n m R W (r:num -> num) z c p (h:num -> num) nf vf.
  go (Strb t n m) R W r z c p h nf vf =
    (if W (WADD (r n) (r m))
     then Mach r z c (WADD p 4) (put h (WADD (r n) (r m)) (MOD (r t) 256)) nf vf
     else Mach r z c p h nf vf)
proof intro; rewrite [go_def, put_def] qed

theorem live_put: !allowed h m i v.
  live allowed h m ==> allowed i ==> v < 256 ==> live allowed h (put m i v)
proof intro; rewrite [put_def]; apply live_store >> assumption qed

theorem put_put_same: !p h i j v. i = j ==> put h (p + i) v (p + j) = v
proof intro; rewrite [put_def, UPDATE_def, h1, reflexive, select_yes] qed

theorem put_put_else: !p h i j v. ~(i = j) ==> put h (p + i) v (p + j) = h (p + j)
proof
  intro; have away "~(p + j = p + i)" { intro; have no "i = j" { arith }; absurd }
  rewrite [put_def, UPDATE_def, away, select_no]
qed

theorem put_put_below: !p h i j v. j + 1 <= i ==> put h (p + i) v (p + j) = h (p + j)
proof intro; apply put_put_else; arith qed
theorem put_put_above: !p h i j v. i + 1 <= j ==> put h (p + i) v (p + j) = h (p + j)
proof intro; apply put_put_else; arith qed

theorem put_put_left: !p n q m h i j v.
  separate p n q m ==> i + 1 <= n ==> j + 1 <= m ==> put h (p + i) v (q + j) = h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "1" "q + j" "1"
  have sides "p + i + 1 <= q + j \/ q + j + 1 <= p + i" { apply gap >> { assumption | arith } }
  have away "~(q + j = p + i)" { cases sides >> arith }
  rewrite [put_def, UPDATE_def, away, select_no]
qed
theorem put_put_right: !p n q m h i j v.
  separate q m p n ==> i + 1 <= n ==> j + 1 <= m ==> put h (p + i) v (q + j) = h (q + j)
proof
  intro; apply put_put_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption }
qed

theorem put_load_below: !p h i j v k. j + k <= i ==> load k (put h (p + i) v) (p + j) = load k h (p + j)
proof intro; rewrite [put_def]; apply packed_point; left; arith qed
theorem put_load_above: !p h i j v k. i + 1 <= j ==> load k (put h (p + i) v) (p + j) = load k h (p + j)
proof intro; rewrite [put_def]; apply packed_point; right; arith qed
theorem put_load_left: !p n q m h i j v k.
  separate p n q m ==> i + 1 <= n ==> j + k <= m ==> 0 < k ==>
  load k (put h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "1" "q + j" "k"
  have sides "p + i + 1 <= q + j \/ q + j + k <= p + i" { apply gap >> { assumption | arith } }
  rewrite [put_def]; apply packed_point; cases sides { right; arith } { left; arith }
qed
theorem put_load_right: !p n q m h i j v k.
  separate q m p n ==> i + 1 <= n ==> j + k <= m ==> 0 < k ==>
  load k (put h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; apply put_load_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption }
qed

theorem store_load_same: !p h i j v k. i = j ==> v < octet_limit k ==> load k (store k h (p + i) v) (p + j) = v
proof intro; rewrite [h1]; apply packed_roundtrip; assumption qed
theorem store_load_below: !p h i j v n k. j + k <= i ==> load k (store n h (p + i) v) (p + j) = load k h (p + j)
proof intro; apply packed_disjoint; left; arith qed
theorem store_load_above: !p h i j v n k. i + n <= j ==> load k (store n h (p + i) v) (p + j) = load k h (p + j)
proof intro; apply packed_disjoint; right; arith qed
theorem store_load_left: !p n q m h i j v s k.
  separate p n q m ==> i + s <= n ==> j + k <= m ==> 0 < s ==> 0 < k ==>
  load k (store s h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "s" "q + j" "k"
  have sides "p + i + s <= q + j \/ q + j + k <= p + i" { apply gap >> { assumption | arith } }
  apply packed_disjoint; cases sides { right; arith } { left; arith }
qed
theorem store_load_right: !p n q m h i j v s k.
  separate q m p n ==> i + s <= n ==> j + k <= m ==> 0 < s ==> 0 < k ==>
  load k (store s h (p + i) v) (q + j) = load k h (q + j)
proof
  intro; apply store_load_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption } { assumption }
qed

theorem store_put_below: !p h i j v n. j + 1 <= i ==> store n h (p + i) v (p + j) = h (p + j)
proof intro; apply store_outside; left; arith qed
theorem store_put_above: !p h i j v n. i + n <= j ==> store n h (p + i) v (p + j) = h (p + j)
proof intro; apply store_outside; right; arith qed
theorem store_put_left: !p n q m h i j v s.
  separate p n q m ==> i + s <= n ==> j + 1 <= m ==> 0 < s ==>
  store s h (p + i) v (q + j) = h (q + j)
proof
  intro; note gap separate_ranges "p" "n" "q" "m" "p + i" "s" "q + j" "1"
  have sides "p + i + s <= q + j \/ q + j + 1 <= p + i" { apply gap >> { assumption | arith } }
  apply store_outside; cases sides { right; arith } { left; arith }
qed
theorem store_put_right: !p n q m h i j v s.
  separate q m p n ==> i + s <= n ==> j + 1 <= m ==> 0 < s ==>
  store s h (p + i) v (q + j) = h (q + j)
proof
  intro; apply store_put_left "p" "n" "q" "m" { apply separate_reverse; assumption } { assumption } { assumption } { assumption }
qed

theorem load_match: !n m w a b.
  (!j. j < n ==> m (a + j) = w (b + j)) ==> load n m a = load n w b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "m a = w b" { have raw "m (a + 0) = w (b + 0)" { apply h2; arith }; unfold_at raw [add_zero]; assumption }
    have rest "load n m (a + 1) = load n w (b + 1)"
    { apply h1; intro
      have step "m (a + (j + 1)) = w (b + (j + 1))" { apply h2; arith }
      have left "a + 1 + j = a + (j + 1)" { arith }
      have right "b + 1 + j = b + (j + 1)" { arith }
      rewrite [left, right]; assumption }
    rewrite [first, rest] }
qed

theorem count_up: !P. P 0 ==> (!n. P n ==> P (n + 1)) ==> !n. P n
proof
  intro1; intro1; intro1; apply num_induct { assumption }
  { intro; have next "SUC n = n + 1" { arith }; rewrite [next]; apply h2; assumption }
qed

theorem strong_up: !P. P 0 ==> (!n. (!m. m <= n ==> P m) ==> P (n + 1)) ==> !n. P n
proof
  intro1; intro1; intro1
  have all "!n m. m <= n ==> P m"
  { apply num_induct
    { intro; have none "m = 0" { arith }; rewrite [none]; assumption }
    { intro; cases "m <= n" { apply h3; assumption }
      { have next "m = n + 1" { arith }; rewrite [next]; apply h2; intro; apply h3; assumption } } }
  intro; apply all "n"; arith
qed

theorem octet_some: !n. 0 < octet_limit n
proof apply num_induct { rewrite [octet_limit_def]; arith } { intro; rewrite [octet_limit_def]; arith } qed

theorem store_byte: !d w h a v. d < w ==> store w h a v (a + d) = MOD (DIV v (octet_limit d)) 256
proof
  apply num_induct
  { intro; have more "?k. w = SUC k" { exists "DIFF w 1"; rewrite [arith_suc_add]; diffs; arith }
    cases more; have at "w = SUC k" { assumption }
    rewrite [at, store_def, octet_limit_def, add_zero]
    have low "store k (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a"
    { have raw "store k (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 0) = UPDATE h a (MOD v 256) (a + 0)" { apply store_put_below; arith }; unfold_at raw [add_zero]; assumption }
    have own "UPDATE h a (MOD v 256) a = MOD v 256" { rewrite [UPDATE_def, reflexive, select_yes] }
    have one "DIV v 1 = v" { arith }
    rewrite [low, own, one] }
  { intro; unfold_at h2 [arith_suc_add]; have more "?k. w = SUC k" { exists "DIFF w 1"; rewrite [arith_suc_add]; diffs; arith }
    cases more; have at "w = SUC k" { assumption }
    have far "a + SUC n = (a + 1) + n" { rewrite [arith_suc_add]; arith }
    rewrite [at, store_def, octet_limit_def, far]
    have two "0 < octet_limit n" { apply octet_some }
    have cut "DIV v (256 * octet_limit n) = DIV (DIV v 256) (octet_limit n)" { have raw "DIV (DIV v 256) (octet_limit n) = DIV v (256 * octet_limit n)" { apply table_divide >> { assumption | arith } }; rewrite [raw] }
    rewrite [cut]; apply h1; arith }
qed

theorem octet_values: octet_limit 0 = 1 /\ octet_limit 1 = 256 /\ octet_limit 2 = 65536 /\ octet_limit 3 = 16777216 /\ octet_limit 4 = 4294967296 /\ octet_limit 5 = 1099511627776 /\ octet_limit 6 = 281474976710656 /\ octet_limit 7 = 72057594037927936
proof
  have step "!n m. n = SUC m ==> octet_limit n = 256 * octet_limit m" { intro; rewrite [h1, octet_limit_def] }
  have a0 "octet_limit 0 = 1" { rewrite [octet_limit_def] }
  have a1 "octet_limit 1 = 256" { have raw "octet_limit 1 = 256 * octet_limit 0" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a0]; arith }
  have a2 "octet_limit 2 = 65536" { have raw "octet_limit 2 = 256 * octet_limit 1" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a1]; arith }
  have a3 "octet_limit 3 = 16777216" { have raw "octet_limit 3 = 256 * octet_limit 2" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a2]; arith }
  have a4 "octet_limit 4 = 4294967296" { have raw "octet_limit 4 = 256 * octet_limit 3" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a3]; arith }
  have a5 "octet_limit 5 = 1099511627776" { have raw "octet_limit 5 = 256 * octet_limit 4" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a4]; arith }
  have a6 "octet_limit 6 = 281474976710656" { have raw "octet_limit 6 = 256 * octet_limit 5" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a5]; arith }
  have a7 "octet_limit 7 = 72057594037927936" { have raw "octet_limit 7 = 256 * octet_limit 6" { apply step; rewrite [arith_suc_add]; arith }; unfold_at raw [a6]; arith }
  conjs >> assumption
qed

theorem or_fits: !k a b c. pow2 k = c ==> a < c ==> b < c ==> BOR a b < c
proof
  intro
  have rule "(!x y. x < 2 /\ y < 2 ==> or_bit x y < 2) /\ or_bit 0 0 = 0" { split { intro; apply or_bit2 >> assumption } { simp [or_bit_def] } }
  have fits "bitw or_bit 64 a b < pow2 k" { apply bitw_below >> { assumption | { rewrite [h1]; assumption } | { intro; apply or_bit2 >> assumption } | simp [or_bit_def] } }
  unfold_at fits [h1]; unfold [BOR_def]; assumption
qed

theorem xor_fits: !k a b c. pow2 k = c ==> a < c ==> b < c ==> BXOR a b < c
proof
  intro
  have rule "(!x y. x < 2 /\ y < 2 ==> xor_bit x y < 2) /\ xor_bit 0 0 = 0" { split { intro; apply xor_bit2 >> assumption } { simp [xor_bit_def] } }
  have fits "bitw xor_bit 64 a b < pow2 k" { apply bitw_below >> { assumption | { rewrite [h1]; assumption } | { intro; apply xor_bit2 >> assumption } | simp [xor_bit_def] } }
  unfold_at fits [h1]; unfold [BXOR_def]; assumption
qed

theorem store_part: !p h i j v n d q. i + d = j ==> d < n ==> octet_limit d = q ==>
  store n h (p + i) v (p + j) = MOD (DIV v q) 256
proof
  intro; have far "p + j = (p + i) + d" { arith }
  rewrite [far]; have raw "store n h (p + i) v ((p + i) + d) = MOD (DIV v (octet_limit d)) 256" { apply store_byte; assumption }
  unfold_at raw [h3]; assumption
qed

theorem two_stores: !t u b off. t < 31 ==> u < 31 ==> b < 31 ==>
  !R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldp 2 0 t u b 0 off) R W r z c p h nf vf =
  (if WADD (r b) off + 16 <= WORD /\ (!j. j < 16 ==> W (WADD (r b) off + j))
   then Mach r z c (WADD p 4) (store 8 (store 8 h (WADD (r b) off) (MOD (r t) WORD)) (WADD (r b) off + 8) (MOD (r u) WORD)) nf vf
   else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have un "~(u = 31)" { arith }
  have bn "~(b = 31)" { arith }
  rewrite [ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aget_def, alim_def, tn, un, bn]
qed

theorem two_loads: !t u b off. t < 31 ==> u < 31 ==> b < 31 ==>
  !R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldp 2 1 t u b 0 off) R W r z c p h nf vf =
  (if WADD (r b) off + 16 <= WORD /\ (!j. j < 16 ==> R (WADD (r b) off + j))
   then Mach (UPDATE (UPDATE r t (MOD (load 8 h (WADD (r b) off)) WORD)) u (MOD (load 8 h (WADD (r b) off + 8)) WORD)) z c (WADD p 4) h nf vf
   else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have un "~(u = 31)" { arith }
  have bn "~(b = 31)" { arith }
  rewrite [ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aput_def, aldv_def, alim_def, tn, un, bn]
qed

theorem chosen_first: !o d n m c R W (r:num -> num) z k p h nf vf.
  aholds c z k nf vf ==> ~(d = 31) ==> ~(n = 31) ==>
  ago (Csel 1 0 o d n m c) R W r z k p h nf vf = Mach (UPDATE r d (MOD (r n) WORD)) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem chosen_first_zero: !o d n m c R W (r:num -> num) z k p h nf vf.
  aholds c z k nf vf ==> ~(d = 31) ==> n = 31 ==>
  ago (Csel 1 0 o d n m c) R W r z k p h nf vf = Mach (UPDATE r d 0) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem chosen_second: !d n m c R W (r:num -> num) z k p h nf vf.
  ~(aholds c z k nf vf) ==> ~(d = 31) ==> ~(m = 31) ==>
  ago (Csel 1 0 0 d n m c) R W r z k p h nf vf = Mach (UPDATE r d (MOD (r m) WORD)) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem chosen_second_zero: !d n m c R W (r:num -> num) z k p h nf vf.
  ~(aholds c z k nf vf) ==> ~(d = 31) ==> m = 31 ==>
  ago (Csel 1 0 0 d n m c) R W r z k p h nf vf = Mach (UPDATE r d 0) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem chosen_next: !d n m c R W (r:num -> num) z k p h nf vf.
  ~(aholds c z k nf vf) ==> ~(d = 31) ==> ~(m = 31) ==>
  ago (Csel 1 0 1 d n m c) R W r z k p h nf vf = Mach (UPDATE r d (MOD (MOD (r m) WORD + 1) WORD)) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem chosen_next_zero: !d n m c R W (r:num -> num) z k p h nf vf.
  ~(aholds c z k nf vf) ==> ~(d = 31) ==> m = 31 ==>
  ago (Csel 1 0 1 d n m c) R W r z k p h nf vf = Mach (UPDATE r d 1) z k (WADD p 4) h nf vf
proof
  intro
  have twice "!x. MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { intro; arith }
  simp [ago_def, aget_def, aput_def, acs_def, alim_def, WORD_def, twice]
qed

theorem high_fits: !x y. y < WORD ==> DIV (x * y) WORD * WORD <= x * WORD
proof
  intro
  have over "0 < WORD" { unfold [WORD_def]; arith }
  have near "DIV (x * y) WORD * WORD <= x * y" { apply div_mul_le; assumption }
  have far "x * y <= x * WORD" { apply arith_le_mul; arith }
  arith
qed

theorem high_halves: !v. DIV (DIV v 4294967296) 4294967296 = DIV v WORD
proof
  intro
  have square "4294967296 * 4294967296 = 18446744073709551616" { simp }
  note t table_divide "v" "4294967296" "4294967296"
  have twice "DIV (DIV v 4294967296) 4294967296 = DIV v (4294967296 * 4294967296)" { apply t { simp } { simp } }
  rewrite [twice, square, WORD_def]
qed

theorem high_left: !x y. y < WORD ==> DIV (DIV (x * y) 4294967296) 4294967296 <= x
proof
  intro
  have fits "DIV (x * y) WORD * WORD <= x * WORD" { apply high_fits; assumption }
  rewrite [high_halves]
  unfold_at fits [WORD_def]; unfold [WORD_def]; arith
qed

theorem high_right: !x y. x < WORD ==> DIV (DIV (x * y) 4294967296) 4294967296 <= y
proof
  intro
  have turn "x * y = y * x" { apply arith_mult_comm }
  rewrite [turn]; apply high_left; assumption
qed

theorem high_most: !x y. x < WORD ==> y < WORD ==> DIV (DIV (x * y) 4294967296) 4294967296 <= 18446744073709551614
proof
  intro
  have below "DIV (DIV (x * y) 4294967296) 4294967296 <= x" { apply high_left; assumption }
  unfold_at h1 [WORD_def]; unfold_at h2 [WORD_def]
  have near "DIV (x * y) 18446744073709551616 * 18446744073709551616 <= x * y" { apply div_mul_le; arith }
  note split arith_mult_add "x" "y" "1"
  have wide "x * (y + 1) <= x * 18446744073709551616" { apply arith_le_mul; arith }
  have far "x * y + x <= x * 18446744073709551616" { arith }
  note half high_halves "x * y"
  have whole "DIV (DIV (x * y) 4294967296) 4294967296 = DIV (x * y) 18446744073709551616" { rewrite [half, WORD_def] }
  have less "DIV (x * y) 18446744073709551616 < x \/ x <= 0" { arith }
  cases less
  { arith }
  { arith }
qed

theorem high_word: !x y. x < WORD ==> y < WORD ==>
  MOD (adp3 1 6 0 (MOD 0 WORD) (MOD x WORD) (MOD y WORD)) WORD = DIV (DIV (x * y) 4294967296) 4294967296
proof
  intro
  have first "MOD x WORD = x" { apply within_word; assumption }
  have second "MOD y WORD = y" { apply within_word; assumption }
  have below "DIV (DIV (x * y) 4294967296) 4294967296 <= x" { apply high_left; assumption }
  have whole "adp3 1 6 0 (MOD 0 WORD) (MOD x WORD) (MOD y WORD) = DIV (DIV (x * y) 4294967296) 4294967296" { rewrite [first, second, high_halves]; simp [adp3_def] }
  rewrite [whole]; apply within_word; arith
qed

theorem spin_scale: !y c e. 0 < c ==> 0 < e ==> MOD (y * c) (c * e) = c * MOD y e
proof
  intro
  note parts div_mod "y" "e"
  have below "MOD y e < e" { arith }
  have whole "y = e * DIV y e + MOD y e" { arith }
  apply arith_mod "y * c" "c * e" "DIV y e" "c * MOD y e"
  { have spread "c * (e * DIV y e + MOD y e) = c * (e * DIV y e) + c * MOD y e" { apply arith_mult_add }
    have s1 "DIV y e * (c * e) = (DIV y e * c) * e" { apply arith_mult_assoc }
    have s2 "DIV y e * c = c * DIV y e" { apply arith_mult_comm }
    have s3 "c * (DIV y e * e) = (c * DIV y e) * e" { apply arith_mult_assoc }
    have s4 "DIV y e * e = e * DIV y e" { apply arith_mult_comm }
    have s5 "(c * DIV y e) * e = c * (DIV y e * e)" { rewrite [s3] }
    have turn "DIV y e * (c * e) = c * (e * DIV y e)" { rewrite [s1, s2, s5, s4] }
    have flip "e * DIV y e + MOD y e = y" { arith }
    have back "c * (e * DIV y e + MOD y e) = c * y" { rewrite [flip] }
    note last arith_mult_comm "y" "c"
    arith }
  { have more "c * (MOD y e + 1) <= c * e" { apply arith_le_mul; arith }
    have spread "c * (MOD y e + 1) = c * MOD y e + c * 1" { apply arith_mult_add }
    arith }
qed

theorem spin_below: !y c e. 0 < c ==> 0 < e ==> y < c * e ==> MOD (y * c) (c * e) + DIV y e < c * e
proof
  intro
  note parts div_mod "y" "e"
  have below "MOD y e < e" { arith }
  have whole "y = e * DIV y e + MOD y e" { arith }
  have scaled "MOD (y * c) (c * e) = c * MOD y e" { apply spin_scale >> assumption }
  have more "c * (MOD y e + 1) <= c * e" { apply arith_le_mul; arith }
  have spread "c * (MOD y e + 1) = c * MOD y e + c * 1" { apply arith_mult_add }
  have few "DIV y e < c"
  { have side "DIV y e < c \/ c <= DIV y e" { arith }
    cases side
    { assumption }
    { have big "e * c <= e * DIV y e" { apply arith_le_mul; assumption }
      note turn arith_mult_comm "c" "e"
      arith } }
  rewrite [scaled]; arith
qed

theorem spin_most: !x c e. 0 < c ==> 0 < e ==> c * e = 4294967296 ==>
  MOD (MOD x 4294967296 * c) 4294967296 + DIV (MOD x 4294967296) e <= 4294967295
proof
  intro
  have small "MOD x 4294967296 < 4294967296" { use div_mod "x" "4294967296" { arith }; assumption }
  have near "MOD (MOD x 4294967296 * c) (c * e) + DIV (MOD x 4294967296) e < c * e" { apply spin_below { assumption } { assumption } { rewrite [h3]; assumption } }
  unfold_at near [h3]; arith
qed

theorem spin_word: !x c e k. pow2 (DIFF 32 k) = c ==> pow2 k = e ==> 0 < c ==> 0 < e ==> c * e = 4294967296 ==>
  MOD (aextr 0 (MOD x 4294967296) (MOD x 4294967296) k) 4294967296 =
  MOD (MOD x 4294967296 * c) 4294967296 + DIV (MOD x 4294967296) e
proof
  intro
  have most "MOD (MOD x 4294967296 * c) 4294967296 + DIV (MOD x 4294967296) e <= 4294967295" { apply spin_most >> assumption }
  have whole "aextr 0 (MOD x 4294967296) (MOD x 4294967296) k = MOD (MOD x 4294967296 * c) 4294967296 + DIV (MOD x 4294967296) e" { simp [aextr_def, abits_def, alim_def, h1, h2] }
  rewrite [whole]; arith
qed
