define fan f = f 0 + 256 * (f 1 + 256 * (f 2 + 256 * (f 3 + 256 * (f 4 + 256 * (f 5 + 256 * (f 6 + 256 * f 7))))));

theorem below_eight: !j. j < 8 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7
proof intro; arith qed

theorem fan_zero: !f. fan f = 0 ==> !j. j < 8 ==> f j = 0
proof
  intro; unfold_at h1 [fan_def]
  have each "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { apply below_eight; assumption }
  cases each >> { rewrite [h3]; arith }
qed

theorem load_more: !m n h a b c. n = SUC m ==> b = a + 1 ==> load m h b = c ==> load n h a = h a + 256 * c
proof intro; rewrite [h1, load_def]; have t "a + 1 = b" { arith }; rewrite [t, h3] qed

theorem fan_load: !h a. load 8 h a = fan (\j. h (a + j))
proof
  intro; unfold [fan_def]
  have zero "h (a + 0) = h a" { rewrite [add_zero] }
  have last "load 0 h (a + 8) = 0" { rewrite [load_def] }
  have s7 "load 1 h (a + 7) = h (a + 7) + 256 * 0" { apply load_more "0" "1" "h" "a + 7" "a + 8" "0" >> { simp | arith | assumption } }
  have s6 "load 2 h (a + 6) = h (a + 6) + 256 * (h (a + 7) + 256 * 0)" { apply load_more "1" "2" "h" "a + 6" "a + 7" >> { assumption | simp | arith } }
  have s5 "load 3 h (a + 5) = h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0))" { apply load_more "2" "3" "h" "a + 5" "a + 6" >> { assumption | simp | arith } }
  have s4 "load 4 h (a + 4) = h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0)))" { apply load_more "3" "4" "h" "a + 4" "a + 5" >> { assumption | simp | arith } }
  have s3 "load 5 h (a + 3) = h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0))))" { apply load_more "4" "5" "h" "a + 3" "a + 4" >> { assumption | simp | arith } }
  have s2 "load 6 h (a + 2) = h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0)))))" { apply load_more "5" "6" "h" "a + 2" "a + 3" >> { assumption | simp | arith } }
  have s1 "load 7 h (a + 1) = h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0))))))" { apply load_more "6" "7" "h" "a + 1" "a + 2" >> { assumption | simp | arith } }
  have s0 "load 8 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7) + 256 * 0)))))))" { apply load_more "7" "8" "h" "a" "a + 1" >> { assumption | simp | arith } }
  rewrite [s0, zero]; arith
qed

theorem bitw_lane: !n f m a c b d. a < pow2 n ==> c < pow2 n ==>
  bitw f (n + m) (a + pow2 n * b) (c + pow2 n * d) = bitw f n a c + pow2 n * bitw f m b d
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; unfold_at h2 [pow2_zero]
    have a0 "a = 0" { arith }
    have c0 "c = 0" { arith }
    have e1 "0 + m = m" { arith }
    have e2 "0 + 1 * b = b" { arith }
    have e3 "0 + 1 * d = d" { arith }
    rewrite [a0, c0, pow2_zero, e1, e2, e3, bitw_zero]; arith }
  { intro
    unfold_at h2 [pow2_suc]; unfold_at h3 [pow2_suc]
    have two "0 < 2" { arith }
    note da div_mod "a" "2"
    note dc div_mod "c" "2"
    have wa "a + 2 * pow2 n * b = 2 * (DIV a 2 + pow2 n * b) + MOD a 2" { note t arith_mult_assoc "2" "pow2 n" "b"; arith }
    have wc "c + 2 * pow2 n * d = 2 * (DIV c 2 + pow2 n * d) + MOD c 2" { note t arith_mult_assoc "2" "pow2 n" "d"; arith }
    have ha "DIV (a + 2 * pow2 n * b) 2 = DIV a 2 + pow2 n * b" { apply arith_div "a + 2 * pow2 n * b" "2" "DIV a 2 + pow2 n * b" "MOD a 2" >> arith }
    have hc "DIV (c + 2 * pow2 n * d) 2 = DIV c 2 + pow2 n * d" { apply arith_div "c + 2 * pow2 n * d" "2" "DIV c 2 + pow2 n * d" "MOD c 2" >> arith }
    have ma "MOD (a + 2 * pow2 n * b) 2 = MOD a 2" { apply arith_mod "a + 2 * pow2 n * b" "2" "DIV a 2 + pow2 n * b" "MOD a 2" >> arith }
    have mc "MOD (c + 2 * pow2 n * d) 2 = MOD c 2" { apply arith_mod "c + 2 * pow2 n * d" "2" "DIV c 2 + pow2 n * d" "MOD c 2" >> arith }
    have la "DIV a 2 < pow2 n" { arith }
    have lc "DIV c 2 < pow2 n" { arith }
    have rest "bitw f (n + m) (DIV a 2 + pow2 n * b) (DIV c 2 + pow2 n * d) = bitw f n (DIV a 2) (DIV c 2) + pow2 n * bitw f m b d" { apply h1 >> assumption }
    have next "SUC n + m = SUC (n + m)" { rewrite [arith_suc_add]; arith }
    note t arith_mult_assoc "2" "pow2 n" "bitw f m b d"
    rewrite [next, bitw_suc, bitw_suc, pow2_suc, ha, hc, ma, mc, rest]; arith }
qed

theorem bitw_none: !f n. f 0 0 = 0 ==> bitw f n 0 0 = 0
proof
  intro1; apply num_induct
  { intro; rewrite [bitw_zero] }
  { intro
    have q "DIV 0 2 = 0" { simp }
    have m "MOD 0 2 = 0" { simp }
    have rest "bitw f n 0 0 = 0" { apply h1; assumption }
    rewrite [bitw_suc, q, m, rest, h2]; arith }
qed

theorem lane_step: !f n m a c b d. f 0 0 = 0 ==> n = 8 + m ==> a < 256 ==> c < 256 ==>
  bitw f n (a + 256 * b) (c + 256 * d) = bitw f 64 a c + 256 * bitw f m b d
proof
  intro
  have size "pow2 8 = 256" { simp [pow2_num] }
  have la "a < pow2 8" { rewrite [size]; assumption }
  have lc "c < pow2 8" { rewrite [size]; assumption }
  have one "bitw f (8 + m) (a + pow2 8 * b) (c + pow2 8 * d) = bitw f 8 a c + pow2 8 * bitw f m b d" { apply bitw_lane >> assumption }
  have two "bitw f (8 + 56) (a + pow2 8 * 0) (c + pow2 8 * 0) = bitw f 8 a c + pow2 8 * bitw f 56 0 0" { apply bitw_lane >> assumption }
  have none "bitw f 56 0 0 = 0" { apply bitw_none; assumption }
  have whole "8 + 56 = 64" { simp }
  have pa "a + 256 * 0 = a" { arith }
  have pc "c + 256 * 0 = c" { arith }
  unfold_at one [size]; unfold_at two [size, none, whole, pa, pc]
  rewrite [h2, h5]; have flat "bitw f 64 a c = bitw f 8 a c" { have fa "a + 0 = a" { arith }; have fc "c + 0 = c" { arith }; unfold_at h6 [fa, fc]; arith }; rewrite [flat]
qed

theorem pad_arguments: !(g:num -> num -> num) a c. g (a + 256 * 0) (c + 256 * 0) = g a c
proof intro; have fa "a + 256 * 0 = a" { arith }; have fc "c + 256 * 0 = c" { arith }; rewrite [fa, fc, add_zero] qed

theorem lane_last: !f a c. f 0 0 = 0 ==> a < 256 ==> c < 256 ==> bitw f 8 a c = bitw f 64 a c
proof
  intro
  have e "8 = 8 + 0" { simp }
  have go "bitw f 8 (a + 256 * 0) (c + 256 * 0) = bitw f 64 a c + 256 * bitw f 0 0 0" { apply lane_step >> assumption }
  have fa "a + 256 * 0 = a" { arith }
  have fc "c + 256 * 0 = c" { arith }
  have fz "bitw f 64 a c + 256 * bitw f 0 0 0 = bitw f 64 a c" { rewrite [bitw_zero]; arith }
  have same "bitw f 8 (a + 256 * 0) (c + 256 * 0) = bitw f 8 a c" { apply pad_arguments "bitw f 8" "a" "c" }
  arith
qed

theorem fan_bitw: !f x y. f 0 0 = 0 ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==>
  bitw f 64 (fan x) (fan y) = fan (\j. bitw f 64 (x j) (y j))
proof
  intro; unfold [fan_def]
  have l0 "0 < 8" { simp }; have l1 "1 < 8" { simp }; have l2 "2 < 8" { simp }; have l3 "3 < 8" { simp }
  have l4 "4 < 8" { simp }; have l5 "5 < 8" { simp }; have l6 "6 < 8" { simp }; have l7 "7 < 8" { simp }
  note x0 h2 "0"; note x1 h2 "1"; note x2 h2 "2"; note x3 h2 "3"; note x4 h2 "4"; note x5 h2 "5"; note x6 h2 "6"; note x7 h2 "7"
  note y0 h3 "0"; note y1 h3 "1"; note y2 h3 "2"; note y3 h3 "3"; note y4 h3 "4"; note y5 h3 "5"; note y6 h3 "6"; note y7 h3 "7"
  have s7 "bitw f 8 (x 7) (y 7) = bitw f 64 (x 7) (y 7)"
  { apply lane_last >> assumption }
  have s6 "bitw f 16 (x 6 + 256 * (x 7)) (y 6 + 256 * (y 7)) = bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7))"
  { have e "16 = 8 + 8" { simp }; have go "bitw f 16 (x 6 + 256 * (x 7)) (y 6 + 256 * (y 7)) = bitw f 64 (x 6) (y 6) + 256 * bitw f 8 (x 7) (y 7)" { apply lane_step >> assumption }; rewrite [go, s7] }
  have s5 "bitw f 24 (x 5 + 256 * (x 6 + 256 * (x 7))) (y 5 + 256 * (y 6 + 256 * (y 7))) = bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7)))"
  { have e "24 = 8 + 16" { simp }; have go "bitw f 24 (x 5 + 256 * (x 6 + 256 * (x 7))) (y 5 + 256 * (y 6 + 256 * (y 7))) = bitw f 64 (x 5) (y 5) + 256 * bitw f 16 (x 6 + 256 * (x 7)) (y 6 + 256 * (y 7))" { apply lane_step >> assumption }; rewrite [go, s6] }
  have s4 "bitw f 32 (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))) (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))) = bitw f 64 (x 4) (y 4) + 256 * (bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7))))"
  { have e "32 = 8 + 24" { simp }; have go "bitw f 32 (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))) (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))) = bitw f 64 (x 4) (y 4) + 256 * bitw f 24 (x 5 + 256 * (x 6 + 256 * (x 7))) (y 5 + 256 * (y 6 + 256 * (y 7)))" { apply lane_step >> assumption }; rewrite [go, s5] }
  have s3 "bitw f 40 (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))) (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))) = bitw f 64 (x 3) (y 3) + 256 * (bitw f 64 (x 4) (y 4) + 256 * (bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7)))))"
  { have e "40 = 8 + 32" { simp }; have go "bitw f 40 (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))) (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))) = bitw f 64 (x 3) (y 3) + 256 * bitw f 32 (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))) (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))" { apply lane_step >> assumption }; rewrite [go, s4] }
  have s2 "bitw f 48 (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))) (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))) = bitw f 64 (x 2) (y 2) + 256 * (bitw f 64 (x 3) (y 3) + 256 * (bitw f 64 (x 4) (y 4) + 256 * (bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7))))))"
  { have e "48 = 8 + 40" { simp }; have go "bitw f 48 (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))) (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))) = bitw f 64 (x 2) (y 2) + 256 * bitw f 40 (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))) (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))" { apply lane_step >> assumption }; rewrite [go, s3] }
  have s1 "bitw f 56 (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))))) (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))))) = bitw f 64 (x 1) (y 1) + 256 * (bitw f 64 (x 2) (y 2) + 256 * (bitw f 64 (x 3) (y 3) + 256 * (bitw f 64 (x 4) (y 4) + 256 * (bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7)))))))"
  { have e "56 = 8 + 48" { simp }; have go "bitw f 56 (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))))) (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))))) = bitw f 64 (x 1) (y 1) + 256 * bitw f 48 (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))) (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))))" { apply lane_step >> assumption }; rewrite [go, s2] }
  have s0 "bitw f 64 (x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))) (y 0 + 256 * (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))))) = bitw f 64 (x 0) (y 0) + 256 * (bitw f 64 (x 1) (y 1) + 256 * (bitw f 64 (x 2) (y 2) + 256 * (bitw f 64 (x 3) (y 3) + 256 * (bitw f 64 (x 4) (y 4) + 256 * (bitw f 64 (x 5) (y 5) + 256 * (bitw f 64 (x 6) (y 6) + 256 * (bitw f 64 (x 7) (y 7))))))))"
  { have e "64 = 8 + 56" { simp }; have go "bitw f 64 (x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))) (y 0 + 256 * (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))))) = bitw f 64 (x 0) (y 0) + 256 * bitw f 56 (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))))) (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))))" { apply lane_step >> assumption }; rewrite [go, s1] }
  rewrite [s0]
qed

theorem fan_and: !x y. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> BAND (fan x) (fan y) = fan (\j. BAND (x j) (y j))
proof intro; unfold [BAND_def]; apply fan_bitw { simp [and_bit_def] } { assumption } { assumption } qed

theorem fan_or: !x y. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> BOR (fan x) (fan y) = fan (\j. BOR (x j) (y j))
proof intro; unfold [BOR_def]; apply fan_bitw { simp [or_bit_def] } { assumption } { assumption } qed

theorem fan_xor: !x y. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> BXOR (fan x) (fan y) = fan (\j. BXOR (x j) (y j))
proof intro; unfold [BXOR_def]; apply fan_bitw { simp [xor_bit_def] } { assumption } { assumption } qed

theorem fan_add: !x y. (!j. j < 8 ==> x j + y j < 256) ==> MOD (fan x + fan y) 18446744073709551616 = fan (\j. x j + y j)
proof
  intro
  have l0 "0 < 8" { simp }; have l1 "1 < 8" { simp }; have l2 "2 < 8" { simp }; have l3 "3 < 8" { simp }
  have l4 "4 < 8" { simp }; have l5 "5 < 8" { simp }; have l6 "6 < 8" { simp }; have l7 "7 < 8" { simp }
  note x0 h1 "0"; note x1 h1 "1"; note x2 h1 "2"; note x3 h1 "3"; note x4 h1 "4"; note x5 h1 "5"; note x6 h1 "6"; note x7 h1 "7"
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))))) + (y 0 + 256 * (y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))))))" "18446744073709551616" "0" "x 0 + y 0 + 256 * (x 1 + y 1 + 256 * (x 2 + y 2 + 256 * (x 3 + y 3 + 256 * (x 4 + y 4 + 256 * (x 5 + y 5 + 256 * (x 6 + y 6 + 256 * (x 7 + y 7)))))))" >> arith
qed

theorem fan_same: !x y. (!j. j < 8 ==> x j = y j) ==> fan x = fan y
proof
  intro
  have l0 "0 < 8" { simp }; have l1 "1 < 8" { simp }; have l2 "2 < 8" { simp }; have l3 "3 < 8" { simp }
  have l4 "4 < 8" { simp }; have l5 "5 < 8" { simp }; have l6 "6 < 8" { simp }; have l7 "7 < 8" { simp }
  note x0 h1 "0"; note x1 h1 "1"; note x2 h1 "2"; note x3 h1 "3"; note x4 h1 "4"; note x5 h1 "5"; note x6 h1 "6"; note x7 h1 "7"
  unfold [fan_def]; rewrite [x0, x1, x2, x3, x4, x5, x6, x7]
qed

theorem sweep_exists: ?g. (!(P:num -> bool). g 0 P = T) /\ (!n (P:num -> bool). g (SUC n) P = (P n /\ g n P))
proof
  use num_rec "\(P:num -> bool). T" "\(g:(num -> bool) -> bool) (n:num) (P:num -> bool). P n /\ g P"
  exists "g"; simp
qed
specify sweep_def sweep sweep_exists;

theorem sweep_all: !n P. sweep n P ==> !b. b < n ==> P b
proof
  apply num_induct
  { intro; arith }
  { intro; unfold_at h2 [sweep_def]
    cases "b = n"
    { rewrite [h5]; assumption }
    { apply h1 "P" { assumption } { arith } } }
qed

theorem sweep_num: !n P. 0 < n ==> sweep n P = (P (DIFF n 1) /\ sweep (DIFF n 1) P)
proof
  intro
  have d "1 <= n" { arith }
  note m diff_spec "n" "1"
  have e "n = SUC (DIFF n 1)" { rewrite [arith_suc_add]; arith }
  have g "sweep (SUC (DIFF n 1)) P = (P (DIFF n 1) /\ sweep (DIFF n 1) P)" { rewrite [sweep_def] }
  have f "sweep n P = sweep (SUC (DIFF n 1)) P" { rewrite [e] }
  rewrite [f, g]
qed

theorem bitw_if: !f n a b. f 0 0 = 0 ==> bitw f n a b = (if n = 0 \/ a + b = 0 then 0 else f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2))
proof
  intro
  have some "n = 0 \/ a + b = 0 ==> bitw f n a b = (if n = 0 \/ a + b = 0 then 0 else f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2))"
  { intro
    have t "(if n = 0 \/ a + b = 0 then 0 else f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2)) = 0" { apply take_yes >> { assumption | simp } }
    rewrite [t]; cases h2
    { rewrite [h2, bitw_zero] }
    { have za "a = 0" { arith }; have zb "b = 0" { arith }; rewrite [za, zb]; apply bitw_none; assumption } }
  have none "~(n = 0 \/ a + b = 0) ==> bitw f n a b = (if n = 0 \/ a + b = 0 then 0 else f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2))"
  { intro
    have t "(if n = 0 \/ a + b = 0 then 0 else f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2)) = f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2)" { apply take_no >> { assumption | simp } }
    rewrite [t]; have nz "~(n = 0)" { intro; have yes "n = 0 \/ a + b = 0" { left; assumption }; absurd }; apply bitw_num; arith }
  cases "n = 0" { apply some; left; assumption }
  { cases "a + b = 0" { apply some; right; assumption } { apply none; intro; cases h4 >> absurd } }
qed

define anded n a b = bitw and_bit n a b;
theorem anded_if: !n a b. anded n a b = (if n = 0 \/ a + b = 0 then 0 else and_bit (MOD a 2) (MOD b 2) + 2 * anded (DIFF n 1) (DIV a 2) (DIV b 2))
proof intro; unfold [anded_def]; apply bitw_if; simp [and_bit_def] qed

define ored n a b = bitw or_bit n a b;
theorem ored_if: !n a b. ored n a b = (if n = 0 \/ a + b = 0 then 0 else or_bit (MOD a 2) (MOD b 2) + 2 * ored (DIFF n 1) (DIV a 2) (DIV b 2))
proof intro; unfold [ored_def]; apply bitw_if; simp [or_bit_def] qed

define xored n a b = bitw xor_bit n a b;
theorem xored_if: !n a b. xored n a b = (if n = 0 \/ a + b = 0 then 0 else xor_bit (MOD a 2) (MOD b 2) + 2 * xored (DIFF n 1) (DIV a 2) (DIV b 2))
proof intro; unfold [xored_def]; apply bitw_if; simp [xor_bit_def] qed

theorem and_byte: !a b. BAND a b = anded 64 a b
proof intro; unfold [BAND_def, anded_def]; rewrite [reflexive] qed
theorem or_byte: !a b. BOR a b = ored 64 a b
proof intro; unfold [BOR_def, ored_def]; rewrite [reflexive] qed
theorem xor_byte: !a b. BXOR a b = xored 64 a b
proof intro; unfold [BXOR_def, xored_def]; rewrite [reflexive] qed

theorem sweep_if: !n P. sweep n P = (n = 0 \/ P (DIFF n 1) /\ sweep (DIFF n 1) P)
proof
  intro; cases "n = 0"
  { rewrite [h1, sweep_def]; simp }
  { have t "(n = 0) = F" { simp }
    rewrite [t]; simp; apply sweep_num; arith }
qed


theorem lane_and: !x y z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BAND (x j) (y j)) ==> BAND (fan x) (fan y) = fan z
proof
  intro
  have made "BAND (fan x) (fan y) = fan (\j. BAND (x j) (y j))" { apply fan_and >> assumption }
  rewrite [made]; apply fan_same; intro; note own h3 "j"; have eq "z j = BAND (x j) (y j)" { apply own; assumption }; rewrite [eq]
qed

theorem lane_or: !x y z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BOR (x j) (y j)) ==> BOR (fan x) (fan y) = fan z
proof
  intro
  have made "BOR (fan x) (fan y) = fan (\j. BOR (x j) (y j))" { apply fan_or >> assumption }
  rewrite [made]; apply fan_same; intro; note own h3 "j"; have eq "z j = BOR (x j) (y j)" { apply own; assumption }; rewrite [eq]
qed

theorem lane_xor: !x y z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BXOR (x j) (y j)) ==> BXOR (fan x) (fan y) = fan z
proof
  intro
  have made "BXOR (fan x) (fan y) = fan (\j. BXOR (x j) (y j))" { apply fan_xor >> assumption }
  rewrite [made]; apply fan_same; intro; note own h3 "j"; have eq "z j = BXOR (x j) (y j)" { apply own; assumption }; rewrite [eq]
qed

theorem lane_add: !x y z. (!j. j < 8 ==> x j + y j < 256) ==> (!j. j < 8 ==> z j = x j + y j) ==> MOD (fan x + fan y) 18446744073709551616 = fan z
proof
  intro
  have made "MOD (fan x + fan y) 18446744073709551616 = fan (\j. x j + y j)" { apply fan_add >> assumption }
  rewrite [made]; apply fan_same; intro; note own h2 "j"; have eq "z j = x j + y j" { apply own; assumption }; rewrite [eq]
qed

theorem lane_shift1: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 1 < 8 then x (j + 1) else 0)) ==> DIV (fan x) 256 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 1" { have some "z 0 = (if 0 + 1 < 8 then x (0 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 2" { have some "z 1 = (if 1 + 1 < 8 then x (1 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 3" { have some "z 2 = (if 2 + 1 < 8 then x (2 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 4" { have some "z 3 = (if 3 + 1 < 8 then x (3 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 5" { have some "z 4 = (if 4 + 1 < 8 then x (4 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = x 6" { have some "z 5 = (if 5 + 1 < 8 then x (5 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = x 7" { have some "z 6 = (if 6 + 1 < 8 then x (6 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 1 < 8 then x (7 + 1) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "256" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0" >> arith
qed

theorem lane_shift2: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 2 < 8 then x (j + 2) else 0)) ==> DIV (fan x) 65536 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 2" { have some "z 0 = (if 0 + 2 < 8 then x (0 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 3" { have some "z 1 = (if 1 + 2 < 8 then x (1 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 4" { have some "z 2 = (if 2 + 2 < 8 then x (2 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 5" { have some "z 3 = (if 3 + 2 < 8 then x (3 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 6" { have some "z 4 = (if 4 + 2 < 8 then x (4 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = x 7" { have some "z 5 = (if 5 + 2 < 8 then x (5 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 2 < 8 then x (6 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 2 < 8 then x (7 + 2) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "65536" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1)" >> arith
qed

theorem lane_shift3: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 3 < 8 then x (j + 3) else 0)) ==> DIV (fan x) 16777216 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 3" { have some "z 0 = (if 0 + 3 < 8 then x (0 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 4" { have some "z 1 = (if 1 + 3 < 8 then x (1 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 5" { have some "z 2 = (if 2 + 3 < 8 then x (2 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 6" { have some "z 3 = (if 3 + 3 < 8 then x (3 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 7" { have some "z 4 = (if 4 + 3 < 8 then x (4 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 + 3 < 8 then x (5 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 3 < 8 then x (6 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 3 < 8 then x (7 + 3) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "16777216" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1 + 256 * (x 2))" >> arith
qed

theorem lane_shift4: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 4 < 8 then x (j + 4) else 0)) ==> DIV (fan x) 4294967296 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 4" { have some "z 0 = (if 0 + 4 < 8 then x (0 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 5" { have some "z 1 = (if 1 + 4 < 8 then x (1 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 6" { have some "z 2 = (if 2 + 4 < 8 then x (2 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 7" { have some "z 3 = (if 3 + 4 < 8 then x (3 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 + 4 < 8 then x (4 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 + 4 < 8 then x (5 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 4 < 8 then x (6 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 4 < 8 then x (7 + 4) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "4294967296" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3)))" >> arith
qed

theorem lane_shift5: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 5 < 8 then x (j + 5) else 0)) ==> DIV (fan x) 1099511627776 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 5" { have some "z 0 = (if 0 + 5 < 8 then x (0 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 6" { have some "z 1 = (if 1 + 5 < 8 then x (1 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 7" { have some "z 2 = (if 2 + 5 < 8 then x (2 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 + 5 < 8 then x (3 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 + 5 < 8 then x (4 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 + 5 < 8 then x (5 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 5 < 8 then x (6 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 5 < 8 then x (7 + 5) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "1099511627776" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4))))" >> arith
qed

theorem lane_shift6: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 6 < 8 then x (j + 6) else 0)) ==> DIV (fan x) 281474976710656 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 6" { have some "z 0 = (if 0 + 6 < 8 then x (0 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 7" { have some "z 1 = (if 1 + 6 < 8 then x (1 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = 0" { have some "z 2 = (if 2 + 6 < 8 then x (2 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 + 6 < 8 then x (3 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 + 6 < 8 then x (4 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 + 6 < 8 then x (5 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 6 < 8 then x (6 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 6 < 8 then x (7 + 6) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "281474976710656" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5)))))" >> arith
qed

theorem lane_shift7: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 7 < 8 then x (j + 7) else 0)) ==> DIV (fan x) 72057594037927936 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 7" { have some "z 0 = (if 0 + 7 < 8 then x (0 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = 0" { have some "z 1 = (if 1 + 7 < 8 then x (1 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = 0" { have some "z 2 = (if 2 + 7 < 8 then x (2 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 + 7 < 8 then x (3 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 + 7 < 8 then x (4 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 + 7 < 8 then x (5 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 + 7 < 8 then x (6 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 + 7 < 8 then x (7 + 7) else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_div "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))))" "72057594037927936" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6))))))" >> arith
qed

define octave_place j = if j = 0 then 1 else if j = 1 then 256 else if j = 2 then 65536 else if j = 3 then 16777216 else if j = 4 then 4294967296 else if j = 5 then 1099511627776 else if j = 6 then 281474976710656 else 72057594037927936;
define octave n j = MOD (DIV n (octave_place j)) 256;

theorem octave_byte: !n j. octave n j < 256
proof intro; unfold [octave_def]; have pos "0 < 256" { simp }; note parts div_mod "DIV n (octave_place j)" "256"; arith qed

theorem lane_number: !n. n < 18446744073709551616 ==> n = fan (\j. octave n j)
proof
  intro; unfold [fan_def, octave_def, octave_place_def]; simp
  close
qed

theorem grid_all: !(P:num -> num -> bool). sweep 2048 (\n. P (DIV n 256) (MOD n 256)) ==> !j b. j < 8 ==> b < 256 ==> P j b
proof
  intro
  note all sweep_all "2048" "\n. P (DIV n 256) (MOD n 256)"
  have here "256 * j + b < 2048" { arith }
  have one "P (DIV (256 * j + b) 256) (MOD (256 * j + b) 256)" { apply all >> assumption }
  have d "DIV (256 * j + b) 256 = j" { apply arith_div "256 * j + b" "256" "j" "b" >> arith }
  have m "MOD (256 * j + b) 256 = b" { apply arith_mod "256 * j + b" "256" "j" "b" >> arith }
  unfold_at one [d, m]; assumption
qed

theorem word_and: !p q x y z. p = fan x ==> q = fan y ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BAND (x j) (y j)) ==> BAND p q = fan z
proof intro; rewrite [h1, h2]; apply lane_and "x" "y" "z" { assumption } { assumption } { assumption } qed

theorem word_or: !p q x y z. p = fan x ==> q = fan y ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BOR (x j) (y j)) ==> BOR p q = fan z
proof intro; rewrite [h1, h2]; apply lane_or "x" "y" "z" { assumption } { assumption } { assumption } qed

theorem word_xor: !p q x y z. p = fan x ==> q = fan y ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> (!j. j < 8 ==> z j = BXOR (x j) (y j)) ==> BXOR p q = fan z
proof intro; rewrite [h1, h2]; apply lane_xor "x" "y" "z" { assumption } { assumption } { assumption } qed

theorem word_add: !p q x y z. p = fan x ==> q = fan y ==> (!j. j < 8 ==> x j + y j < 256) ==> (!j. j < 8 ==> z j = x j + y j) ==> MOD (p + q) 18446744073709551616 = fan z
proof intro; rewrite [h1, h2]; apply lane_add "x" "y" "z" { assumption } { assumption } qed

theorem word_shift1: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 1 < 8 then x (j + 1) else 0)) ==> DIV p 256 = fan z
proof intro; rewrite [h1]; apply lane_shift1 "x" "z" { assumption } { assumption } qed

theorem word_shift2: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 2 < 8 then x (j + 2) else 0)) ==> DIV p 65536 = fan z
proof intro; rewrite [h1]; apply lane_shift2 "x" "z" { assumption } { assumption } qed

theorem word_shift3: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 3 < 8 then x (j + 3) else 0)) ==> DIV p 16777216 = fan z
proof intro; rewrite [h1]; apply lane_shift3 "x" "z" { assumption } { assumption } qed

theorem word_shift4: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 4 < 8 then x (j + 4) else 0)) ==> DIV p 4294967296 = fan z
proof intro; rewrite [h1]; apply lane_shift4 "x" "z" { assumption } { assumption } qed

theorem word_shift5: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 5 < 8 then x (j + 5) else 0)) ==> DIV p 1099511627776 = fan z
proof intro; rewrite [h1]; apply lane_shift5 "x" "z" { assumption } { assumption } qed

theorem word_shift6: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 6 < 8 then x (j + 6) else 0)) ==> DIV p 281474976710656 = fan z
proof intro; rewrite [h1]; apply lane_shift6 "x" "z" { assumption } { assumption } qed

theorem word_shift7: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j + 7 < 8 then x (j + 7) else 0)) ==> DIV p 72057594037927936 = fan z
proof intro; rewrite [h1]; apply lane_shift7 "x" "z" { assumption } { assumption } qed

theorem byte_and: !a b. a < 256 ==> b < 256 ==> BAND a b < 256
proof intro; note bounds band_facts "a" "b"; have both "a < 256 /\ b < 256" { split >> assumption }; cases bounds; { apply h6; assumption } | { apply h4; assumption } | { apply h5; assumption } qed

theorem byte_or: !a b. a < 256 ==> b < 256 ==> BOR a b < 256
proof intro; note bounds bor_facts "a" "b"; have both "a < 256 /\ b < 256" { split >> assumption }; cases bounds; { apply h6; assumption } | { apply h4; assumption } | { apply h5; assumption } qed

theorem byte_xor: !a b. a < 256 ==> b < 256 ==> BXOR a b < 256
proof intro; note bounds bxor_facts "a" "b"; have both "a < 256 /\ b < 256" { split >> assumption }; cases bounds; { apply h6; assumption } | { apply h4; assumption } | { apply h5; assumption } qed

theorem fan_equal: !x y. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> y j < 256) ==> fan x = fan y ==> !j. j < 8 ==> x j = y j
proof
  intro; unfold_at h3 [fan_def]
  have e0 "x 0 = y 0" { note a h1 "0"; note b h2 "0"; have la "x 0 < 256" { apply a; arith }; have lb "y 0 < 256" { apply b; arith }; arith }
  have r1 "x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))) = y 1 + 256 * (y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))))" { arith }
  have e1 "x 1 = y 1" { note a h1 "1"; note b h2 "1"; have la "x 1 < 256" { apply a; arith }; have lb "y 1 < 256" { apply b; arith }; arith }
  have r2 "x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))) = y 2 + 256 * (y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))))" { arith }
  have e2 "x 2 = y 2" { note a h1 "2"; note b h2 "2"; have la "x 2 < 256" { apply a; arith }; have lb "y 2 < 256" { apply b; arith }; arith }
  have r3 "x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))) = y 3 + 256 * (y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7))))" { arith }
  have e3 "x 3 = y 3" { note a h1 "3"; note b h2 "3"; have la "x 3 < 256" { apply a; arith }; have lb "y 3 < 256" { apply b; arith }; arith }
  have r4 "x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))) = y 4 + 256 * (y 5 + 256 * (y 6 + 256 * (y 7)))" { arith }
  have e4 "x 4 = y 4" { note a h1 "4"; note b h2 "4"; have la "x 4 < 256" { apply a; arith }; have lb "y 4 < 256" { apply b; arith }; arith }
  have r5 "x 5 + 256 * (x 6 + 256 * (x 7)) = y 5 + 256 * (y 6 + 256 * (y 7))" { arith }
  have e5 "x 5 = y 5" { note a h1 "5"; note b h2 "5"; have la "x 5 < 256" { apply a; arith }; have lb "y 5 < 256" { apply b; arith }; arith }
  have r6 "x 6 + 256 * (x 7) = y 6 + 256 * (y 7)" { arith }
  have e6 "x 6 = y 6" { note a h1 "6"; note b h2 "6"; have la "x 6 < 256" { apply a; arith }; have lb "y 6 < 256" { apply b; arith }; arith }
  have r7 "x 7 = y 7" { arith }
  have e7 "x 7 = y 7" { note a h1 "7"; note b h2 "7"; have la "x 7 < 256" { apply a; arith }; have lb "y 7 < 256" { apply b; arith }; arith }
  have each "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { apply below_eight; assumption }
  cases each >> { rewrite [h5]; assumption }
qed

theorem fan_load4: !h a. load 4 h a = fan (\j. if j < 4 then h (a + j) else 0)
proof
  intro; unfold [fan_def]; simp
  have zero "h (a + 0) = h a" { rewrite [add_zero] }
  have last "load 0 h (a + 4) = 0" { rewrite [load_def] }
  have s3 "load 1 h (a + 3) = h (a + 3) + 256 * 0" { apply load_more "0" "1" "h" "a + 3" "a + 4" "0" >> { simp | arith | assumption } }
  have s2 "load 2 h (a + 2) = h (a + 2) + 256 * (h (a + 3) + 256 * 0)" { apply load_more "1" "2" "h" "a + 2" "a + 3" >> { assumption | simp | arith } }
  have s1 "load 3 h (a + 1) = h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * 0))" { apply load_more "2" "3" "h" "a + 1" "a + 2" >> { assumption | simp | arith } }
  have s0 "load 4 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * 0)))" { apply load_more "3" "4" "h" "a" "a + 1" >> { assumption | simp | arith } }
  rewrite [s0]; { rewrite [zero]; arith } | arith
qed

theorem fan_load2: !h a. load 2 h a = fan (\j. if j < 2 then h (a + j) else 0)
proof
  intro; unfold [fan_def]; simp
  have zero "h (a + 0) = h a" { rewrite [add_zero] }
  have last "load 0 h (a + 2) = 0" { rewrite [load_def] }
  have s1 "load 1 h (a + 1) = h (a + 1) + 256 * 0" { apply load_more "0" "1" "h" "a + 1" "a + 2" "0" >> { simp | arith | assumption } }
  have s0 "load 2 h a = h a + 256 * (h (a + 1) + 256 * 0)" { apply load_more "1" "2" "h" "a" "a + 1" >> { assumption | simp | arith } }
  rewrite [s0]; { rewrite [zero]; arith } | arith
qed
theorem and_none: !n a. bitw and_bit n a 0 = 0
proof
  apply num_induct
  { intro; rewrite [bitw_zero] }
  { intro
    have q "DIV 0 2 = 0" { simp }
    have m "MOD 0 2 = 0" { simp }
    note rest h1 "DIV a 2"
    have bit "and_bit (MOD a 2) 0 = 0" { unfold [and_bit_def]; arith }
    rewrite [bitw_suc, q, m, bit, rest]; arith }
qed

theorem and_part: !k n a p q. p < pow2 k ==> bitw and_bit (k + n) a (p + pow2 k * q) = bitw and_bit k (MOD a (pow2 k)) p + pow2 k * bitw and_bit n (DIV a (pow2 k)) q
proof
  intro
  note pos pow2_pos "k"
  note parts div_mod "a" "pow2 k"
  have low "MOD a (pow2 k) < pow2 k" { arith }
  have go "bitw and_bit (k + n) (MOD a (pow2 k) + pow2 k * DIV a (pow2 k)) (p + pow2 k * q) = bitw and_bit k (MOD a (pow2 k)) p + pow2 k * bitw and_bit n (DIV a (pow2 k)) q" { apply bitw_lane >> assumption }
  have same "MOD a (pow2 k) + pow2 k * DIV a (pow2 k) = a" { arith }
  unfold_at go [same]; assumption
qed

theorem and_wide: !k n a q. q < pow2 n ==> bitw and_bit (n + k) a q = bitw and_bit n a q
proof
  intro
  have go "bitw and_bit (n + k) a (q + pow2 n * 0) = bitw and_bit n (MOD a (pow2 n)) q + pow2 n * bitw and_bit k (DIV a (pow2 n)) 0" { apply and_part >> assumption }
  have back "bitw and_bit n (MOD a (pow2 n)) q = bitw and_bit n a q" { apply bitw_low }
  note none and_none "k" "DIV a (pow2 n)"
  have pad "q + pow2 n * 0 = q" { arith }
  unfold_at go [pad, back, none]; arith
qed

theorem mask_split: !a k n c p q. pow2 k = c ==> k + n = 64 ==> p < c ==> q < pow2 n ==>
  BAND a (p + c * q) = BAND (MOD a c) p + c * BAND (DIV a c) q
proof
  intro; unfold [BAND_def]
  have whole "bitw and_bit (k + n) a (p + pow2 k * q) = bitw and_bit k (MOD a (pow2 k)) p + pow2 k * bitw and_bit n (DIV a (pow2 k)) q" { apply and_part; rewrite [h1]; assumption }
  have turn "n + k = 64" { arith }
  have high "bitw and_bit (n + k) (DIV a (pow2 k)) q = bitw and_bit n (DIV a (pow2 k)) q" { apply and_wide; assumption }
  have low "bitw and_bit (k + n) (MOD a (pow2 k)) p = bitw and_bit k (MOD a (pow2 k)) p" { apply and_wide; rewrite [h1]; assumption }
  unfold_at whole [h1, h2]; unfold_at high [h1, turn]; unfold_at low [h1, h2]
  rewrite [h5, h6, h7]
qed

theorem mod_within: !a c g. 0 < c ==> 0 < g ==> MOD (MOD a (c * g)) c = MOD a c
proof
  intro
  have pos "0 < c * g" { have some "g = SUC (DIFF g 1)" { rewrite [arith_suc_add]; diffs; arith }; note t arith_mult_add "c" "1" "DIFF g 1"; have e "1 + DIFF g 1 = g" { diffs; arith }; unfold_at t [e]; arith }
  note outer div_mod "a" "c * g"
  note inner div_mod "MOD a (c * g)" "c"
  note group arith_mult_assoc "c" "g" "DIV a (c * g)"
  note spread arith_mult_add "c" "g * DIV a (c * g)" "DIV (MOD a (c * g)) c"
  note turn arith_mult_comm "c" "g * DIV a (c * g) + DIV (MOD a (c * g)) c"
  have eq "MOD a c = MOD (MOD a (c * g)) c" { apply arith_mod "a" "c" "g * DIV a (c * g) + DIV (MOD a (c * g)) c" "MOD (MOD a (c * g)) c" >> arith }
  rewrite [eq]
qed

theorem mod_shift: !a b m. 0 < m ==> MOD (a * m + b) m = MOD b m
proof
  intro
  have d "b = m * DIV b m + MOD b m /\ MOD b m < m" { apply div_mod; assumption }
  have c1 "(a + DIV b m) * m = m * (a + DIV b m)" { apply arith_mult_comm }
  have c2 "m * (a + DIV b m) = m * a + m * DIV b m" { rewrite [arith_mult_add] }
  have c3 "m * a = a * m" { apply arith_mult_comm }
  have e "m * DIV b m = DIV b m * m" { apply arith_mult_comm }
  apply arith_mod "a * m + b" "m" "a + DIV b m" "MOD b m" >> arith
qed

theorem mod_carry: !a b m. 0 < m ==> MOD (a + MOD b m) m = MOD (a + b) m
proof
  intro
  have d "b = m * DIV b m + MOD b m /\ MOD b m < m" { apply div_mod; assumption }
  have c "m * DIV b m = DIV b m * m" { apply arith_mult_comm }
  have e "a + b = DIV b m * m + (a + MOD b m)" { arith }
  have s "MOD (DIV b m * m + (a + MOD b m)) m = MOD (a + MOD b m) m" { apply mod_shift; assumption }
  rewrite [e, s]
qed

theorem mod_inner: !a b n g k. n * g = k ==> 0 < n ==> 0 < g ==> MOD (a + MOD b k) n = MOD (a + b) n
proof
  intro
  have size "n * g = k" { assumption }
  have one "MOD (a + MOD (MOD b k) n) n = MOD (a + MOD b k) n" { apply mod_carry; assumption }
  have two "MOD (a + MOD b n) n = MOD (a + b) n" { apply mod_carry; assumption }
  have low "MOD (MOD b k) n = MOD b n" { have raw "MOD (MOD b (n * g)) n = MOD b n" { apply mod_within >> assumption }; unfold_at raw [size]; assumption }
  unfold_at one [low]; arith
qed

theorem minus_turn: !a b n g. n * g = WORD ==> 0 < n ==> 0 < g ==> b <= a + n ==> b <= WORD ==> MOD (WSUB a b) n = MOD (DIFF (a + n) b) n
proof
  intro
  have size "n * g = WORD" { assumption }
  have low "MOD (WSUB a b) n = MOD (a + DIFF WORD b) n" { have raw "MOD (MOD (a + DIFF WORD b) (n * g)) n = MOD (a + DIFF WORD b) n" { apply mod_within >> assumption }; unfold_at raw [size]; unfold [WSUB_def]; assumption }
  have one "1 + DIFF g 1 = g" { diffs; arith }
  have parts "n * (1 + DIFF g 1) = n * 1 + n * DIFF g 1" { apply arith_mult_add }
  have whole "WORD = n + n * DIFF g 1" { unfold_at parts [one, size]; arith }
  have turn "n * DIFF g 1 = DIFF g 1 * n" { apply arith_mult_comm }
  have sum "a + DIFF WORD b = DIFF g 1 * n + DIFF (a + n) b" { diffs; arith }
  have shift "MOD (DIFF g 1 * n + DIFF (a + n) b) n = MOD (DIFF (a + n) b) n" { apply mod_shift; assumption }
  rewrite [low, sum, shift]
qed

theorem mod_apart: !a b k. 0 < k ==> MOD a k = MOD b k ==> ~(a = b) ==> a + k <= b \/ b + k <= a
proof
  intro
  have step "!x y. x < y ==> k * x + k <= k * y" { intro; have same "x + (1 + DIFF y (x + 1)) = y" { diffs; arith }; note all arith_mult_add "k" "x" "1 + DIFF y (x + 1)"; note one arith_mult_add "k" "1" "DIFF y (x + 1)"; have unit "k * 1 = k" { arith }; unfold_at all [same]; arith }
  note first div_mod "a" "k"; note second div_mod "b" "k"
  have start "a = k * DIV a k + MOD b k" { arith }
  have far "b = k * DIV b k + MOD b k" { arith }
  cases "DIV a k < DIV b k" { left; note gap step "DIV a k" "DIV b k"; arith } {
    cases "DIV b k < DIV a k" { right; note gap step "DIV b k" "DIV a k"; arith } {
      have same "DIV a k = DIV b k" { arith }; unfold_at start [same]; have equal "a = b" { arith }; absurd } }
qed

theorem mod_after: !a b k. 0 < k ==> MOD a k = MOD b k ==> a < b ==> a + k <= b
proof intro; have other "~(a = b)" { intro; arith }; note parts mod_apart "a" "b" "k"; cases parts { assumption } { arith } qed

theorem mask_low: !a k c m. pow2 k = c ==> k <= 64 ==> m + 1 = c ==> BAND a m = MOD a c
proof
  intro
  have one "m = DIFF (pow2 k) 1" { rewrite [h1]; diffs; arith }
  have go "BAND a (DIFF (pow2 k) 1) = MOD a (pow2 k)" { apply band_mask; assumption }
  unfold_at go [h1]; have two "m = DIFF c 1" { diffs; arith }; rewrite [two]; assumption
qed

theorem mask_run: !a j k n b c g p q. pow2 j = b ==> pow2 k = c ==> k + n = 64 ==> c = b * g ==> 0 < b ==> 0 < g ==> p + 1 = b ==> p < c ==> q < pow2 n ==> j <= 64 ==>
  BAND a (p + c * q) = MOD a b + c * BAND (DIV a c) q
proof
  intro
  have go "BAND a (p + c * q) = BAND (MOD a c) p + c * BAND (DIV a c) q" { apply mask_split "a" "k" "n" >> assumption }
  have low "BAND (MOD a c) p = MOD (MOD a c) b" { apply mask_low "MOD a c" "j" >> assumption }
  have same "MOD (MOD a c) b = MOD a b" { rewrite [h4]; apply mod_within >> assumption }
  rewrite [go, low, same]
qed

theorem mask_skip: !a k n c q. pow2 k = c ==> k + n = 64 ==> 0 < c ==> q < pow2 n ==> BAND a (c * q) = c * BAND (DIV a c) q
proof
  intro
  have go "BAND a (0 + c * q) = BAND (MOD a c) 0 + c * BAND (DIV a c) q" { apply mask_split "a" "k" "n" >> assumption }
  have none "BAND (MOD a c) 0 = 0" { unfold [BAND_def]; apply and_none }
  have pad "0 + c * q = c * q" { arith }
  unfold_at go [pad, none]; arith
qed

theorem or_with_and: !n a b. a < pow2 n ==> b < pow2 n ==> bitw or_bit n a b + bitw and_bit n a b = a + b
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; unfold_at h2 [pow2_zero]; rewrite [bitw_zero, bitw_zero]; arith }
  { intro; unfold_at h2 [pow2_suc]; unfold_at h3 [pow2_suc]
    have la "DIV a 2 < pow2 n" { arith }
    have lb "DIV b 2 < pow2 n" { arith }
    have rest "bitw or_bit n (DIV a 2) (DIV b 2) + bitw and_bit n (DIV a 2) (DIV b 2) = DIV a 2 + DIV b 2" { apply h1 >> assumption }
    have ca "MOD a 2 = 0 \/ MOD a 2 = 1" { arith }
    have cb "MOD b 2 = 0 \/ MOD b 2 = 1" { arith }
    have bit "or_bit (MOD a 2) (MOD b 2) + and_bit (MOD a 2) (MOD b 2) = MOD a 2 + MOD b 2"
    { cases ca { cases cb >> { rewrite [h4, h5]; simp [or_bit_def, and_bit_def] } } { cases cb >> { rewrite [h4, h5]; simp [or_bit_def, and_bit_def] } } }
    rewrite [bitw_suc, bitw_suc]; arith }
qed

theorem or_apart_sum: !a b. a < 18446744073709551616 ==> b < 18446744073709551616 ==> BAND a b = 0 ==> BOR a b = a + b
proof
  intro
  have size "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  have la "a < pow2 64" { rewrite [size]; assumption }
  have lb "b < pow2 64" { rewrite [size]; assumption }
  have both "bitw or_bit 64 a b + bitw and_bit 64 a b = a + b" { apply or_with_and >> assumption }
  unfold_at h3 [BAND_def]; unfold [BOR_def]; arith
qed

theorem mask_one: !a k c. pow2 k = c ==> k < 64 ==> BAND a c = c * MOD (DIV a c) 2
proof
  intro
  have whole "c * 1 = c" { arith }
  have room "k + DIFF 64 k = 64" { diffs; arith }
  have some "0 < c" { have pos "0 < pow2 k" { apply pow2_pos }; unfold_at pos [h1]; assumption }
  have one "1 < pow2 (DIFF 64 k)"
  { have far "DIFF 64 k = SUC (DIFF 63 k)" { diffs; arith }; have pos "0 < pow2 (DIFF 63 k)" { apply pow2_pos }; rewrite [far, pow2_def]; arith }
  have skip "BAND a (c * 1) = c * BAND (DIV a c) 1" { apply mask_skip "a" "k" "DIFF 64 k" "c" "1" >> assumption }
  unfold_at skip [whole, band_1]; assumption
qed

theorem lane_rest1: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 1 then x j else 0)) ==> MOD (fan x) 256 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 1 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = 0" { have some "z 1 = (if 1 < 1 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = 0" { have some "z 2 = (if 2 < 1 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 < 1 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 < 1 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 < 1 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 1 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 1 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "256" "x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))))" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest1: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 1 then x j else 0)) ==> MOD p 256 = fan z
proof intro; rewrite [h1]; apply lane_rest1 "x" "z" { assumption } { assumption } qed

theorem lane_rest2: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 2 then x j else 0)) ==> MOD (fan x) 65536 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 2 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 2 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = 0" { have some "z 2 = (if 2 < 2 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 < 2 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 < 2 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 < 2 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 2 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 2 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "65536" "x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))))" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest2: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 2 then x j else 0)) ==> MOD p 65536 = fan z
proof intro; rewrite [h1]; apply lane_rest2 "x" "z" { assumption } { assumption } qed

theorem lane_rest3: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 3 then x j else 0)) ==> MOD (fan x) 16777216 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 3 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 3 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 2" { have some "z 2 = (if 2 < 3 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = 0" { have some "z 3 = (if 3 < 3 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 < 3 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 < 3 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 3 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 3 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "16777216" "x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7))))" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest3: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 3 then x j else 0)) ==> MOD p 16777216 = fan z
proof intro; rewrite [h1]; apply lane_rest3 "x" "z" { assumption } { assumption } qed

theorem lane_rest4: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 4 then x j else 0)) ==> MOD (fan x) 4294967296 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 4 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 4 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 2" { have some "z 2 = (if 2 < 4 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 3" { have some "z 3 = (if 3 < 4 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = 0" { have some "z 4 = (if 4 < 4 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 < 4 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 4 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 4 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "4294967296" "x 4 + 256 * (x 5 + 256 * (x 6 + 256 * (x 7)))" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest4: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 4 then x j else 0)) ==> MOD p 4294967296 = fan z
proof intro; rewrite [h1]; apply lane_rest4 "x" "z" { assumption } { assumption } qed

theorem lane_rest5: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 5 then x j else 0)) ==> MOD (fan x) 1099511627776 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 5 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 5 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 2" { have some "z 2 = (if 2 < 5 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 3" { have some "z 3 = (if 3 < 5 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 4" { have some "z 4 = (if 4 < 5 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = 0" { have some "z 5 = (if 5 < 5 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 5 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 5 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "1099511627776" "x 5 + 256 * (x 6 + 256 * (x 7))" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest5: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 5 then x j else 0)) ==> MOD p 1099511627776 = fan z
proof intro; rewrite [h1]; apply lane_rest5 "x" "z" { assumption } { assumption } qed

theorem lane_rest6: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 6 then x j else 0)) ==> MOD (fan x) 281474976710656 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 6 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 6 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 2" { have some "z 2 = (if 2 < 6 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 3" { have some "z 3 = (if 3 < 6 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 4" { have some "z 4 = (if 4 < 6 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = x 5" { have some "z 5 = (if 5 < 6 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = 0" { have some "z 6 = (if 6 < 6 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 6 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "281474976710656" "x 6 + 256 * (x 7)" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest6: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 6 then x j else 0)) ==> MOD p 281474976710656 = fan z
proof intro; rewrite [h1]; apply lane_rest6 "x" "z" { assumption } { assumption } qed

theorem lane_rest7: !x z. (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 7 then x j else 0)) ==> MOD (fan x) 72057594037927936 = fan z
proof
  intro
  have l0 "0 < 8" { simp }; note x0 h1 "0"; have l1 "1 < 8" { simp }; note x1 h1 "1"; have l2 "2 < 8" { simp }; note x2 h1 "2"; have l3 "3 < 8" { simp }; note x3 h1 "3"; have l4 "4 < 8" { simp }; note x4 h1 "4"; have l5 "5 < 8" { simp }; note x5 h1 "5"; have l6 "6 < 8" { simp }; note x6 h1 "6"; have l7 "7 < 8" { simp }; note x7 h1 "7"
  have e0 "z 0 = x 0" { have some "z 0 = (if 0 < 7 then x 0 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e1 "z 1 = x 1" { have some "z 1 = (if 1 < 7 then x 1 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e2 "z 2 = x 2" { have some "z 2 = (if 2 < 7 then x 2 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e3 "z 3 = x 3" { have some "z 3 = (if 3 < 7 then x 3 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e4 "z 4 = x 4" { have some "z 4 = (if 4 < 7 then x 4 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e5 "z 5 = x 5" { have some "z 5 = (if 5 < 7 then x 5 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e6 "z 6 = x 6" { have some "z 6 = (if 6 < 7 then x 6 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  have e7 "z 7 = 0" { have some "z 7 = (if 7 < 7 then x 7 else 0)" { apply h2; assumption }; rewrite [some]; simp }
  unfold [fan_def]
  apply arith_mod "x 0 + 256 * (x 1 + 256 * (x 2 + 256 * (x 3 + 256 * (x 4 + 256 * (x 5 + 256 * (x 6 + 256 * ((x 7))))))))" "72057594037927936" "x 7" "z 0 + 256 * (z 1 + 256 * (z 2 + 256 * (z 3 + 256 * (z 4 + 256 * (z 5 + 256 * (z 6 + 256 * (z 7)))))))" >> arith
qed

theorem word_rest7: !p x z. p = fan x ==> (!j. j < 8 ==> x j < 256) ==> (!j. j < 8 ==> z j = (if j < 7 then x j else 0)) ==> MOD p 72057594037927936 = fan z
proof intro; rewrite [h1]; apply lane_rest7 "x" "z" { assumption } { assumption } qed

theorem spread8: !h a. load 8 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))
proof
  intro; have zero "h (a + 0) = h a" { rewrite [add_zero] }
  rewrite [fan_load]; unfold [fan_def]; simp; { rewrite [zero]; arith } | arith
qed

theorem spread4: !h a. load 4 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))
proof
  intro; have zero "h (a + 0) = h a" { rewrite [add_zero] }
  rewrite [fan_load4]; unfold [fan_def]; simp; { rewrite [zero]; arith } | arith
qed

theorem spread2: !h a. load 2 h a = h a + 256 * (h (a + 1))
proof
  intro; have zero "h (a + 0) = h a" { rewrite [add_zero] }
  rewrite [fan_load2]; unfold [fan_def]; simp; { rewrite [zero]; arith } | arith
qed

theorem part8_0_2: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 2 h a = MOD (load 8 h a) 65536
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }

  rewrite [spread8, spread2]; arith
qed

theorem part8_2_2: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 2 h (a + 2) = MOD (DIV (load 8 h a) 65536) 65536
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }
  have e1 "a + 2 + 1 = a + 3" { arith }
  rewrite [spread8, spread2, e1]; arith
qed

theorem part8_4_2: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 2 h (a + 4) = MOD (DIV (load 8 h a) 4294967296) 65536
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }
  have e1 "a + 4 + 1 = a + 5" { arith }
  rewrite [spread8, spread2, e1]; arith
qed

theorem part8_6_2: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 2 h (a + 6) = DIV (load 8 h a) 281474976710656
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }
  have e1 "a + 6 + 1 = a + 7" { arith }
  rewrite [spread8, spread2, e1]; arith
qed

theorem part8_0_4: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 4 h a = MOD (load 8 h a) 4294967296
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }

  rewrite [spread8, spread4]; arith
qed

theorem part8_4_4: !(h:num -> num) a. (!j. j < 8 ==> h (a + j) < 256) ==> load 4 h (a + 4) = DIV (load 8 h a) 4294967296
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have b4 "h (a + 4) < 256" { apply h1; arith }
  have b5 "h (a + 5) < 256" { apply h1; arith }
  have b6 "h (a + 6) < 256" { apply h1; arith }
  have b7 "h (a + 7) < 256" { apply h1; arith }
  have e1 "a + 4 + 1 = a + 5" { arith }
  have e2 "a + 4 + 2 = a + 6" { arith }
  have e3 "a + 4 + 3 = a + 7" { arith }
  rewrite [spread8, spread4, e1, e2, e3]; arith
qed

theorem part4_0_2: !(h:num -> num) a. (!j. j < 4 ==> h (a + j) < 256) ==> load 2 h a = MOD (load 4 h a) 65536
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }

  rewrite [spread4, spread2]; arith
qed

theorem part4_2_2: !(h:num -> num) a. (!j. j < 4 ==> h (a + j) < 256) ==> load 2 h (a + 2) = DIV (load 4 h a) 65536
proof
  intro
  have z "h (a + 0) < 256" { apply h1; arith }
  have b0 "h a < 256" { have same "a + 0 = a" { arith }; unfold_at z [same]; assumption }
  have b1 "h (a + 1) < 256" { apply h1; arith }
  have b2 "h (a + 2) < 256" { apply h1; arith }
  have b3 "h (a + 3) < 256" { apply h1; arith }
  have e1 "a + 2 + 1 = a + 3" { arith }
  rewrite [spread4, spread2, e1]; arith
qed

theorem xor_none: !a b. a < WORD ==> b < WORD ==> BXOR a b = 0 ==> a = b
proof
  intro; have w "WORD = pow2 64" { apply word_size }
  unfold_at h1 [w]; unfold_at h2 [w]
  have both "bitw xor_bit 64 a b = 0 <=> a = b" { apply differ_none >> assumption }
  unfold_at h3 [BXOR_def, both]; assumption
qed

theorem xor_some: !a b. a < WORD ==> b < WORD ==> 0 < BXOR a b ==> ~(a = b)
proof
  intro; have w "WORD = pow2 64" { apply word_size }
  unfold_at h1 [w]; unfold_at h2 [w]
  have both "bitw xor_bit 64 a b = 0 <=> a = b" { apply differ_none >> assumption }
  have none "BXOR a b = 0" { unfold [BXOR_def]; rewrite [both]; assumption }
  arith
qed

theorem odd_part: !n x. ~(x = 0) ==> x < pow2 n ==> ?t y. x = pow2 t * (1 + 2 * y) /\ t < n
proof
  apply num_induct
  { intro; unfold_at h2 [pow2_zero]; arith }
  { intro
    note grow pow2_suc "n"
    note parts div_mod "x" "2"
    have c "MOD x 2 = 0 \/ MOD x 2 = 1" { arith }
    cases c
    { have some "~(DIV x 2 = 0)" { arith }
      have small "DIV x 2 < pow2 n" { arith }
      have past "?t y. DIV x 2 = pow2 t * (1 + 2 * y) /\ t < n" { apply h1 >> assumption }
      cases past
      exists "SUC t"; exists "y"
      note g arith_mult_assoc "2" "pow2 t" "1 + 2 * y"
      rewrite [pow2_suc]
      split >> arith }
    { exists "0"; exists "DIV x 2"
      rewrite [pow2_zero]
      split >> arith } }
qed

theorem trailing_factor: !n z t. n <= 64 ==> z < pow2 n ==> 0 < z ==>
  t = aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) ==> t < n /\ (?y. z = pow2 t * (1 + 2 * y))
proof
  intro
  note range mirror_range "64" "z" "0"
  have flat "MOD (aone 1 0 z) 18446744073709551616 = aone 1 0 z"
  { apply table_small
    unfold_at range [pow2_64]; have wide "abits 1 = 64" { simp [abits_def] }
    have open "aone 1 0 z = arev 64 2 z 0" { rewrite [aone_def, wide]; simp }
    rewrite [open]; arith }
  obtain "?k y. z = pow2 k * (1 + 2 * y) /\ k < n" { apply odd_part { arith } { assumption } }
  have same "t = k" { rewrite [h4,flat]; rewrite [h5]; apply trailing_count; arith }
  rewrite [same]; split { assumption } { exists "y"; assumption }
qed

theorem trailing_limit: !n z. n <= 64 ==> z < pow2 n ==> 0 < z ==>
  aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) < n
proof
  intro
  have both "aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) < n /\ (?y. z = pow2 (aone 1 4 (MOD (aone 1 0 z) 18446744073709551616)) * (1 + 2 * y))"
  { apply trailing_factor >> { assumption | arith } }
  cases both; assumption
qed

theorem trailing_digit: !z t d. 0 < z ==> z < 18446744073709551616 ==>
  t = aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) ==> 8 * d <= t ==>
  ((table_digit z d = 0) = (8 * d + 8 <= t))
proof
  intro
  have factor "t < 64 /\ (?y. z = pow2 t * (1 + 2 * y))"
  { apply trailing_factor "64" "z" "t" { arith } { rewrite [pow2_64]; assumption } { assumption } { assumption } }
  cases factor
  obtain "?k. 8 * d + k = t" { exists "DIFF t (8 * d)"; diffs; arith }
  note parts table_power "8 * d" "k"
  unfold_at parts [h7]
  note pos pow2_pos "8 * d"
  note assoc arith_mult_assoc "pow2 (8 * d)" "pow2 k" "1 + 2 * y"
  note turn arith_mult_comm "pow2 (8 * d)" "pow2 k * (1 + 2 * y)"
  have part "DIV z (pow2 (8 * d)) = pow2 k * (1 + 2 * y)"
  { apply arith_div "z" "pow2 (8 * d)" "pow2 k * (1 + 2 * y)" "0"
    { rewrite [h6,h8,assoc,turn]; arith } { assumption } }
  unfold [table_digit_def]; rewrite [part]
  cases "k < 8"
  { have few "k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7" { apply below_eight; assumption }
    cases few >> { rewrite [h10]; simp [pow2_num]; split >> { intro; arith } } }
  { have rest "8 + DIFF k 8 = k" { diffs; arith }
    note power table_power "8" "DIFF k 8"; unfold_at power [rest,pow2_8]
    note group arith_mult_assoc "256" "pow2 (DIFF k 8)" "1 + 2 * y"
    have none "MOD (pow2 k * (1 + 2 * y)) 256 = 0"
    { apply arith_mod "pow2 k * (1 + 2 * y)" "256" "pow2 (DIFF k 8) * (1 + 2 * y)" "0" { rewrite [h10,group]; arith } { arith } }
    split >> { intro; arith } }
qed

theorem taken_digit: !n h a d. (!j. j < n ==> h (a + j) < 256) ==> d < n ==>
  table_digit (load n h a) d = h (a + d)
proof
  apply num_induct
  { intro; arith }
  { intro
    have small "h a < 256" { have low "h (a + 0) < 256" { apply h2; arith }; unfold_at low [add_zero]; assumption }
    cases "d = 0"
    { rewrite [h4,digit_first,load_def,add_zero]; arith }
    { obtain "?k. d = k + 1" { exists "DIFF d 1"; diffs; arith }
      have high "DIV (load (SUC n) h a) 256 = load n h (a + 1)" { rewrite [load_def]; arith }
      have turn "a + (k + 1) = a + 1 + k" { arith }
      rewrite [h5,digit_next,high,turn]
      apply h1
      { intro; have at "a + 1 + j = a + (j + 1)" { arith }; rewrite [at]; apply h2; arith }
      { arith } } }
qed

theorem read_digit: !p c h i n d a b. ordinary p c h ==> i + n <= c ==> d < n ==>
  a = p + i ==> b = a + d ==> table_digit (load n h a) d = h b
proof
  intro; rewrite [h5]
  apply taken_digit
  { intro
    have at "a + j = p + (i + j)" { arith }
    rewrite [at]; apply typed_at "p" "c" >> { assumption | arith } }
  { assumption }
qed

theorem xor_digit: !a b d. d < 8 ==>
  ((table_digit (BXOR a b) d = 0) = (table_digit a d = table_digit b d))
proof
  intro
  have part "MOD (DIV (BXOR a b) (pow2 (8 * d))) 256 = differ (DIV a (pow2 (8 * d))) (DIV b (pow2 (8 * d)))"
  { apply differ_part "a" "b" "8 * d" "DIFF 56 (8 * d)"; diffs; arith }
  note low differ_low "DIV a (pow2 (8 * d))" "DIV b (pow2 (8 * d))"
  unfold [table_digit_def]; rewrite [part,low]; apply differ_zero >> arith
qed

theorem trailing_empty: aone 1 4 (MOD (aone 1 0 0) 18446744073709551616) = 64
proof
  have rev "arev 64 2 0 0 = 0"
  { note v mirror_zeros "64" "0" "0"; have a "64 + 0 = 64" { arith }; have b "pow2 64 * 0 = 0" { arith }
    unfold_at v [a,b,arev_def]; assumption }
  have len "alen 64 0 = 0" { apply length_of { arith } { rewrite [pow2_zero]; arith } { intro; arith } }
  simp [aone_def,aclz_def,abits_def,rev,len]; diffs; arith
qed

theorem differing_byte: !a b t d x y. d < 8 ==>
  t = aone 1 4 (MOD (aone 1 0 (BXOR a b)) 18446744073709551616) ==> 8 * d <= t ==>
  table_digit a d = x ==> table_digit b d = y ==> ((x = y) = (8 * d + 8 <= t))
proof
  intro
  note bounds bxor_facts "a" "b"
  have small "BXOR a b < 18446744073709551616" { arith }
  have same "(table_digit (BXOR a b) d = 0) = (table_digit a d = table_digit b d)" { apply xor_digit; assumption }
  have spot "(table_digit (BXOR a b) d = 0) = (8 * d + 8 <= t)"
  { cases "BXOR a b = 0"
    { have full "t = 64" { rewrite [h2,h6,trailing_empty] }
      have empty "table_digit 0 d = 0"
      { note pos pow2_pos "8 * d"
        have none "DIV 0 (pow2 (8 * d)) = 0" { apply arith_div "0" "pow2 (8 * d)" "0" "0" >> arith }
        unfold [table_digit_def]; rewrite [none]; arith }
      rewrite [h6,empty]; split >> { intro; arith } }
    { apply trailing_digit >> { assumption | arith } } }
  unfold_at spot [same,h4,h5]; assumption
qed

theorem trailing_low: !z c. z < 18446744073709551616 ==> c <= 64 ==> c <= aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) ==> MOD z (pow2 c) = 0
proof
  intro
  have whole "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  note pos pow2_pos "c"
  cases "z = 0"
  { have none "z = 0" { assumption }
    rewrite [none]; apply arith_mod "0" "pow2 c" "0" "0" >> arith }
  { note range mirror_range "64" "z" "0"
    have flat "MOD (aone 1 0 z) 18446744073709551616 = aone 1 0 z"
    { apply arith_mod "aone 1 0 z" "18446744073709551616" "0" "aone 1 0 z"
      { arith }
      { unfold_at range [whole]; have low "arev 64 2 z 0 < 18446744073709551616" { arith }; have wide "abits 1 = 64" { simp [abits_def] }; have open "aone 1 0 z = arev 64 2 z 0" { rewrite [aone_def, wide]; simp }; rewrite [open]; assumption } }
    have some "?t y. z = pow2 t * (1 + 2 * y) /\ t < 64" { apply odd_part { assumption } { rewrite [whole]; assumption } }
    cases some
    note count trailing_count "t" "y"
    have same "aone 1 4 (aone 1 0 z) = t" { rewrite [h5]; apply count; assumption }
    unfold_at h3 [flat, same]
    have join "c + DIFF t c = t" { diffs; arith }
    note sum table_power "c" "DIFF t c"
    unfold_at sum [join]
    note g arith_mult_assoc "pow2 c" "pow2 (DIFF t c)" "1 + 2 * y"
    note turn arith_mult_comm "pow2 (DIFF t c) * (1 + 2 * y)" "pow2 c"
    have full "z = pow2 c * pow2 (DIFF t c) * (1 + 2 * y)" { rewrite [h5, h7] }
    apply arith_mod "z" "pow2 c" "pow2 (DIFF t c) * (1 + 2 * y)" "0" >> arith }
qed

theorem trailing_rest: !z c k. pow2 k = c ==> k <= 64 ==> z < 18446744073709551616 ==>
  k <= aone 1 4 (MOD (aone 1 0 z) 18446744073709551616) ==> MOD z c = 0
proof
  intro
  have none "MOD z (pow2 k) = 0" { apply trailing_low >> assumption }
  unfold_at none [h1]; assumption
qed

theorem store_low_2: !m a v x. MOD v 65536 = MOD x 65536 ==> store 2 m a v = store 2 m a x
proof
  intro
  have step "!k j. k = SUC j ==> !h a v. store k h a v = store j (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { intro; rewrite [h2, store_def] }
  have at2 "!h a v. store 2 h a v = store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have at1 "!h a v. store 1 h a v = store 0 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have part0 "MOD x 256 = MOD v 256" { arith }
  have part1 "MOD (DIV x 256) 256 = MOD (DIV v 256) 256" { arith }
  have last "!h a v. store 0 h a v = h" { intro; rewrite [store_def] }
  rewrite [at2, at1, last]; rewrite [part0, part1]
qed

theorem store_low_4: !m a v x. MOD v 4294967296 = MOD x 4294967296 ==> store 4 m a v = store 4 m a x
proof
  intro
  have step "!k j. k = SUC j ==> !h a v. store k h a v = store j (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { intro; rewrite [h2, store_def] }
  have at4 "!h a v. store 4 h a v = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have at3 "!h a v. store 3 h a v = store 2 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have at2 "!h a v. store 2 h a v = store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have at1 "!h a v. store 1 h a v = store 0 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; rewrite [arith_suc_add]; arith }
  have part0 "MOD x 256 = MOD v 256" { arith }
  have part1 "MOD (DIV x 256) 256 = MOD (DIV v 256) 256" { arith }
  have part2 "MOD (DIV (DIV x 256) 256) 256 = MOD (DIV (DIV v 256) 256) 256" { arith }
  have part3 "MOD (DIV (DIV (DIV x 256) 256) 256) 256 = MOD (DIV (DIV (DIV v 256) 256) 256) 256" { arith }
  have last "!h a v. store 0 h a v = h" { intro; rewrite [store_def] }
  rewrite [at4, at3, at2, at1, last]; rewrite [part0, part1, part2, part3]
qed
