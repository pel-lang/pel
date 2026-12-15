theorem packed_wrap: !x. MOD (MOD x WORD) WORD = MOD x WORD
proof
  intro
  have bound "x = WORD * DIV x WORD + MOD x WORD /\ MOD x WORD < WORD" { apply div_mod; arith [WORD_def] }
  apply arith_mod "MOD x WORD" "WORD" "0" "MOD x WORD" >> { arith | { cases bound; assumption } }
qed

theorem packed_add: !x y. WADD x (MOD y WORD) = WADD x y
proof
  intro
  have pos "0 < WORD" { arith [WORD_def] }
  have a "y = WORD * DIV y WORD + MOD y WORD /\ MOD y WORD < WORD" { apply div_mod; assumption }
  have b "x + MOD y WORD = WORD * DIV (x + MOD y WORD) WORD + MOD (x + MOD y WORD) WORD /\ MOD (x + MOD y WORD) WORD < WORD" { apply div_mod; assumption }
  have e "WORD * DIV y WORD = DIV y WORD * WORD" { apply arith_mult_comm }
  have t "WORD * DIV (x + MOD y WORD) WORD = DIV (x + MOD y WORD) WORD * WORD" { apply arith_mult_comm }
  unfold [WADD_def]
  have eq "MOD (x + y) WORD = MOD (x + MOD y WORD) WORD" {
  apply arith_mod "x + y" "WORD" "DIV y WORD + DIV (x + MOD y WORD) WORD" "MOD (x + MOD y WORD) WORD" >> {
    { rewrite [mult_add]; cases a; cases b; arith }
    | { cases b; assumption }
  } }
  rewrite [eq]
qed

theorem packed_offset [simp]: !x r m. m < 31 ==>
  WADD x (MOD (aext 3 (aget 1 r m) * 1) WORD) = WADD x (r m)
proof
  intro
  have mn "~(m = 31)" { arith }
  have po "pow2 (8 * pow2 3) = WORD" { simp [WORD_def, pow2_num] }
  have e "!y. y * 1 = y" { intro; arith }
  simp [e, aext_def, aget_def, alim_def, mn, po, packed_wrap, packed_add]
qed

theorem packed_more: !n m h a. m = n + 1 ==> load m h a = h a + 256 * load n h (a + 1)
proof
  intro; have e "m = SUC n" { arith }; rewrite [e, load_def]
qed

theorem packed_read_2: !h a. load 2 h a = h a + 256 * (h (a + 1))
proof
  intro
  have p0 "load 2 h a = h a + 256 * load 1 h (a + 1)" { apply packed_more; arith }
  have p1 "load 1 h (a + 1) = h (a + 1) + 256 * load 0 h (a + 1 + 1)" { apply packed_more; arith }
  have a0 "a + 1 + 1 = a + 2" { arith }
  rewrite [p0, p1, a0, load_def]; arith
qed

theorem packed_access_2 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==> (!j. h j < 256) ==>
  amem (pow2 1) 1 t n a r r R W z c p h nf vf =
  (if a + 2 <= WORD /\ (!j. j < 2 ==> R (a + j)) then
    Mach (UPDATE r t (h a + 256 * (h (a + 1)))) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have v0 "h a < 256" { apply h3 }
  have v1 "h (a + 1) < 256" { apply h3 }
  have red "MOD (h a + 256 * (h (a + 1))) WORD = h a + 256 * (h (a + 1))" {
    apply arith_mod "h a + 256 * (h (a + 1))" "WORD" "0" "h a + 256 * (h (a + 1))" >> { arith | { unfold [WORD_def]; arith } } }
  simp [amem_def, aok_def, aldv_def, aput_def, alim_def, pow2_num, tn, nn, packed_read_2, red]
qed


theorem packed_read_4: !h a. load 4 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))
proof
  intro
  have p0 "load 4 h a = h a + 256 * load 3 h (a + 1)" { apply packed_more; arith }
  have p1 "load 3 h (a + 1) = h (a + 1) + 256 * load 2 h (a + 1 + 1)" { apply packed_more; arith }
  have p2 "load 2 h (a + 2) = h (a + 2) + 256 * load 1 h (a + 2 + 1)" { apply packed_more; arith }
  have p3 "load 1 h (a + 3) = h (a + 3) + 256 * load 0 h (a + 3 + 1)" { apply packed_more; arith }
  have a0 "a + 1 + 1 = a + 2" { arith }
  have a1 "a + 2 + 1 = a + 3" { arith }
  have a2 "a + 3 + 1 = a + 4" { arith }
  rewrite [p0, p1, p2, p3, a0, a1, a2, load_def]; arith
qed

theorem packed_access_4 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==> (!j. h j < 256) ==>
  amem (pow2 2) 1 t n a r r R W z c p h nf vf =
  (if a + 4 <= WORD /\ (!j. j < 4 ==> R (a + j)) then
    Mach (UPDATE r t (h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3)))))) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have v0 "h a < 256" { apply h3 }
  have v1 "h (a + 1) < 256" { apply h3 }
  have v2 "h (a + 2) < 256" { apply h3 }
  have v3 "h (a + 3) < 256" { apply h3 }
  have red "MOD (h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))) WORD = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))" {
    apply arith_mod "h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))" "WORD" "0" "h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3))))" >> { arith | { unfold [WORD_def]; arith } } }
  simp [amem_def, aok_def, aldv_def, aput_def, alim_def, pow2_num, tn, nn, packed_read_4, red]
qed


theorem packed_read_8: !h a. load 8 h a = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))
proof
  intro
  have p0 "load 8 h a = h a + 256 * load 7 h (a + 1)" { apply packed_more; arith }
  have p1 "load 7 h (a + 1) = h (a + 1) + 256 * load 6 h (a + 1 + 1)" { apply packed_more; arith }
  have p2 "load 6 h (a + 2) = h (a + 2) + 256 * load 5 h (a + 2 + 1)" { apply packed_more; arith }
  have p3 "load 5 h (a + 3) = h (a + 3) + 256 * load 4 h (a + 3 + 1)" { apply packed_more; arith }
  have p4 "load 4 h (a + 4) = h (a + 4) + 256 * load 3 h (a + 4 + 1)" { apply packed_more; arith }
  have p5 "load 3 h (a + 5) = h (a + 5) + 256 * load 2 h (a + 5 + 1)" { apply packed_more; arith }
  have p6 "load 2 h (a + 6) = h (a + 6) + 256 * load 1 h (a + 6 + 1)" { apply packed_more; arith }
  have p7 "load 1 h (a + 7) = h (a + 7) + 256 * load 0 h (a + 7 + 1)" { apply packed_more; arith }
  have a0 "a + 1 + 1 = a + 2" { arith }
  have a1 "a + 2 + 1 = a + 3" { arith }
  have a2 "a + 3 + 1 = a + 4" { arith }
  have a3 "a + 4 + 1 = a + 5" { arith }
  have a4 "a + 5 + 1 = a + 6" { arith }
  have a5 "a + 6 + 1 = a + 7" { arith }
  have a6 "a + 7 + 1 = a + 8" { arith }
  rewrite [p0, p1, p2, p3, p4, p5, p6, p7, a0, a1, a2, a3, a4, a5, a6, load_def]; arith
qed

theorem packed_access_8 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==> (!j. h j < 256) ==>
  amem (pow2 3) 1 t n a r r R W z c p h nf vf =
  (if a + 8 <= WORD /\ (!j. j < 8 ==> R (a + j)) then
    Mach (UPDATE r t (h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7)))))))))) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have v0 "h a < 256" { apply h3 }
  have v1 "h (a + 1) < 256" { apply h3 }
  have v2 "h (a + 2) < 256" { apply h3 }
  have v3 "h (a + 3) < 256" { apply h3 }
  have v4 "h (a + 4) < 256" { apply h3 }
  have v5 "h (a + 5) < 256" { apply h3 }
  have v6 "h (a + 6) < 256" { apply h3 }
  have v7 "h (a + 7) < 256" { apply h3 }
  have red "MOD (h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))) WORD = h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))" {
    apply arith_mod "h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))" "WORD" "0" "h a + 256 * (h (a + 1) + 256 * (h (a + 2) + 256 * (h (a + 3) + 256 * (h (a + 4) + 256 * (h (a + 5) + 256 * (h (a + 6) + 256 * (h (a + 7))))))))" >> { arith | { unfold [WORD_def]; arith } } }
  simp [amem_def, aok_def, aldv_def, aput_def, alim_def, pow2_num, tn, nn, packed_read_8, red]
qed

theorem packed_peel: !n m v x a. m = n + 1 ==> v < 256 ==>
  arev m 256 (v + 256 * x) a = arev n 256 x (a * 256 + v)
proof
  intro
  have e "m = SUC n" { arith }
  have d "DIV (v + 256 * x) 256 = x" { apply arith_div "v + 256 * x" "256" "x" "v" >> arith }
  have r "MOD (v + 256 * x) 256 = v" { apply arith_mod "v + 256 * x" "256" "x" "v" >> arith }
  rewrite [e, arev_def, d, r]
qed

theorem packed_last: !v a. v < 256 ==> arev 1 256 v a = a * 256 + v
proof
  intro
  note eq packed_peel "0" "1" "v" "0" "a"
  have e "arev 1 256 (v + 256 * 0) a = arev 0 256 0 (a * 256 + v)" { apply eq >> arith }
  simp_hyp e [arev_def]; assumption
qed

theorem packed_shift: !m n b v x a. m = n + 1 ==> v < b ==>
  arev m b (x * b + v) a = arev n b x (a * b + v)
proof
  intro
  have e "m = SUC n" { arith }
  have d "DIV (x * b + v) b = x" { apply arith_div "x * b + v" "b" "x" "v" >> arith }
  have r "MOD (x * b + v) b = v" { apply arith_mod "x * b + v" "b" "x" "v" >> arith }
  rewrite [e, arev_def, d, r]
qed

theorem packed_flip_half: !u v. u < 256 ==> v < 256 ==>
  arev 2 65536 (arev 4 256 (u + 256 * v) 0) 0 = v + 256 * u
proof
  intro
  have a "arev 4 256 (u + 256 * v) 0 = arev 3 256 v (0 * 256 + u)" { apply packed_peel >> arith }
  have b "!t. arev 3 256 (0 * 256 + v) t = arev 2 256 0 (t * 256 + v)" { intro; apply packed_shift >> arith }
  have c "!t. arev 2 256 (0 * 256 + 0) t = arev 1 256 0 (t * 256 + 0)" { intro; apply packed_shift >> arith }
  simp_hyp b; simp_hyp c
  have d "arev 4 256 (u + 256 * v) 0 = (v + 256 * u) * 65536" { simp [a, b, c, packed_last]; arith }
  have e "arev 2 65536 ((v + 256 * u) * 65536 + 0) 0 = arev 1 65536 (v + 256 * u) (0 * 65536 + 0)" { apply packed_shift >> arith }
  have f "arev 1 65536 (0 * 65536 + (v + 256 * u)) 0 = arev 0 65536 0 (0 * 65536 + (v + 256 * u))" { apply packed_shift >> arith }
  simp_hyp e; simp_hyp f [arev_def]
  simp [d, e, f]
qed

define packed_flip2 x = MOD (aone 0 1 (MOD x 4294967296)) 4294967296;

theorem packed_rev_2 [simp]: !r d n. d < 31 ==> n < 31 ==>
  aput 0 r d (aone 0 1 (aget 0 r n)) = UPDATE r d (packed_flip2 (r n))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [aput_def, aget_def, alim_def, dn, nn, packed_flip2_def]
qed

theorem packed_flip_2 [simp]: !b0 b1. b0 < 256 ==> b1 < 256 ==>
  packed_flip2 (b0 + 256 * (b1)) = b1 + 256 * (b0)
proof
  intro
  have first "MOD (b0 + 256 * (b1)) 4294967296 = b0 + 256 * (b1)" {
    apply arith_mod "b0 + 256 * (b1)" "4294967296" "0" "b0 + 256 * (b1)" >> { arith | { unfold [WORD_def]; arith } } }
  have last "MOD (b1 + 256 * (b0)) 4294967296 = b1 + 256 * (b0)" {
    apply arith_mod "b1 + 256 * (b0)" "4294967296" "0" "b1 + 256 * (b0)" >> { arith | { unfold [WORD_def]; arith } } }
  note cut0 packed_peel "1" "2"
  have eq "arev 2 256 (b0 + 256 * (b1)) 0 = b1 + 256 * (b0)" {
    simp [cut0, packed_last]; arith }
  simp [packed_flip_half, packed_flip2_def, aone_def, abits_def, first, eq, last]
qed


define packed_flip4 x = MOD (aone 0 2 (MOD x 4294967296)) 4294967296;

theorem packed_rev_4 [simp]: !r d n. d < 31 ==> n < 31 ==>
  aput 0 r d (aone 0 2 (aget 0 r n)) = UPDATE r d (packed_flip4 (r n))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [aput_def, aget_def, alim_def, dn, nn, packed_flip4_def]
qed

theorem packed_flip_4 [simp]: !b0 b1 b2 b3. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==>
  packed_flip4 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) = b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))
proof
  intro
  have first "MOD (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) 4294967296 = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))" {
    apply arith_mod "b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))" "4294967296" "0" "b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))" >> { arith | { unfold [WORD_def]; arith } } }
  have last "MOD (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))) 4294967296 = b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" {
    apply arith_mod "b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" "4294967296" "0" "b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" >> { arith | { unfold [WORD_def]; arith } } }
  note cut0 packed_peel "1" "2"
  note cut1 packed_peel "2" "3"
  note cut2 packed_peel "3" "4"
  have eq "arev 4 256 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) 0 = b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" {
    simp [cut0, cut1, cut2, packed_last]; arith }
  simp [packed_flip4_def, aone_def, abits_def, first, eq, last]
qed


define packed_flip8 x = MOD (aone 1 3 (MOD x WORD)) WORD;

theorem packed_rev_8 [simp]: !r d n. d < 31 ==> n < 31 ==>
  aput 1 r d (aone 1 3 (aget 1 r n)) = UPDATE r d (packed_flip8 (r n))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [aput_def, aget_def, alim_def, dn, nn, packed_flip8_def]
qed

theorem packed_flip_8 [simp]: !b0 b1 b2 b3 b4 b5 b6 b7. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  packed_flip8 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) = b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))
proof
  intro
  have first "MOD (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) WORD = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))" {
    apply arith_mod "b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))" "WORD" "0" "b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))" >> { arith | { unfold [WORD_def]; arith } } }
  have last "MOD (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))) WORD = b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" {
    apply arith_mod "b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" "WORD" "0" "b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" >> { arith | { unfold [WORD_def]; arith } } }
  note cut0 packed_peel "1" "2"
  note cut1 packed_peel "2" "3"
  note cut2 packed_peel "3" "4"
  note cut3 packed_peel "4" "5"
  note cut4 packed_peel "5" "6"
  note cut5 packed_peel "6" "7"
  note cut6 packed_peel "7" "8"
  have eq "arev 8 256 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) 0 = b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" {
    simp [cut0, cut1, cut2, cut3, cut4, cut5, cut6, packed_last]; arith }
  simp [packed_flip8_def, aone_def, abits_def, first, eq, last]
qed
