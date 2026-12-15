theorem written_more: !n m h a v. m = n + 1 ==>
  store m h a v = store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)
proof
  intro
  have next "m = SUC n" { arith }
  rewrite [next, store_def]
qed

theorem written_store_2: !h a v. store 2 h a v =
  UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)
proof
  intro
  have p0 "!x r. store 2 x a r = store 1 (UPDATE x a (MOD r 256)) (a + 1) (DIV r 256)" {
    intro; apply written_more; arith
  }
  have p1 "!x r. store 1 x (a + 1) r = store 0 (UPDATE x (a + 1) (MOD r 256)) (a + 2) (DIV r 256)" {
    have eq "a + 2 = a + 1 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  rewrite [p0, p1, store_def]
qed

theorem written_access_2 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==>
  amem (pow2 1) 0 t n a r r R W z c p h nf vf =
  (if a + 2 <= WORD /\ (!j. j < 2 ==> W (a + j)) then
    Mach r z c (WADD p 4)
      (UPDATE (UPDATE h a (MOD (MOD (r t) WORD) 256)) (a + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [amem_def, aok_def, aget_def, alim_def, pow2_num, tn, nn, written_store_2]
qed

theorem written_store_4: !h a v. store 4 h a v =
  UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)
proof
  intro
  have p0 "!x r. store 4 x a r = store 3 (UPDATE x a (MOD r 256)) (a + 1) (DIV r 256)" {
    intro; apply written_more; arith
  }
  have p1 "!x r. store 3 x (a + 1) r = store 2 (UPDATE x (a + 1) (MOD r 256)) (a + 2) (DIV r 256)" {
    have eq "a + 2 = a + 1 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p2 "!x r. store 2 x (a + 2) r = store 1 (UPDATE x (a + 2) (MOD r 256)) (a + 3) (DIV r 256)" {
    have eq "a + 3 = a + 2 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p3 "!x r. store 1 x (a + 3) r = store 0 (UPDATE x (a + 3) (MOD r 256)) (a + 4) (DIV r 256)" {
    have eq "a + 4 = a + 3 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  rewrite [p0, p1, p2, p3, store_def]
qed

theorem written_access_4 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==>
  amem (pow2 2) 0 t n a r r R W z c p h nf vf =
  (if a + 4 <= WORD /\ (!j. j < 4 ==> W (a + j)) then
    Mach r z c (WADD p 4)
      (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD (MOD (r t) WORD) 256)) (a + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [amem_def, aok_def, aget_def, alim_def, pow2_num, tn, nn, written_store_4]
qed

theorem written_store_8: !h a v. store 8 h a v =
  UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256)) (a + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256) 256)
proof
  intro
  have p0 "!x r. store 8 x a r = store 7 (UPDATE x a (MOD r 256)) (a + 1) (DIV r 256)" {
    intro; apply written_more; arith
  }
  have p1 "!x r. store 7 x (a + 1) r = store 6 (UPDATE x (a + 1) (MOD r 256)) (a + 2) (DIV r 256)" {
    have eq "a + 2 = a + 1 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p2 "!x r. store 6 x (a + 2) r = store 5 (UPDATE x (a + 2) (MOD r 256)) (a + 3) (DIV r 256)" {
    have eq "a + 3 = a + 2 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p3 "!x r. store 5 x (a + 3) r = store 4 (UPDATE x (a + 3) (MOD r 256)) (a + 4) (DIV r 256)" {
    have eq "a + 4 = a + 3 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p4 "!x r. store 4 x (a + 4) r = store 3 (UPDATE x (a + 4) (MOD r 256)) (a + 5) (DIV r 256)" {
    have eq "a + 5 = a + 4 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p5 "!x r. store 3 x (a + 5) r = store 2 (UPDATE x (a + 5) (MOD r 256)) (a + 6) (DIV r 256)" {
    have eq "a + 6 = a + 5 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p6 "!x r. store 2 x (a + 6) r = store 1 (UPDATE x (a + 6) (MOD r 256)) (a + 7) (DIV r 256)" {
    have eq "a + 7 = a + 6 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  have p7 "!x r. store 1 x (a + 7) r = store 0 (UPDATE x (a + 7) (MOD r 256)) (a + 8) (DIV r 256)" {
    have eq "a + 8 = a + 7 + 1" { arith }
    intro; rewrite [eq]; apply written_more; arith
  }
  rewrite [p0, p1, p2, p3, p4, p5, p6, p7, store_def]
qed

theorem written_access_8 [simp]: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==>
  amem (pow2 3) 0 t n a r r R W z c p h nf vf =
  (if a + 8 <= WORD /\ (!j. j < 8 ==> W (a + j)) then
    Mach r z c (WADD p 4)
      (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD (MOD (r t) WORD) 256)) (a + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (a + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (a + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256)) nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  simp [amem_def, aok_def, aget_def, alim_def, pow2_num, tn, nn, written_store_8]
qed

theorem written_rev_pair: !x y. x < 65536 ==> y < 65536 ==>
  arev 2 65536 (x * 65536 + y) 0 = y * 65536 + x
proof
  intro
  have p "arev 2 65536 (x * 65536 + y) 0 = arev 1 65536 x (0 * 65536 + y)" { apply packed_shift >> arith }
  have q "!t. arev 1 65536 (0 * 65536 + x) t = arev 0 65536 0 (t * 65536 + x)" { intro; apply packed_shift >> arith }
  simp_hyp q [arev_def]
  simp [p, q]
qed

theorem written_halves: !a b c d. a < 256 ==> b < 256 ==> c < 256 ==> d < 256 ==>
  packed_flip2 (a + 256 * (b + 256 * (c + 256 * d))) = b + 256 * (a + 256 * (d + 256 * c))
proof
  intro
  have first "MOD (a + 256 * (b + 256 * (c + 256 * d))) 4294967296 = a + 256 * (b + 256 * (c + 256 * d))" {
    apply arith_mod "a + 256 * (b + 256 * (c + 256 * d))" "4294967296" "0" "a + 256 * (b + 256 * (c + 256 * d))" >> arith }
  note cut0 packed_peel "1" "2"
  note cut1 packed_peel "2" "3"
  note cut2 packed_peel "3" "4"
  have rev "arev 4 256 (a + 256 * (b + 256 * (c + 256 * d))) 0 = (b + 256 * a) * 65536 + (d + 256 * c)" {
    simp [cut0, cut1, cut2, packed_last]; arith }
  have halves "arev 2 65536 ((b + 256 * a) * 65536 + (d + 256 * c)) 0 = (d + 256 * c) * 65536 + (b + 256 * a)" {
    apply written_rev_pair >> arith }
  have last "MOD ((d + 256 * c) * 65536 + (b + 256 * a)) 4294967296 = b + 256 * (a + 256 * (d + 256 * c))" {
    apply arith_mod "(d + 256 * c) * 65536 + (b + 256 * a)" "4294967296" "0" "b + 256 * (a + 256 * (d + 256 * c))" >> arith }
  simp [packed_flip2_def, aone_def, abits_def, first, rev, halves, last]
qed

theorem written_reverse_2: !v. packed_flip2 v =
  (MOD (DIV v 256) 256) + 256 * ((MOD v 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256))))
proof
  intro
  have smaller "MOD v 4294967296 < 4294967296" { have div "v = 4294967296 * DIV v 4294967296 + MOD v 4294967296 /\ MOD v 4294967296 < 4294967296" { apply div_mod; arith [WORD_def] }; cases div; assumption }
  have small "MOD (MOD v 4294967296) 4294967296 = MOD v 4294967296" {
    apply arith_mod "MOD v 4294967296" "4294967296" "0" "MOD v 4294967296" >> { arith | assumption } }
  have bits "packed_flip2 v = packed_flip2 (MOD v 4294967296)" { simp [packed_flip2_def, small] }
  have e2 "DIV (DIV v 256) 256 = DIV v 65536" { apply written_div_2 }
  have e3 "DIV (DIV v 65536) 256 = DIV v 16777216" { apply written_div_3 }
  have split "MOD v 4294967296 = (MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256))))" {
    apply arith_mod "v" "4294967296" "DIV (DIV v 16777216) 256" "(MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256))))" >> { arith } }
  have one "packed_flip2 (MOD v 4294967296) = (MOD (DIV v 256) 256) + 256 * ((MOD v 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256))))" {
    rewrite [split]; apply written_halves >> arith }
  rewrite [bits, one]
qed

theorem written_register_2 [simp]: !v. MOD (packed_flip2 v) WORD =
  (MOD (DIV v 256) 256) + 256 * ((MOD v 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256))))
proof
  intro
  have eq "MOD (packed_flip2 v) WORD = packed_flip2 v" {
    apply arith_mod "packed_flip2 v" "WORD" "0" "packed_flip2 v" >> { arith | { unfold [packed_flip2_def, WORD_def]; arith } } }
  rewrite [eq]; apply written_reverse_2
qed

theorem written_reverse_4: !v. packed_flip4 v =
  (MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))
proof
  intro
  have smaller "MOD v 4294967296 < 4294967296" { have div "v = 4294967296 * DIV v 4294967296 + MOD v 4294967296 /\ MOD v 4294967296 < 4294967296" { apply div_mod; arith [WORD_def] }; cases div; assumption }
  have small "MOD (MOD v 4294967296) 4294967296 = MOD v 4294967296" {
    apply arith_mod "MOD v 4294967296" "4294967296" "0" "MOD v 4294967296" >> { arith | assumption } }
  have bits "packed_flip4 v = packed_flip4 (MOD v 4294967296)" { simp [packed_flip4_def, small] }
  have e2 "DIV (DIV v 256) 256 = DIV v 65536" { apply written_div_2 }
  have e3 "DIV (DIV v 65536) 256 = DIV v 16777216" { apply written_div_3 }
  have split "MOD v 4294967296 = (MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256))))" {
    apply arith_mod "v" "4294967296" "DIV (DIV v 16777216) 256" "(MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256))))" >> { arith } }
  have one "packed_flip4 (MOD v 4294967296) = (MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))" {
    rewrite [split]; apply packed_flip_4 >> arith }
  rewrite [bits, one]
qed

theorem written_register_4 [simp]: !v. MOD (packed_flip4 v) WORD =
  (MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))
proof
  intro
  have eq "MOD (packed_flip4 v) WORD = packed_flip4 v" {
    apply arith_mod "packed_flip4 v" "WORD" "0" "packed_flip4 v" >> { arith | { unfold [packed_flip4_def, WORD_def]; arith } } }
  rewrite [eq]; apply written_reverse_4
qed

theorem written_reverse_8: !v. packed_flip8 v =
  (MOD (DIV v 72057594037927936) 256) + 256 * ((MOD (DIV v 281474976710656) 256) + 256 * ((MOD (DIV v 1099511627776) 256) + 256 * ((MOD (DIV v 4294967296) 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))))))
proof
  intro
  have smaller "MOD v WORD < WORD" { have div "v = WORD * DIV v WORD + MOD v WORD /\ MOD v WORD < WORD" { apply div_mod; arith [WORD_def] }; cases div; assumption }
  have small "MOD (MOD v WORD) WORD = MOD v WORD" {
    apply arith_mod "MOD v WORD" "WORD" "0" "MOD v WORD" >> { arith | assumption } }
  have bits "packed_flip8 v = packed_flip8 (MOD v WORD)" { simp [packed_flip8_def, small] }
  have e2 "DIV (DIV v 256) 256 = DIV v 65536" { apply written_div_2 }
  have e3 "DIV (DIV v 65536) 256 = DIV v 16777216" { apply written_div_3 }
  have e4 "DIV (DIV v 16777216) 256 = DIV v 4294967296" { apply written_div_4 }
  have e5 "DIV (DIV v 4294967296) 256 = DIV v 1099511627776" { apply written_div_5 }
  have e6 "DIV (DIV v 1099511627776) 256 = DIV v 281474976710656" { apply written_div_6 }
  have e7 "DIV (DIV v 281474976710656) 256 = DIV v 72057594037927936" { apply written_div_7 }
  have split "MOD v WORD = (MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 4294967296) 256) + 256 * ((MOD (DIV v 1099511627776) 256) + 256 * ((MOD (DIV v 281474976710656) 256) + 256 * ((MOD (DIV v 72057594037927936) 256))))))))" {
    apply arith_mod "v" "WORD" "DIV (DIV v 72057594037927936) 256" "(MOD v 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 4294967296) 256) + 256 * ((MOD (DIV v 1099511627776) 256) + 256 * ((MOD (DIV v 281474976710656) 256) + 256 * ((MOD (DIV v 72057594037927936) 256))))))))" >> { unfold [WORD_def]; arith } }
  have one "packed_flip8 (MOD v WORD) = (MOD (DIV v 72057594037927936) 256) + 256 * ((MOD (DIV v 281474976710656) 256) + 256 * ((MOD (DIV v 1099511627776) 256) + 256 * ((MOD (DIV v 4294967296) 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))))))" {
    rewrite [split]; apply packed_flip_8 >> arith }
  rewrite [bits, one]
qed

theorem written_register_8 [simp]: !v. MOD (packed_flip8 v) WORD =
  (MOD (DIV v 72057594037927936) 256) + 256 * ((MOD (DIV v 281474976710656) 256) + 256 * ((MOD (DIV v 1099511627776) 256) + 256 * ((MOD (DIV v 4294967296) 256) + 256 * ((MOD (DIV v 16777216) 256) + 256 * ((MOD (DIV v 65536) 256) + 256 * ((MOD (DIV v 256) 256) + 256 * ((MOD v 256))))))))
proof
  intro
  have eq "MOD (packed_flip8 v) WORD = packed_flip8 v" {
    apply arith_mod "packed_flip8 v" "WORD" "0" "packed_flip8 v" >> { arith | { unfold [packed_flip8_def, WORD_def]; arith } } }
  rewrite [eq]; apply written_reverse_8
qed

theorem written_byte [simp]: !v. MOD v 256 < 256
proof
  intro
  have step "v = 256 * DIV v 256 + MOD v 256 /\ MOD v 256 < 256" { apply div_mod; arith }
  cases step; assumption
qed

theorem written_low [simp]: !v x. v < 256 ==> MOD (v + 256 * x) 256 = v
proof
  intro
  apply arith_mod "v + 256 * x" "256" "x" "v" >> arith
qed

theorem written_high [simp]: !v x. v < 256 ==> DIV (v + 256 * x) 256 = x
proof
  intro
  apply arith_div "v + 256 * x" "256" "x" "v" >> arith
qed

theorem written_twice [simp]: !v. MOD (MOD v 256) 256 = MOD v 256
proof
  intro
  apply arith_mod "MOD v 256" "256" "0" "MOD v 256" >> { arith | apply written_byte }
qed

theorem written_fit [simp]: !v. v < WORD ==> MOD v WORD = v
proof
  intro
  apply arith_mod "v" "WORD" "0" "v" >> { arith | assumption }
qed
