theorem signed_load_1: !x. x < 256 ==>
  MOD (aldv 3 1 x) WORD = MOD (MOD (MOD x 256 + 128) 256 + 4294967168) 4294967296
proof
  intro
  have red "MOD x 256 = x" { arith }
  have eq "aldv 3 1 x = MOD (if x < 128 then x else x + 18446744073709551360) 4294967296" {
    simp [aldv_def, asx_def, pow2_num, WORD_def] }
  rewrite [eq, red, WORD_def]
  cases "x < 128"
  { simp []; arith }
  { simp []; arith }
qed

theorem signed_load_2: !x. x < 65536 ==>
  MOD (aldv 3 2 x) WORD = MOD (MOD (MOD x 65536 + 32768) 65536 + 4294934528) 4294967296
proof
  intro
  have red "MOD x 65536 = x" { arith }
  have eq "aldv 3 2 x = MOD (if x < 32768 then x else x + 18446744073709486080) 4294967296" {
    simp [aldv_def, asx_def, pow2_num, WORD_def] }
  rewrite [eq, red, WORD_def]
  cases "x < 32768"
  { simp []; arith }
  { simp []; arith }
qed


theorem signed_read_one: !h a. load 1 h a = h a
proof
  intro
  have p "load 1 h a = h a + 256 * load 0 h (a + 1)" { apply packed_more; arith }
  rewrite [p, load_def]; arith
qed

theorem signed_access_1: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==> (!j. h j < 256) ==>
  amem (pow2 0) 3 t n a r r R W z c p h nf vf =
  (if a + 1 <= WORD /\ (!j. j < 1 ==> R (a + j)) then
    Mach (UPDATE r t (MOD (MOD (MOD (h a) 256 + 128) 256 + 4294967168) 4294967296)) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have v0 "h a < 256" { apply h3 }
  have red "MOD (aldv 3 1 (h a)) WORD = MOD (MOD (MOD (h a) 256 + 128) 256 + 4294967168) 4294967296" { apply signed_load_1; arith }
  simp [amem_def, aok_def, aput_def, alim_def, pow2_num, tn, nn, signed_read_one, red]
qed

theorem cs_signed1_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 0 3 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 1 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (!j. j < 1 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (MOD (MOD (MOD (sq_at s i) 256 + 128) 256 + 4294967168) 4294967296)) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have pe "WADD p 4 = p1" { assumption }
  have nx "sq_at s i < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (MOD (MOD (MOD (sq_at s i) 256 + 128) 256 + 4294967168) 4294967296)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256"
  { intro
    have b0 "sq_at s i < 256" { apply window_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    assumption }
  { intro
    apply cst_go_r "f" "p" "Ext (Ldsr 0 3 t b x 3 0)" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (MOD (MOD (MOD (sq_at s i) 256 + 128) 256 + 4294967168) 4294967296)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | { apply nx; assumption } | {
    intro
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have rr "!j. j < 1 ==> R (a + i + j)" { apply window_read "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" "R" "W" "lim0" >> assumption }
    have wb "a + i + 1 <= WORD" { cases r0; arith }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases r0; arith } } }
    have g0 "go (Ext (Ldsr 0 3 t b x 3 0)) R W r z c p h nf vf = amem (pow2 0) 3 t b (a + i) r r R W z c p h nf vf" {
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] }
    have g1 "amem (pow2 0) 3 t b (a + i) r r R W z c p h nf vf = (if a + i + 1 <= WORD /\ (!j. j < 1 ==> R (a + i + j)) then Mach (UPDATE r t (MOD (MOD (MOD (h (a + i)) 256 + 128) 256 + 4294967168) 4294967296)) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply signed_access_1 >> assumption }
    have cd "a + i + 1 <= WORD /\ (!j. j < 1 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, pe]
    assumption } } }
qed

theorem signed_access_2: !t n a r R W z c p h nf vf. t < 31 ==> n < 31 ==> (!j. h j < 256) ==>
  amem (pow2 1) 3 t n a r r R W z c p h nf vf =
  (if a + 2 <= WORD /\ (!j. j < 2 ==> R (a + j)) then
    Mach (UPDATE r t (MOD (MOD (MOD (h a + 256 * (h (a + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296)) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have v0 "h a < 256" { apply h3 }
  have v1 "h (a + 1) < 256" { apply h3 }
  have red "MOD (aldv 3 2 (h a + 256 * (h (a + 1)))) WORD = MOD (MOD (MOD (h a + 256 * (h (a + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296" { apply signed_load_2; arith }
  simp [amem_def, aok_def, aput_def, alim_def, pow2_num, tn, nn, packed_read_2, red]
qed

theorem cs_signed2_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 1 3 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (!j. j < 2 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (MOD (MOD (MOD (sq_at s i + 256 * (sq_at s (i + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296)) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have pe "WADD p 4 = p1" { assumption }
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (MOD (MOD (MOD (sq_at s i + 256 * (sq_at s (i + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256 /\ sq_at s (i + 1) < 256"
  { intro
    have b0 "sq_at s i < 256" { apply window_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b1 "sq_at s (i + 1) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    conjs >> assumption }
  { intro
    apply cst_go_r "f" "p" "Ext (Ldsr 1 3 t b x 3 0)" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (MOD (MOD (MOD (sq_at s i + 256 * (sq_at s (i + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | { apply nx; assumption } | {
    intro
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have q1 "h (a + i + 1) = sq_at s (i + 1)" { apply window_at "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have rr "!j. j < 2 ==> R (a + i + j)" { apply window_read "xs" "k" "a" "n" "s" "i" "2" "U" "V" "D" "E" "h" "R" "W" "lim0" >> assumption }
    have wb "a + i + 2 <= WORD" { cases r0; arith }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases r0; arith } } }
    have g0 "go (Ext (Ldsr 1 3 t b x 3 0)) R W r z c p h nf vf = amem (pow2 1) 3 t b (a + i) r r R W z c p h nf vf" {
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] }
    have g1 "amem (pow2 1) 3 t b (a + i) r r R W z c p h nf vf = (if a + i + 2 <= WORD /\ (!j. j < 2 ==> R (a + i + j)) then Mach (UPDATE r t (MOD (MOD (MOD (h (a + i) + 256 * (h (a + i + 1))) 65536 + 32768) 65536 + 4294934528) 4294967296)) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply signed_access_2 >> assumption }
    have cd "a + i + 2 <= WORD /\ (!j. j < 2 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, q1, pe]
    assumption } } }
qed
