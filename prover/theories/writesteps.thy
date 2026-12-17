theorem stars_wr2: !xs k a n s i v0 v1 U V D E h. stars xs U V D E h ==> pnth xs k = Mu a n s ==> i + 2 <= n ==>
  stars (pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1))) U V D E (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1)
proof
  intro
  have pk "pnth xs k = Mu a n s" { assumption }
  have e "pset xs k (Mu a n s) = xs" { have q "pset xs k (pnth xs k) = xs" { apply pset_back }; unfold_at q [pk]; assumption }
  have t0 "stars (pset xs k (Mu a n s)) U V D E h" { rewrite [e]; assumption }
  have t1 "stars (pset xs k (Mu a n (sq_put s i v0))) U V D E (UPDATE h (a + i) v0)" { apply stars_wr_next "xs" "k" "a" "n" "s" "s" "i" "a + i" "v0" "U" "V" "D" "E" "h" >> { assumption | arith } }
  have t2 "stars (pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1))) U V D E (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put s i v0" "i + 1" "a + i + 1" "v1" "U" "V" "D" "E" "UPDATE h (a + i) v0" >> { assumption | arith } }
  assumption
qed

theorem cs_write2_via_r: !k a n s i ys p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf" { assumption }
  have ey "pset xs k (Mu a n (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256))) = ys" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | assumption | {
    intro
    have st "stars xs U V D E h" { assumption }
    have rw "rperm lim0 R W D E" { assumption }
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } | arith } }
    have da "!j. j < n ==> D (a + j)" { apply stars_wr_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption }
    have ww "!j. j < 2 ==> W (a + i + j)" { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { apply da; arith } } }
    have wb "a + i + 2 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 1) 0 t b (a + i) r r R W z c p h nf vf = (if a + i + 2 <= WORD /\ (!j. j < 2 ==> W (a + i + j)) then Mach r z c (WADD p 4) (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) nf vf else Mach r z c p h nf vf)" { apply written_access_2 >> assumption }
    have cd "a + i + 2 <= WORD /\ (!j. j < 2 ==> W (a + i + j))" { conjs >> assumption }
    have done "stars (pset xs k (Mu a n (sq_put (sq_put s i (MOD (MOD (r t) WORD) 256)) (i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)))) U V D E (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256))" { apply stars_wr2 >> assumption }
    have d0 "D (a + i)" { apply da; arith }
    have d1 "D (a + i + 1)" { have e "a + i + 1 = a + (i + 1)" { arith }; rewrite [e]; apply da; arith }
    exists "UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, pe]
    conjs
    { have fit "MOD (r t) WORD = r t" { apply written_fit; apply h11 }; unfold_at done [ey, fit]; assumption }
    { intro
      have n0 "~(q = a + i)" { intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n1 "~(q = a + i + 1)" { intro; have e "q = a + i + 1" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      simp [UPDATE_def, n0, n1] } } }
qed

theorem cs_write2_r: !k a n s i ys p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 1 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  pset xs k (Mu a n (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write2_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_reverse2_r: !p1 f p d n r z c A Q lim0. f p = Ext (Dp1 0 1 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==>
  rtri f lim0 (cst p1 (UPDATE r d (packed_flip2 (r n))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 0 1 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (packed_flip2 (r n))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 1 (aget 0 r n)) = UPDATE r d (packed_flip2 (r n))" { apply packed_rev_2 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2] } }
qed

theorem stars_wr4: !xs k a n s i v0 v1 v2 v3 U V D E h. stars xs U V D E h ==> pnth xs k = Mu a n s ==> i + 4 <= n ==>
  stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3)
proof
  intro
  have pk "pnth xs k = Mu a n s" { assumption }
  have e "pset xs k (Mu a n s) = xs" { have q "pset xs k (pnth xs k) = xs" { apply pset_back }; unfold_at q [pk]; assumption }
  have t0 "stars (pset xs k (Mu a n s)) U V D E h" { rewrite [e]; assumption }
  have t1 "stars (pset xs k (Mu a n (sq_put s i v0))) U V D E (UPDATE h (a + i) v0)" { apply stars_wr_next "xs" "k" "a" "n" "s" "s" "i" "a + i" "v0" "U" "V" "D" "E" "h" >> { assumption | arith } }
  have t2 "stars (pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1))) U V D E (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put s i v0" "i + 1" "a + i + 1" "v1" "U" "V" "D" "E" "UPDATE h (a + i) v0" >> { assumption | arith } }
  have t3 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2))) U V D E (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put s i v0) (i + 1) v1" "i + 2" "a + i + 2" "v2" "U" "V" "D" "E" "UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1" >> { assumption | arith } }
  have t4 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2" "i + 3" "a + i + 3" "v3" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2" >> { assumption | arith } }
  assumption
qed

theorem cs_write4_via_r: !k a n s i ys p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf" { assumption }
  have ey "pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256))) = ys" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | assumption | {
    intro
    have st "stars xs U V D E h" { assumption }
    have rw "rperm lim0 R W D E" { assumption }
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } | arith } }
    have da "!j. j < n ==> D (a + j)" { apply stars_wr_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption }
    have ww "!j. j < 4 ==> W (a + i + j)" { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { apply da; arith } } }
    have wb "a + i + 4 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 2) 0 t b (a + i) r r R W z c p h nf vf = (if a + i + 4 <= WORD /\ (!j. j < 4 ==> W (a + i + j)) then Mach r z c (WADD p 4) (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) nf vf else Mach r z c p h nf vf)" { apply written_access_4 >> assumption }
    have cd "a + i + 4 <= WORD /\ (!j. j < 4 ==> W (a + i + j))" { conjs >> assumption }
    have done "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i (MOD (MOD (r t) WORD) 256)) (i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256))" { apply stars_wr4 >> assumption }
    have d0 "D (a + i)" { apply da; arith }
    have d1 "D (a + i + 1)" { have e "a + i + 1 = a + (i + 1)" { arith }; rewrite [e]; apply da; arith }
    have d2 "D (a + i + 2)" { have e "a + i + 2 = a + (i + 2)" { arith }; rewrite [e]; apply da; arith }
    have d3 "D (a + i + 3)" { have e "a + i + 3 = a + (i + 3)" { arith }; rewrite [e]; apply da; arith }
    exists "UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, pe, written_div_2, written_div_3]
    conjs
    { have fit "MOD (r t) WORD = r t" { apply written_fit; apply h11 }; unfold_at done [ey, fit, written_div_2, written_div_3]; assumption }
    { intro
      have n0 "~(q = a + i)" { intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n1 "~(q = a + i + 1)" { intro; have e "q = a + i + 1" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n2 "~(q = a + i + 2)" { intro; have e "q = a + i + 2" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n3 "~(q = a + i + 3)" { intro; have e "q = a + i + 3" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      simp [UPDATE_def, n0, n1, n2, n3] } } }
qed

theorem cs_write4_r: !k a n s i ys p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 2 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write4_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_reverse4_r: !p1 f p d n r z c A Q lim0. f p = Ext (Dp1 0 2 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==>
  rtri f lim0 (cst p1 (UPDATE r d (packed_flip4 (r n))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 0 2 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (packed_flip4 (r n))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 2 (aget 0 r n)) = UPDATE r d (packed_flip4 (r n))" { apply packed_rev_4 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2] } }
qed

theorem cs_write8_via_r: !k a n s i ys p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> tame op ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf) ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256)) (i + 4) (MOD (DIV (r t) 4294967296) 256)) (i + 5) (MOD (DIV (r t) 1099511627776) 256)) (i + 6) (MOD (DIV (r t) 281474976710656) 256)) (i + 7) (MOD (DIV (r t) 72057594037927936) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf" { assumption }
  have ey "pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256)) (i + 4) (MOD (DIV (r t) 4294967296) 256)) (i + 5) (MOD (DIV (r t) 1099511627776) 256)) (i + 6) (MOD (DIV (r t) 281474976710656) 256)) (i + 7) (MOD (DIV (r t) 72057594037927936) 256))) = ys" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | assumption | {
    intro
    have st "stars xs U V D E h" { assumption }
    have rw "rperm lim0 R W D E" { assumption }
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } | arith } }
    have da "!j. j < n ==> D (a + j)" { apply stars_wr_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption }
    have ww "!j. j < 8 ==> W (a + i + j)" { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { apply da; arith } } }
    have wb "a + i + 8 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf = (if a + i + 8 <= WORD /\ (!j. j < 8 ==> W (a + i + j)) then Mach r z c (WADD p 4) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (a + i + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (a + i + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (a + i + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (a + i + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256)) nf vf else Mach r z c p h nf vf)" { apply written_access_8 >> assumption }
    have cd "a + i + 8 <= WORD /\ (!j. j < 8 ==> W (a + i + j))" { conjs >> assumption }
    have done "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (MOD (r t) WORD) 256)) (i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (i + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (i + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (i + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (i + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256)))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (a + i + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (a + i + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (a + i + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (a + i + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256))" { apply stars_wr8 >> assumption }
    have d0 "D (a + i)" { apply da; arith }
    have d1 "D (a + i + 1)" { have e "a + i + 1 = a + (i + 1)" { arith }; rewrite [e]; apply da; arith }
    have d2 "D (a + i + 2)" { have e "a + i + 2 = a + (i + 2)" { arith }; rewrite [e]; apply da; arith }
    have d3 "D (a + i + 3)" { have e "a + i + 3 = a + (i + 3)" { arith }; rewrite [e]; apply da; arith }
    have d4 "D (a + i + 4)" { have e "a + i + 4 = a + (i + 4)" { arith }; rewrite [e]; apply da; arith }
    have d5 "D (a + i + 5)" { have e "a + i + 5 = a + (i + 5)" { arith }; rewrite [e]; apply da; arith }
    have d6 "D (a + i + 6)" { have e "a + i + 6 = a + (i + 6)" { arith }; rewrite [e]; apply da; arith }
    have d7 "D (a + i + 7)" { have e "a + i + 7 = a + (i + 7)" { arith }; rewrite [e]; apply da; arith }
    exists "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (a + i + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (a + i + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (a + i + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (a + i + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256)" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, pe, written_div_2, written_div_3, written_div_4, written_div_5, written_div_6, written_div_7]
    conjs
    { have fit "MOD (r t) WORD = r t" { apply written_fit; apply h11 }; unfold_at done [ey, fit, written_div_2, written_div_3, written_div_4, written_div_5, written_div_6, written_div_7]; assumption }
    { intro
      have n0 "~(q = a + i)" { intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n1 "~(q = a + i + 1)" { intro; have e "q = a + i + 1" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n2 "~(q = a + i + 2)" { intro; have e "q = a + i + 2" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n3 "~(q = a + i + 3)" { intro; have e "q = a + i + 3" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n4 "~(q = a + i + 4)" { intro; have e "q = a + i + 4" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n5 "~(q = a + i + 5)" { intro; have e "q = a + i + 5" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n6 "~(q = a + i + 6)" { intro; have e "q = a + i + 6" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      have n7 "~(q = a + i + 7)" { intro; have e "q = a + i + 7" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd }
      simp [UPDATE_def, n0, n1, n2, n3, n4, n5, n6, n7] } } }
qed

theorem cs_write8_r: !k a n s i ys p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 3 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i (MOD (r t) 256)) (i + 1) (MOD (DIV (r t) 256) 256)) (i + 2) (MOD (DIV (r t) 65536) 256)) (i + 3) (MOD (DIV (r t) 16777216) 256)) (i + 4) (MOD (DIV (r t) 4294967296) 256)) (i + 5) (MOD (DIV (r t) 1099511627776) 256)) (i + 6) (MOD (DIV (r t) 281474976710656) 256)) (i + 7) (MOD (DIV (r t) 72057594037927936) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_write8_via_r "k" "a" "n" "s" "i" "ys" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 0 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_reverse8_r: !p1 f p d n r z c A Q lim0. f p = Ext (Dp1 1 3 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==>
  rtri f lim0 (cst p1 (UPDATE r d (packed_flip8 (r n))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 1 3 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (packed_flip8 (r n))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (aone 1 3 (aget 1 r n)) = UPDATE r d (packed_flip8 (r n))" { apply packed_rev_8 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2] } }
qed

theorem written_lane_2_0 [simp]: !v. MOD (packed_flip2 v) 256 = MOD (DIV v 256) 256
proof
  intro
  rewrite [written_reverse_2]
  simp
qed

theorem written_lane_2_1 [simp]: !v. MOD (DIV (packed_flip2 v) 256) 256 = MOD v 256
proof
  intro
  rewrite [written_reverse_2]
  simp
qed

theorem written_lane_4_0 [simp]: !v. MOD (packed_flip4 v) 256 = MOD (DIV v 16777216) 256
proof
  intro
  rewrite [written_reverse_4]
  simp
qed

theorem written_lane_4_1 [simp]: !v. MOD (DIV (packed_flip4 v) 256) 256 = MOD (DIV v 65536) 256
proof
  intro
  rewrite [written_reverse_4]
  simp
qed

theorem written_lane_4_2 [simp]: !v. MOD (DIV (packed_flip4 v) 65536) 256 = MOD (DIV v 256) 256
proof
  intro
  have convert "(DIV (packed_flip4 v) 65536) = (DIV (DIV (packed_flip4 v) 256) 256)" { rewrite [written_div_2] }
  rewrite [convert]
  rewrite [written_reverse_4]
  simp
qed

theorem written_lane_4_3 [simp]: !v. MOD (DIV (packed_flip4 v) 16777216) 256 = MOD v 256
proof
  intro
  have convert "(DIV (packed_flip4 v) 16777216) = (DIV (DIV (DIV (packed_flip4 v) 256) 256) 256)" { rewrite [written_div_2, written_div_3] }
  rewrite [convert]
  rewrite [written_reverse_4]
  simp
qed

theorem written_lane_8_0 [simp]: !v. MOD (packed_flip8 v) 256 = MOD (DIV v 72057594037927936) 256
proof
  intro
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_1 [simp]: !v. MOD (DIV (packed_flip8 v) 256) 256 = MOD (DIV v 281474976710656) 256
proof
  intro
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_2 [simp]: !v. MOD (DIV (packed_flip8 v) 65536) 256 = MOD (DIV v 1099511627776) 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 65536) = (DIV (DIV (packed_flip8 v) 256) 256)" { rewrite [written_div_2] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_3 [simp]: !v. MOD (DIV (packed_flip8 v) 16777216) 256 = MOD (DIV v 4294967296) 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 16777216) = (DIV (DIV (DIV (packed_flip8 v) 256) 256) 256)" { rewrite [written_div_2, written_div_3] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_4 [simp]: !v. MOD (DIV (packed_flip8 v) 4294967296) 256 = MOD (DIV v 16777216) 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 4294967296) = (DIV (DIV (DIV (DIV (packed_flip8 v) 256) 256) 256) 256)" { rewrite [written_div_2, written_div_3, written_div_4] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_5 [simp]: !v. MOD (DIV (packed_flip8 v) 1099511627776) 256 = MOD (DIV v 65536) 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 1099511627776) = (DIV (DIV (DIV (DIV (DIV (packed_flip8 v) 256) 256) 256) 256) 256)" { rewrite [written_div_2, written_div_3, written_div_4, written_div_5] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_6 [simp]: !v. MOD (DIV (packed_flip8 v) 281474976710656) 256 = MOD (DIV v 256) 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 281474976710656) = (DIV (DIV (DIV (DIV (DIV (DIV (packed_flip8 v) 256) 256) 256) 256) 256) 256)" { rewrite [written_div_2, written_div_3, written_div_4, written_div_5, written_div_6] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed

theorem written_lane_8_7 [simp]: !v. MOD (DIV (packed_flip8 v) 72057594037927936) 256 = MOD v 256
proof
  intro
  have convert "(DIV (packed_flip8 v) 72057594037927936) = (DIV (DIV (DIV (DIV (DIV (DIV (DIV (packed_flip8 v) 256) 256) 256) 256) 256) 256) 256)" { rewrite [written_div_2, written_div_3, written_div_4, written_div_5, written_div_6, written_div_7] }
  rewrite [convert]
  rewrite [written_reverse_8]
  simp
qed
