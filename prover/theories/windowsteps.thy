theorem window_byte: !xs k a n s j U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> j < n ==>
  (!q. h q < 256) ==> sq_at s j < 256
proof
  intro
  have rd "a + n < WORD /\ (D (a + j) \/ E (a + j)) /\ h (a + j) = sq_at s j" { apply stars_rd "xs" "k" "a" "n" "s" "j" "U" "V" "D" "E" "h" >> assumption }
  have hb "!q. h q < 256" { assumption }
  have b "h (a + j) < 256" { apply hb }
  cases rd; arith
qed

theorem window_at: !xs k a n s i j U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> i + j < n ==>
  h (a + i + j) = sq_at s (i + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + (i + j)) \/ E (a + (i + j))) /\ h (a + (i + j)) = sq_at s (i + j)" { apply stars_rd "xs" "k" "a" "n" "s" "i + j" "U" "V" "D" "E" "h" >> assumption }
  have e "a + i + j = a + (i + j)" { arith }
  rewrite [e]; cases rd; assumption
qed

theorem window_read: !xs k a n s i m U V D E h R W lim0. stars xs U V D E h ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> i + m <= n ==> rperm lim0 R W D E ==>
  (!j. j < m ==> lim0 (a + i + j)) ==> !j. j < m ==> R (a + i + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + (i + j)) \/ E (a + (i + j))) /\ h (a + (i + j)) = sq_at s (i + j)" { apply stars_rd "xs" "k" "a" "n" "s" "i + j" "U" "V" "D" "E" "h" >> { assumption | arith } }
  have li "!j. j < m ==> lim0 (a + i + j)" { assumption }
  have eq "a + i + j = a + (i + j)" { arith }
  apply rperm_read "lim0" "R" "W" "D" "E" >> { assumption | { apply li; assumption } | { rewrite [eq]; cases rd; assumption } }
qed

theorem cs_read2_via_r: !k a n s i p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 2 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (!j. j < 2 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 1) 1 t b (a + i) r r R W z c p h nf vf" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256 /\ sq_at s (i + 1) < 256"
  { intro
    have b0 "sq_at s i < 256" { apply window_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b1 "sq_at s (i + 1) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    conjs >> assumption }
  { intro
    apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))" "z" "c" "stars xs U V" >> { assumption | assumption | { apply nx; assumption } | {
    intro
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have q1 "h (a + i + 1) = sq_at s (i + 1)" { apply window_at "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have rr "!j. j < 2 ==> R (a + i + j)" { apply window_read "xs" "k" "a" "n" "s" "i" "2" "U" "V" "D" "E" "h" "R" "W" "lim0" >> assumption }
    have wb "a + i + 2 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 1) 1 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 1) 1 t b (a + i) r r R W z c p h nf vf = (if a + i + 2 <= WORD /\ (!j. j < 2 ==> R (a + i + j)) then Mach (UPDATE r t (h (a + i) + 256 * (h (a + i + 1)))) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply packed_access_2 >> assumption }
    have cd "a + i + 2 <= WORD /\ (!j. j < 2 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, q1, pe]
    assumption } } }
qed

theorem cs_read2_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 1 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 2 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (!j. j < 2 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1)))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read2_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 1 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_flip2_r: !b0 b1 p1 f p d n r z c A Q lim0. f p = Ext (Dp1 0 1 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1) ==> b0 < 256 ==> b1 < 256 ==>
  rtri f lim0 (cst p1 (UPDATE r d (b1 + 256 * (b0))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 0 1 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b1 + 256 * (b0))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 1 (aget 0 r n)) = UPDATE r d (packed_flip2 (r n))" { apply packed_rev_2 >> assumption }
    have eq "packed_flip2 (b0 + 256 * (b1)) = b1 + 256 * (b0)" { apply packed_flip_2 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed

theorem cs_read4_via_r: !k a n s i p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 4 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (!j. j < 4 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 2) 1 t b (a + i) r r R W z c p h nf vf" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256"
  { intro
    have b0 "sq_at s i < 256" { apply window_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b1 "sq_at s (i + 1) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b2 "sq_at s (i + 2) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b3 "sq_at s (i + 3) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    conjs >> assumption }
  { intro
    apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))" "z" "c" "stars xs U V" >> { assumption | assumption | { apply nx; assumption } | {
    intro
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have q1 "h (a + i + 1) = sq_at s (i + 1)" { apply window_at "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q2 "h (a + i + 2) = sq_at s (i + 2)" { apply window_at "xs" "k" "a" "n" "s" "i" "2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q3 "h (a + i + 3) = sq_at s (i + 3)" { apply window_at "xs" "k" "a" "n" "s" "i" "3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have rr "!j. j < 4 ==> R (a + i + j)" { apply window_read "xs" "k" "a" "n" "s" "i" "4" "U" "V" "D" "E" "h" "R" "W" "lim0" >> assumption }
    have wb "a + i + 4 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 2) 1 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 2) 1 t b (a + i) r r R W z c p h nf vf = (if a + i + 4 <= WORD /\ (!j. j < 4 ==> R (a + i + j)) then Mach (UPDATE r t (h (a + i) + 256 * (h (a + i + 1) + 256 * (h (a + i + 2) + 256 * (h (a + i + 3)))))) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply packed_access_4 >> assumption }
    have cd "a + i + 4 <= WORD /\ (!j. j < 4 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, q1, q2, q3, pe]
    assumption } } }
qed

theorem cs_read4_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 2 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 4 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (!j. j < 4 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3)))))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read4_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 2 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_flip4_r: !b0 b1 b2 b3 p1 f p d n r z c A Q lim0. f p = Ext (Dp1 0 2 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3))) ==> b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==>
  rtri f lim0 (cst p1 (UPDATE r d (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 0 2 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 0 r d (aone 0 2 (aget 0 r n)) = UPDATE r d (packed_flip4 (r n))" { apply packed_rev_4 >> assumption }
    have eq "packed_flip4 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3)))) = b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))" { apply packed_flip_4 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed

theorem cs_read8_via_r: !k a n s i p1 f p t b op r z c xs U V Q lim0. f p = op ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> tame op ==> i + 8 <= n ==> t < 31 ==> b < 31 ==>
  (!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf) ==>
  (!j. j < 8 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have step "!R W h nf vf. a + i < WORD ==> go op R W r z c p h nf vf = amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256"
  { intro
    have b0 "sq_at s i < 256" { apply window_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b1 "sq_at s (i + 1) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b2 "sq_at s (i + 2) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b3 "sq_at s (i + 3) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b4 "sq_at s (i + 4) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 4" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b5 "sq_at s (i + 5) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 5" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b6 "sq_at s (i + 6) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 6" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b7 "sq_at s (i + 7) < 256" { apply window_byte "xs" "k" "a" "n" "s" "i + 7" "U" "V" "D" "E" "h" >> { assumption | arith } }
    conjs >> assumption }
  { intro
    apply cst_go_r "f" "p" "op" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))" "z" "c" "stars xs U V" >> { assumption | assumption | { apply nx; assumption } | {
    intro
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have q1 "h (a + i + 1) = sq_at s (i + 1)" { apply window_at "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q2 "h (a + i + 2) = sq_at s (i + 2)" { apply window_at "xs" "k" "a" "n" "s" "i" "2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q3 "h (a + i + 3) = sq_at s (i + 3)" { apply window_at "xs" "k" "a" "n" "s" "i" "3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q4 "h (a + i + 4) = sq_at s (i + 4)" { apply window_at "xs" "k" "a" "n" "s" "i" "4" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q5 "h (a + i + 5) = sq_at s (i + 5)" { apply window_at "xs" "k" "a" "n" "s" "i" "5" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q6 "h (a + i + 6) = sq_at s (i + 6)" { apply window_at "xs" "k" "a" "n" "s" "i" "6" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q7 "h (a + i + 7) = sq_at s (i + 7)" { apply window_at "xs" "k" "a" "n" "s" "i" "7" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have rr "!j. j < 8 ==> R (a + i + j)" { apply window_read "xs" "k" "a" "n" "s" "i" "8" "U" "V" "D" "E" "h" "R" "W" "lim0" >> assumption }
    have wb "a + i + 8 <= WORD" { cases r0; arith }
    have g0 "go op R W r z c p h nf vf = amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf" { apply step; arith }
    have g1 "amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf = (if a + i + 8 <= WORD /\ (!j. j < 8 ==> R (a + i + j)) then Mach (UPDATE r t (h (a + i) + 256 * (h (a + i + 1) + 256 * (h (a + i + 2) + 256 * (h (a + i + 3) + 256 * (h (a + i + 4) + 256 * (h (a + i + 5) + 256 * (h (a + i + 6) + 256 * (h (a + i + 7)))))))))) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply packed_access_8 >> assumption }
    have cd "a + i + 8 <= WORD /\ (!j. j < 8 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, q1, q2, q3, q4, q5, q6, q7, pe]
    assumption } } }
qed

theorem cs_read8_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ext (Ldsr 3 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (!j. j < 8 ==> lim0 (a + i + j)) ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    rtri f lim0 (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_read8_via_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "Ext (Ldsr 3 1 t b x 3 0)" >> { assumption | assumption | assumption | { simp [tame_def] } | assumption | assumption | assumption | {
    intro
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> assumption }
    have po "pow2 0 = 1" { simp [pow2_def] }
    have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
    rewrite [go_def, ago_def, po, of, ad] } | assumption | assumption }
qed

theorem cs_flip8_r: !b0 b1 b2 b3 b4 b5 b6 b7 p1 f p d n r z c A Q lim0. f p = Ext (Dp1 1 3 d n) ==> WADD p 4 = p1 ==>
  d < 31 ==> n < 31 ==> r n = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7))))))) ==> b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  rtri f lim0 (cst p1 (UPDATE r d (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))))))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Ext (Dp1 1 3 d n)" "r" "z" "c" "A" "p1" "UPDATE r d (b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0))))))))" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"
    have u "aput 1 r d (aone 1 3 (aget 1 r n)) = UPDATE r d (packed_flip8 (r n))" { apply packed_rev_8 >> assumption }
    have eq "packed_flip8 (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) = b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * (b0)))))))" { apply packed_flip_8 >> assumption }
    rewrite [go_def, ago_def]; simp [u, h2, h5, eq] } }
qed
