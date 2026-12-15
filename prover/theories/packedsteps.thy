theorem pset_back: !xs k. pset xs k (pnth xs k) = xs
proof
  apply pieces_induct
  { intro; simp [pset_def] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, pnth_def, k0] }
    { have k0 "~(k = 0)" { assumption }; have i "pset x1 (DIFF k 1) (pnth x1 (DIFF k 1)) = x1" { apply h1 }; simp [pset_def, pnth_def, k0, i] } }
qed

theorem pnth_pset_mu: !xs k a n s y. pnth xs k = Mu a n s ==> pnth (pset xs k y) k = y
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s" { assumption }; unfold_at e [pnth_def]; simp_at h2 [] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, pnth_def, k0] }
    { have k0 "~(k = 0)" { assumption }
      have q "pnth (Pcons x0 x1) k = Mu a n s" { assumption }
      have q1 "pnth x1 (DIFF k 1) = Mu a n s" { simp_at q [pnth_def, k0]; assumption }
      have i "pnth (pset x1 (DIFF k 1) y) (DIFF k 1) = y" { apply h1 "DIFF k 1" "a" "n" "s" "y"; assumption }
      simp [pset_def, pnth_def, k0, i] } }
qed

theorem pset_twice: !xs k y w. pset (pset xs k y) k w = pset xs k w
proof
  apply pieces_induct
  { intro; simp [pset_def] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, k0] }
    { have k0 "~(k = 0)" { assumption }; have i "pset (pset x1 (DIFF k 1) y) (DIFF k 1) w = pset x1 (DIFF k 1) w" { apply h1 }; simp [pset_def, k0, i] } }
qed

theorem stars_byte: !xs k a n s j U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> j < n ==>
  (!q. h q < 256) ==> sq_at s j < 256
proof
  intro
  have rd "a + n < WORD /\ (D (a + j) \/ E (a + j)) /\ h (a + j) = sq_at s j" { apply stars_rd "xs" "k" "a" "n" "s" "j" "U" "V" "D" "E" "h" >> assumption }
  have hb "!q. h q < 256" { assumption }
  have b "h (a + j) < 256" { apply hb }
  cases rd; arith
qed

theorem stars_at: !xs k a n s i j U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> i + j < n ==>
  h (a + i + j) = sq_at s (i + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + (i + j)) \/ E (a + (i + j))) /\ h (a + (i + j)) = sq_at s (i + j)" { apply stars_rd "xs" "k" "a" "n" "s" "i + j" "U" "V" "D" "E" "h" >> assumption }
  have e "a + i + j = a + (i + j)" { arith }
  rewrite [e]; cases rd; assumption
qed

theorem stars_rd_all: !xs k a n s U V D E h R W. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> rwperm R W D E ==>
  !j. j < n ==> R (a + j)
proof
  intro
  have rd "a + n < WORD /\ (D (a + j) \/ E (a + j)) /\ h (a + j) = sq_at s j" { apply stars_rd "xs" "k" "a" "n" "s" "j" "U" "V" "D" "E" "h" >> assumption }
  apply perm_read "R" "W" "D" "E" >> { assumption | { cases rd; assumption } }
qed

theorem stars_wr_all: !xs k a n s U V D E h. stars xs U V D E h ==> pnth xs k = Mu a n s ==>
  !j. j < n ==> D (a + j)
proof
  intro
  have y "D (a + j) /\ stars (pset xs k (Mu a n (sq_put s j 0))) U V D E (UPDATE h (a + j) 0)" { apply stars_wr >> assumption }
  cases y; assumption
qed

theorem cs_packed8_0: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \/ pnth xs k = Ro a n s" { assumption }
  have ab "r b + r x = a + i" { assumption }
  have ln "i + 8 <= n" { assumption }
  have tl "t < 31" { assumption }
  have bl "b < 31" { assumption }
  have xl "x < 31" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go "f" "p" "Ext (Ldsr 3 1 t b x 3 0)" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have st "stars xs U V D E h" { assumption }
    have hb "!q. h q < 256" { assumption }
    have rw "rwperm R W D E" { assumption }
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q0 "h (a + i) = sq_at s i" { cases r0; assumption }
    have q1 "h (a + i + 1) = sq_at s (i + 1)" { apply stars_at "xs" "k" "a" "n" "s" "i" "1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q2 "h (a + i + 2) = sq_at s (i + 2)" { apply stars_at "xs" "k" "a" "n" "s" "i" "2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q3 "h (a + i + 3) = sq_at s (i + 3)" { apply stars_at "xs" "k" "a" "n" "s" "i" "3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q4 "h (a + i + 4) = sq_at s (i + 4)" { apply stars_at "xs" "k" "a" "n" "s" "i" "4" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q5 "h (a + i + 5) = sq_at s (i + 5)" { apply stars_at "xs" "k" "a" "n" "s" "i" "5" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q6 "h (a + i + 6) = sq_at s (i + 6)" { apply stars_at "xs" "k" "a" "n" "s" "i" "6" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have q7 "h (a + i + 7) = sq_at s (i + 7)" { apply stars_at "xs" "k" "a" "n" "s" "i" "7" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have ra "!j. j < n ==> R (a + j)" { apply stars_rd_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" "R" "W" >> assumption }
    have rr "!j. j < 8 ==> R (a + i + j)" { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply ra; arith }
    have wb "a + i + 8 <= WORD" { cases r0; arith }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases r0; arith } } }
    have g0 "go (Ext (Ldsr 3 1 t b x 3 0)) R W r z c p h nf vf = amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf" {
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] }
    have g1 "amem (pow2 3) 1 t b (a + i) r r R W z c p h nf vf = (if a + i + 8 <= WORD /\ (!j. j < 8 ==> R (a + i + j)) then Mach (UPDATE r t (h (a + i) + 256 * (h (a + i + 1) + 256 * (h (a + i + 2) + 256 * (h (a + i + 3) + 256 * (h (a + i + 4) + 256 * (h (a + i + 5) + 256 * (h (a + i + 6) + 256 * (h (a + i + 7)))))))))) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply packed_access_8 >> assumption }
    have cd "a + i + 8 <= WORD /\ (!j. j < 8 ==> R (a + i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g0, g1]
    simp [cd, q0, q1, q2, q3, q4, q5, q6, q7, pe]
    assumption } }
qed

theorem cs_packed8: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 1 t b x 3 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  (sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==>
    tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \/ pnth xs k = Ro a n s" { assumption }
  have ln "i + 8 <= n" { assumption }
  have nx "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i + 256 * (sq_at s (i + 1) + 256 * (sq_at s (i + 2) + 256 * (sq_at s (i + 3) + 256 * (sq_at s (i + 4) + 256 * (sq_at s (i + 5) + 256 * (sq_at s (i + 6) + 256 * (sq_at s (i + 7)))))))))) z c (stars xs U V)) Q" { assumption }
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256 /\ sq_at s (i + 1) < 256 /\ sq_at s (i + 2) < 256 /\ sq_at s (i + 3) < 256 /\ sq_at s (i + 4) < 256 /\ sq_at s (i + 5) < 256 /\ sq_at s (i + 6) < 256 /\ sq_at s (i + 7) < 256"
  { intro
    have b0 "sq_at s i < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b1 "sq_at s (i + 1) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b2 "sq_at s (i + 2) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 2" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b3 "sq_at s (i + 3) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 3" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b4 "sq_at s (i + 4) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 4" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b5 "sq_at s (i + 5) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 5" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b6 "sq_at s (i + 6) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 6" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have b7 "sq_at s (i + 7) < 256" { apply stars_byte "xs" "k" "a" "n" "s" "i + 7" "U" "V" "D" "E" "h" >> { assumption | arith } }
    conjs >> assumption }
  { intro; apply cs_packed8_0 "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem stars_wr_next: !xs k a n s s1 j q v U V D E h. stars (pset xs k (Mu a n s1)) U V D E h ==> pnth xs k = Mu a n s ==> j < n ==> a + j = q ==>
  stars (pset xs k (Mu a n (sq_put s1 j v))) U V D E (UPDATE h q v)
proof
  intro
  have pn "pnth (pset xs k (Mu a n s1)) k = Mu a n s1" { apply pnth_pset_mu "xs" "k" "a" "n" "s"; assumption }
  have w "D (a + j) /\ stars (pset (pset xs k (Mu a n s1)) k (Mu a n (sq_put s1 j v))) U V D E (UPDATE h (a + j) v)" { apply stars_wr >> assumption }
  have e "a + j = q" { assumption }
  have w2 "stars (pset (pset xs k (Mu a n s1)) k (Mu a n (sq_put s1 j v))) U V D E (UPDATE h (a + j) v)" { cases w; assumption }
  unfold_at w2 [pset_twice, e]; assumption
qed

theorem stars_wr8: !xs k a n s i v0 v1 v2 v3 v4 v5 v6 v7 U V D E h. stars xs U V D E h ==> pnth xs k = Mu a n s ==> i + 8 <= n ==>
  stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6) (a + i + 7) v7)
proof
  intro
  have pk "pnth xs k = Mu a n s" { assumption }
  have e "pset xs k (Mu a n s) = xs" { have q "pset xs k (pnth xs k) = xs" { apply pset_back }; unfold_at q [pk]; assumption }
  have t0 "stars (pset xs k (Mu a n s)) U V D E h" { rewrite [e]; assumption }
  have t1 "stars (pset xs k (Mu a n (sq_put s i v0))) U V D E (UPDATE h (a + i) v0)" { apply stars_wr_next "xs" "k" "a" "n" "s" "s" "i" "a + i" "v0" "U" "V" "D" "E" "h" >> { assumption | arith } }
  have t2 "stars (pset xs k (Mu a n (sq_put (sq_put s i v0) (i + 1) v1))) U V D E (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put s i v0" "i + 1" "a + i + 1" "v1" "U" "V" "D" "E" "UPDATE h (a + i) v0" >> { assumption | arith } }
  have t3 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2))) U V D E (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put s i v0) (i + 1) v1" "i + 2" "a + i + 2" "v2" "U" "V" "D" "E" "UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1" >> { assumption | arith } }
  have t4 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2" "i + 3" "a + i + 3" "v3" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2" >> { assumption | arith } }
  have t5 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3" "i + 4" "a + i + 4" "v4" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3" >> { assumption | arith } }
  have t6 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4" "i + 5" "a + i + 5" "v5" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4" >> { assumption | arith } }
  have t7 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5" "i + 6" "a + i + 6" "v6" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5" >> { assumption | arith } }
  have t8 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6) (a + i + 7) v7)" { apply stars_wr_next "xs" "k" "a" "n" "s" "sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6" "i + 7" "a + i + 7" "v7" "U" "V" "D" "E" "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6" >> { assumption | arith } }
  assumption
qed

theorem cs_store8: !k a n s i v0 v1 v2 v3 v4 v5 v6 v7 ys p1 f p t b x r z c xs U V Q. f p = Ext (Ldsr 3 0 t b x 3 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i + 8 <= n ==> t < 31 ==> b < 31 ==> x < 31 ==>
  r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7))))))) ==>
  v0 < 256 ==> v1 < 256 ==> v2 < 256 ==> v3 < 256 ==> v4 < 256 ==> v5 < 256 ==> v6 < 256 ==> v7 < 256 ==>
  pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s" { assumption }
  have ab "r b + r x = a + i" { assumption }
  have ln "i + 8 <= n" { assumption }
  have tl "t < 31" { assumption }
  have bl "b < 31" { assumption }
  have xl "x < 31" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  have rv "r t = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * (v7)))))))" { assumption }
  have c0 "v0 < 256" { assumption }
  have c1 "v1 < 256" { assumption }
  have c2 "v2 < 256" { assumption }
  have c3 "v3 < 256" { assumption }
  have c4 "v4 < 256" { assumption }
  have c5 "v5 < 256" { assumption }
  have c6 "v6 < 256" { assumption }
  have c7 "v7 < 256" { assumption }
  have ey "pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7)) = ys" { assumption }
  apply cst_go "f" "p" "Ext (Ldsr 3 0 t b x 3 0)" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have st "stars xs U V D E h" { assumption }
    have rw "rwperm R W D E" { assumption }
    have r0 "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } | arith } }
    have da "!j. j < n ==> D (a + j)" { apply stars_wr_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption }
    have ww "!j. j < 8 ==> W (a + i + j)" { intro; have e "a + i + j = a + (i + j)" { arith }; rewrite [e]; apply perm_write "R" "W" "D" "E" >> { assumption | { apply da; arith } } }
    have wb "a + i + 8 <= WORD" { cases r0; arith }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases r0; arith } } }
    have g0 "go (Ext (Ldsr 3 0 t b x 3 0)) R W r z c p h nf vf = amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf" {
      have po "pow2 0 = 1" { simp [pow2_def] }
      have of "WADD (r b) (MOD (aext 3 (aget 1 r x) * 1) WORD) = WADD (r b) (r x)" { apply packed_offset; assumption }
      rewrite [go_def, ago_def, po, of, ad] }
    have g1 "amem (pow2 3) 0 t b (a + i) r r R W z c p h nf vf = (if a + i + 8 <= WORD /\ (!j. j < 8 ==> W (a + i + j)) then Mach r z c (WADD p 4) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) (MOD (MOD (r t) WORD) 256)) (a + i + 1) (MOD (DIV (MOD (r t) WORD) 256) 256)) (a + i + 2) (MOD (DIV (DIV (MOD (r t) WORD) 256) 256) 256)) (a + i + 3) (MOD (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256)) (a + i + 4) (MOD (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256)) (a + i + 5) (MOD (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256)) (a + i + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256)) (a + i + 7) (MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV (MOD (r t) WORD) 256) 256) 256) 256) 256) 256) 256) 256)) nf vf else Mach r z c p h nf vf)" { apply written_access_8 >> assumption }
    have fw "MOD (v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))))) WORD = v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))))" { apply written_fit; unfold [WORD_def]; arith }
    have l0 "MOD (v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))))) 256 = v0" { apply written_low; assumption }
    have u0 "DIV (v0 + 256 * (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))))) 256 = v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))))" { apply written_high; assumption }
    have l1 "MOD (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))))) 256 = v1" { apply written_low; assumption }
    have u1 "DIV (v1 + 256 * (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))))) 256 = v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))" { apply written_high; assumption }
    have l2 "MOD (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))) 256 = v2" { apply written_low; assumption }
    have u2 "DIV (v2 + 256 * (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))))) 256 = v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))" { apply written_high; assumption }
    have l3 "MOD (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))) 256 = v3" { apply written_low; assumption }
    have u3 "DIV (v3 + 256 * (v4 + 256 * (v5 + 256 * (v6 + 256 * v7)))) 256 = v4 + 256 * (v5 + 256 * (v6 + 256 * v7))" { apply written_high; assumption }
    have l4 "MOD (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))) 256 = v4" { apply written_low; assumption }
    have u4 "DIV (v4 + 256 * (v5 + 256 * (v6 + 256 * v7))) 256 = v5 + 256 * (v6 + 256 * v7)" { apply written_high; assumption }
    have l5 "MOD (v5 + 256 * (v6 + 256 * v7)) 256 = v5" { apply written_low; assumption }
    have u5 "DIV (v5 + 256 * (v6 + 256 * v7)) 256 = v6 + 256 * v7" { apply written_high; assumption }
    have l6 "MOD (v6 + 256 * v7) 256 = v6" { apply written_low; assumption }
    have u6 "DIV (v6 + 256 * v7) 256 = v7" { apply written_high; assumption }
    have l7 "MOD v7 256 = v7" { apply arith_mod "v7" "256" "0" "v7" >> arith }
    have cd "a + i + 8 <= WORD /\ (!j. j < 8 ==> W (a + i + j))" { conjs >> assumption }
    have mm "go (Ext (Ldsr 3 0 t b x 3 0)) R W r z c p h nf vf = Mach r z c p1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6) (a + i + 7) v7) nf vf" {
      rewrite [g0, g1, rv]; rewrite [fw]; rewrite [l0, u0]; rewrite [l1, u1]; rewrite [l2, u2]; rewrite [l3, u3]; rewrite [l4, u4]; rewrite [l5, u5]; rewrite [l6, u6]; rewrite [l7]
      simp [cd, pe] }
    have s8 "stars (pset xs k (Mu a n (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put (sq_put s i v0) (i + 1) v1) (i + 2) v2) (i + 3) v3) (i + 4) v4) (i + 5) v5) (i + 6) v6) (i + 7) v7))) U V D E (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6) (a + i + 7) v7)" { apply stars_wr8 >> assumption }
    have d0 "D (a + i)" { apply da; arith }
    have d1 "D (a + i + 1)" { have e "a + i + 1 = a + (i + 1)" { arith }; rewrite [e]; apply da; arith }
    have d2 "D (a + i + 2)" { have e "a + i + 2 = a + (i + 2)" { arith }; rewrite [e]; apply da; arith }
    have d3 "D (a + i + 3)" { have e "a + i + 3 = a + (i + 3)" { arith }; rewrite [e]; apply da; arith }
    have d4 "D (a + i + 4)" { have e "a + i + 4 = a + (i + 4)" { arith }; rewrite [e]; apply da; arith }
    have d5 "D (a + i + 5)" { have e "a + i + 5 = a + (i + 5)" { arith }; rewrite [e]; apply da; arith }
    have d6 "D (a + i + 6)" { have e "a + i + 6 = a + (i + 6)" { arith }; rewrite [e]; apply da; arith }
    have d7 "D (a + i + 7)" { have e "a + i + 7 = a + (i + 7)" { arith }; rewrite [e]; apply da; arith }
    exists "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (a + i) v0) (a + i + 1) v1) (a + i + 2) v2) (a + i + 3) v3) (a + i + 4) v4) (a + i + 5) v5) (a + i + 6) v6) (a + i + 7) v7" "nf" "vf"
    conjs
    { assumption }
    { unfold_at s8 [ey]; assumption }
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
