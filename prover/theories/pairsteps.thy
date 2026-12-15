theorem pair_small: !v. v < WORD ==> MOD v WORD = v
proof
  intro; apply arith_mod "v" "WORD" "0" "v" >> { arith | assumption }
qed

theorem pair_pnth: !xs k a n s y. pnth xs k = Wmu a n s ==> pnth (pset xs k y) k = y
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Wmu a n s" { assumption }; unfold_at e [pnth_def]; simp_at h2 [] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, pnth_def, k0] }
    { have k0 "~(k = 0)" { assumption }
      have q "pnth (Pcons x0 x1) k = Wmu a n s" { assumption }
      have q1 "pnth x1 (DIFF k 1) = Wmu a n s" { simp_at q [pnth_def, k0]; assumption }
      have i "pnth (pset x1 (DIFF k 1) y) (DIFF k 1) = y" { apply h1 "DIFF k 1" "a" "n" "s" "y"; assumption }
      simp [pset_def, pnth_def, k0, i] } }
qed

theorem pair_pset: !xs k y w. pset (pset xs k y) k w = pset xs k w
proof
  apply pieces_induct
  { intro; simp [pset_def] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, k0] }
    { have k0 "~(k = 0)" { assumption }; have i "pset (pset x1 (DIFF k 1) y) (DIFF k 1) w = pset x1 (DIFF k 1) w" { apply h1 }; simp [pset_def, k0, i] } }
qed

theorem pair_addr_go: !d b x r R W z c p h nf vf. d < 31 ==> b < 31 ==> x < 31 ==> r b < WORD ==> r x < WORD ==> r b + 8 * r x < WORD ==>
  go (Ext (AddR 1 0 0 0 d b x 3)) R W r z c p h nf vf = Mach (UPDATE r d (r b + 8 * r x)) z c (WADD p 4) h nf vf
proof
  intro
  have dn "~(d = 31)" { arith }
  have bn "~(b = 31)" { arith }
  have xn "~(x = 31)" { arith }
  have mb "MOD (r b) WORD = r b" { apply pair_small; assumption }
  have mx "MOD (r x) WORD = r x" { apply pair_small; assumption }
  have m8 "MOD (r x * 8) WORD = 8 * r x" { apply arith_mod "r x * 8" "WORD" "0" "8 * r x" >> arith }
  have ms "MOD (r b + 8 * r x) WORD = r b + 8 * r x" { apply pair_small; assumption }
  have p3 "pow2 3 = 8" { simp [pow2_num] }
  rewrite [go_def, ago_def]
  simp [aadd_def, asum_def, ashift_def, aget_def, aput_def, alim_def, p3, dn, bn, xn, mb, mx, m8, ms]
qed

theorem pair_load_go: !t u b r R W z c p h nf vf A. t < 31 ==> u < 31 ==> b < 31 ==> r b = A ==> A < WORD ==>
  go (Ext (Ldp 2 1 t u b 0 0)) R W r z c p h nf vf =
  (if A + 16 <= WORD /\ (!j. j < 16 ==> R (A + j))
   then Mach (UPDATE (UPDATE r t (MOD (load 8 h A) WORD)) u (MOD (load 8 h (A + 8)) WORD)) z c (WADD p 4) h nf vf
   else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have un "~(u = 31)" { arith }
  have bn "~(b = 31)" { arith }
  have ba "r b = A" { assumption }
  have w0 "WADD A 0 = A" { apply wadd_small >> { arith | assumption } }
  rewrite [go_def, ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aldv_def, aput_def, alim_def, tn, un, bn, ba, w0]
qed

theorem pair_store_go: !t u b r R W z c p h nf vf A. t < 31 ==> u < 31 ==> b < 31 ==> r b = A ==> A < WORD ==> r t < WORD ==> r u < WORD ==>
  go (Ext (Ldp 2 0 t u b 0 0)) R W r z c p h nf vf =
  (if A + 16 <= WORD /\ (!j. j < 16 ==> W (A + j))
   then Mach r z c (WADD p 4) (store 8 (store 8 h A (r t)) (A + 8) (r u)) nf vf
   else Mach r z c p h nf vf)
proof
  intro
  have tn "~(t = 31)" { arith }
  have un "~(u = 31)" { arith }
  have bn "~(b = 31)" { arith }
  have ba "r b = A" { assumption }
  have w0 "WADD A 0 = A" { apply wadd_small >> { arith | assumption } }
  have mt "MOD (r t) WORD = r t" { apply pair_small; assumption }
  have mu "MOD (r u) WORD = r u" { apply pair_small; assumption }
  rewrite [go_def, ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aget_def, alim_def, tn, un, bn, ba, w0, mt, mu]
qed

theorem pair_spread: !(P:num -> bool) a i. (!j. j < 8 ==> P (a + 8 * i + j)) ==> (!j. j < 8 ==> P (a + 8 * (i + 1) + j)) ==>
  !j. j < 16 ==> P (a + 8 * i + j)
proof
  intro
  cases "j < 8"
  { apply h1; assumption }
  { have le "8 <= j" { arith }
    note d diff_spec "j" "8"
    have e "j = 8 + DIFF j 8" { apply d; assumption }
    have dl "DIFF j 8 < 8" { arith }
    have y "P (a + 8 * (i + 1) + DIFF j 8)" { apply h2; assumption }
    have f "a + 8 * (i + 1) + DIFF j 8 = a + 8 * i + j" { arith }
    unfold_at y [f]; assumption }
qed

theorem cs_elem: !k a n s p1 f p d b x r z c xs U V Q. f p = Ext (AddR 1 0 0 0 d b x 3) ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b = a ==> r x < n ==> d < 31 ==> b < 31 ==> x < 31 ==>
  tri f (cst p1 (UPDATE r d (a + 8 * r x)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s" { assumption }
  have ba "r b = a" { assumption }
  have xl "r x < n" { assumption }
  have dl "d < 31" { assumption }
  have bl "b < 31" { assumption }
  have xb "x < 31" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go "f" "p" "Ext (AddR 1 0 0 0 d b x 3)" "r" "z" "c" "stars xs U V" "p1" "UPDATE r d (a + 8 * r x)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * r x + j) \/ E (a + 8 * r x + j)) /\ load 8 h (a + 8 * r x) = sq_at s (r x)" { apply stars_rdq "xs" "k" "a" "n" "s" "r x" "U" "V" "D" "E" "h" >> assumption }
    have bw "r b < WORD" { apply rw }
    have xw "r x < WORD" { apply rw }
    have aw "r b + 8 * r x < WORD" { cases rd; arith }
    have g "go (Ext (AddR 1 0 0 0 d b x 3)) R W r z c p h nf vf = Mach (UPDATE r d (r b + 8 * r x)) z c (WADD p 4) h nf vf" { apply pair_addr_go >> assumption }
    exists "h" "nf" "vf"
    rewrite [g]
    unfold [ba, pe]
    simp []
    assumption } }
qed

theorem cs_ldp0: !k a n s i p1 f p t u b r z c xs U V Q. f p = Ext (Ldp 2 1 t u b 0 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b = a + 8 * i ==> i + 2 <= n ==> t < 31 ==> u < 31 ==> b < 31 ==>
  tri f (cst p1 (UPDATE (UPDATE r t (sq_at s i)) u (sq_at s (i + 1))) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s" { assumption }
  have ab "r b = a + 8 * i" { assumption }
  have ln "i + 2 <= n" { assumption }
  have tl "t < 31" { assumption }
  have ul "u < 31" { assumption }
  have bl "b < 31" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  apply cst_go "f" "p" "Ext (Ldp 2 1 t u b 0 0)" "r" "z" "c" "stars xs U V" "p1" "UPDATE (UPDATE r t (sq_at s i)) u (sq_at s (i + 1))" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have hb "!q. h q < 256" { assumption }
    have rw "rwperm R W D E" { assumption }
    have r0 "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have r1 "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * (i + 1) + j) \/ E (a + 8 * (i + 1) + j)) /\ load 8 h (a + 8 * (i + 1)) = sq_at s (i + 1)" { apply stars_rdq "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have o0 "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases r0; assumption }
    have o1 "!j. j < 8 ==> D (a + 8 * (i + 1) + j) \/ E (a + 8 * (i + 1) + j)" { cases r1; assumption }
    have d0 "!j. j < 8 ==> R (a + 8 * i + j)" { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply o0; assumption } } }
    have d1 "!j. j < 8 ==> R (a + 8 * (i + 1) + j)" { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply o1; assumption } } }
    have rr "!j. j < 16 ==> R (a + 8 * i + j)" { apply pair_spread >> assumption }
    have wb "a + 8 * i + 16 <= WORD" { cases r0; arith }
    have aw "a + 8 * i < WORD" { arith }
    have e1 "a + 8 * i + 8 = a + 8 * (i + 1)" { arith }
    have q0 "load 8 h (a + 8 * i) = sq_at s i" { cases r0; assumption }
    have q1 "load 8 h (a + 8 * (i + 1)) = sq_at s (i + 1)" { cases r1; assumption }
    have l0 "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have l1 "load 8 h (a + 8 * (i + 1)) < room 8" { apply load_less; assumption }
    have m0 "MOD (load 8 h (a + 8 * i)) WORD = sq_at s i" { rewrite [q0]; apply pair_small; unfold_at l0 [room_word, q0]; assumption }
    have m1 "MOD (load 8 h (a + 8 * i + 8)) WORD = sq_at s (i + 1)" { rewrite [e1, q1]; apply pair_small; unfold_at l1 [room_word, q1]; assumption }
    have g "go (Ext (Ldp 2 1 t u b 0 0)) R W r z c p h nf vf = (if a + 8 * i + 16 <= WORD /\ (!j. j < 16 ==> R (a + 8 * i + j)) then Mach (UPDATE (UPDATE r t (MOD (load 8 h (a + 8 * i)) WORD)) u (MOD (load 8 h (a + 8 * i + 8)) WORD)) z c (WADD p 4) h nf vf else Mach r z c p h nf vf)" { apply pair_load_go >> assumption }
    have n0 "MOD (sq_at s i) WORD = sq_at s i" { apply pair_small; unfold_at l0 [room_word, q0]; assumption }
    have n1 "MOD (sq_at s (i + 1)) WORD = sq_at s (i + 1)" { apply pair_small; unfold_at l1 [room_word, q1]; assumption }
    have cd "a + 8 * i + 16 <= WORD /\ (!j. j < 16 ==> R (a + 8 * i + j))" { conjs >> assumption }
    exists "h" "nf" "vf"
    rewrite [g]
    simp [cd, m0, m1, n0, n1, pe]
    assumption } }
qed

theorem cs_ldp: !k a n s i p1 f p t u b r z c xs U V Q. f p = Ext (Ldp 2 1 t u b 0 0) ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b = a + 8 * i ==> i + 2 <= n ==> t < 31 ==> u < 31 ==> b < 31 ==>
  (sq_at s i < WORD /\ sq_at s (i + 1) < WORD ==> tri f (cst p1 (UPDATE (UPDATE r t (sq_at s i)) u (sq_at s (i + 1))) z c (stars xs U V)) Q) ==>
  tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s" { assumption }
  have ln "i + 2 <= n" { assumption }
  have nx "sq_at s i < WORD /\ sq_at s (i + 1) < WORD ==> tri f (cst p1 (UPDATE (UPDATE r t (sq_at s i)) u (sq_at s (i + 1))) z c (stars xs U V)) Q" { assumption }
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD /\ sq_at s (i + 1) < WORD"
  { intro
    have r0 "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have r1 "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * (i + 1) + j) \/ E (a + 8 * (i + 1) + j)) /\ load 8 h (a + 8 * (i + 1)) = sq_at s (i + 1)" { apply stars_rdq "xs" "k" "a" "n" "s" "i + 1" "U" "V" "D" "E" "h" >> { assumption | arith } }
    have l0 "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have l1 "load 8 h (a + 8 * (i + 1)) < room 8" { apply load_less; assumption }
    have e0 "load 8 h (a + 8 * i) = sq_at s i" { cases r0; assumption }
    have e1 "load 8 h (a + 8 * (i + 1)) = sq_at s (i + 1)" { cases r1; assumption }
    unfold_at l0 [e0, room_word]
    unfold_at l1 [e1, room_word]
    conjs >> assumption }
  { intro; apply cs_ldp0 "k" "a" "n" "s" "i" "p1" "f" "p" "t" "u" "b" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_stp: !k a n s i ys p1 f p t u b r z c xs U V Q. f p = Ext (Ldp 2 0 t u b 0 0) ==> WADD p 4 = p1 ==>
  pnth xs k = Wmu a n s ==> r b = a + 8 * i ==> i + 2 <= n ==> t < 31 ==> u < 31 ==> b < 31 ==>
  pset xs k (Wmu a n (sq_put (sq_put s i (r t)) (i + 1) (r u))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Wmu a n s" { assumption }
  have ab "r b = a + 8 * i" { assumption }
  have ln "i + 2 <= n" { assumption }
  have tl "t < 31" { assumption }
  have ul "u < 31" { assumption }
  have bl "b < 31" { assumption }
  have pe "WADD p 4 = p1" { assumption }
  have ey "pset xs k (Wmu a n (sq_put (sq_put s i (r t)) (i + 1) (r u))) = ys" { assumption }
  apply cst_go "f" "p" "Ext (Ldp 2 0 t u b 0 0)" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have tw "r t < WORD" { apply rw }
    have uw "r u < WORD" { apply rw }
    have pm "rwperm R W D E" { assumption }
    have r0 "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } | arith } }
    have w1 "(!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { apply stars_wrq >> { assumption | arith } }
    have s1 "stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { cases w1; assumption }
    have c0 "!j. j < 8 ==> D (a + 8 * i + j)" { cases w1; assumption }
    have p1k "pnth (pset xs k (Wmu a n (sq_put s i (r t)))) k = Wmu a n (sq_put s i (r t))" { apply pair_pnth "xs" "k" "a" "n" "s"; assumption }
    have w2 "(!j. j < 8 ==> D (a + 8 * (i + 1) + j)) /\ stars (pset (pset xs k (Wmu a n (sq_put s i (r t)))) k (Wmu a n (sq_put (sq_put s i (r t)) (i + 1) (r u)))) U V D E (store 8 (store 8 h (a + 8 * i) (r t)) (a + 8 * (i + 1)) (r u))" { apply stars_wrq >> { assumption | arith } }
    have c1 "!j. j < 8 ==> D (a + 8 * (i + 1) + j)" { cases w2; assumption }
    have s2 "stars (pset (pset xs k (Wmu a n (sq_put s i (r t)))) k (Wmu a n (sq_put (sq_put s i (r t)) (i + 1) (r u)))) U V D E (store 8 (store 8 h (a + 8 * i) (r t)) (a + 8 * (i + 1)) (r u))" { cases w2; assumption }
    unfold_at s2 [pair_pset, ey]
    have dd "!j. j < 16 ==> D (a + 8 * i + j)" { apply pair_spread >> assumption }
    have ww "!j. j < 16 ==> W (a + 8 * i + j)" { intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply dd; assumption } } }
    have wb "a + 8 * i + 16 <= WORD" { cases r0; arith }
    have aw "a + 8 * i < WORD" { arith }
    have e1 "a + 8 * i + 8 = a + 8 * (i + 1)" { arith }
    have g "go (Ext (Ldp 2 0 t u b 0 0)) R W r z c p h nf vf = (if a + 8 * i + 16 <= WORD /\ (!j. j < 16 ==> W (a + 8 * i + j)) then Mach r z c (WADD p 4) (store 8 (store 8 h (a + 8 * i) (r t)) (a + 8 * i + 8) (r u)) nf vf else Mach r z c p h nf vf)" { apply pair_store_go >> assumption }
    have cd "a + 8 * i + 16 <= WORD /\ (!j. j < 16 ==> W (a + 8 * i + j))" { conjs >> assumption }
    exists "store 8 (store 8 h (a + 8 * i) (r t)) (a + 8 * (i + 1)) (r u)" "nf" "vf"
    conjs
    { rewrite [g]; simp [cd, e1, pe] }
    { assumption }
    { intro
      have k1 "store 8 (store 8 h (a + 8 * i) (r t)) (a + 8 * (i + 1)) (r u) q = store 8 h (a + 8 * i) (r t) q" { apply store_keep "D" >> assumption }
      have k0 "store 8 h (a + 8 * i) (r t) q = h q" { apply store_keep "D" >> assumption }
      rewrite [k1, k0] } } }
qed
