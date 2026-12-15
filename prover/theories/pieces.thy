theorem stars_tail: !m xs ys U V D E h. (!D E. stars xs U V D E h ==> stars ys U V D E h) ==> stars (Pcons m xs) U V D E h ==> stars (Pcons m ys) U V D E h
proof
  intro
  have a "stars (Pcons m xs) U V D E h" { assumption }
  have i "!D E. stars xs U V D E h ==> stars ys U V D E h" { assumption }
  rewrite [stars_cons]; unfold_at a [stars_cons]
  apply star_comm; apply star_mono "stars xs U V" >> { { intro; apply i; assumption } | { apply star_comm; assumption } }
qed

theorem stars_front: !xs ys ws U V D E h. (!D E. stars xs U V D E h ==> stars ys U V D E h) ==> stars (pcat xs ws) U V D E h ==> stars (pcat ys ws) U V D E h
proof
  intro
  have a "stars (pcat xs ws) U V D E h" { assumption }
  have i "!D E. stars xs U V D E h ==> stars ys U V D E h" { assumption }
  rewrite [stars_pcat]; unfold_at a [stars_pcat]
  apply star_mono "stars xs U V" >> { { intro; apply i; assumption } | assumption }
qed

theorem cs_mem: !f p r z c A B Q. (!D E h. A D E h ==> B D E h) ==> tri f (cst p r z c B) Q ==> tri f (cst p r z c A) Q
proof
  intro
  have i "!D E h. A D E h ==> B D E h" { assumption }
  apply tri_conseq "f" "cst p r z c B" "Q" >> { assumption | { intro; unfold_at h3 [cst_def]; unfold [cst_def]; conjs >> { assumption | { apply i; assumption } } } | { intro; assumption } }
qed

theorem rng_split3: !b n a l. a + l <= n ==> cup (rng b n) nob = cup (rng (b + a) l) (cup (rng b a) (cup (rng (b + (a + l)) (DIFF n (a + l))) nob))
proof
  intro; ext; rewrite [cup_at, rng_at, nob_def]; simp []; split
  { intro; cases "x < b + a" { right; left; conjs >> arith } { cases "x < b + (a + l)" { left; conjs >> arith } { right; right; conjs >> { diffs; arith } } } }
  { intro; diffs; auto }
qed


theorem mu_split3: !b n s a l U V D E h. a + l <= n ==> stars (Pcons (Mu b n s) Pend) U V D E h ==>
  stars (Pcons (Mu (b + a) l (sq_sub s a (a + l))) (Pcons (Mu b a (sq_sub s 0 a)) (Pcons (Mu (b + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))) U V D E h
proof
  intro
  have st "stars (Pcons (Mu b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def]
  have rs "!i. i < n ==> U (b + i) /\ h (b + i) = sq_at s i" { assumption }
  have vs "!i. i < n ==> (V:num -> bool) (b + i)" { assumption }
  have ln "sq_len s = n" { assumption }
  have dd "D = cup (rng b n) nob" { assumption }
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def, sq_len_sub, sq_at_sub]
  simp []
  conjs
  { apply rng_split3; assumption }
  { simp [cup_nob] }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + (a + i)) /\ h (b + (a + i)) = sq_at s (a + i)" { apply rs; arith }; have c "i < DIFF (a + l) a" { diffs; arith }; have e "b + a + i = b + (a + i)" { arith }; simp [c, e]; assumption }
  { intro; have e "b + a + i = b + (a + i)" { arith }; rewrite [e]; apply vs; arith }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + i) /\ h (b + i) = sq_at s i" { apply rs; arith }; have c "i < DIFF a 0" { diffs; arith }; simp [c]; assumption }
  { intro; apply vs; arith }
  { diffs; arith }
  { intro; have r "U (b + (a + l + i)) /\ h (b + (a + l + i)) = sq_at s (a + l + i)" { apply rs; diffs; arith }; have e "b + (a + l) + i = b + (a + l + i)" { arith }; simp [e]; assumption }
  { intro; have e "b + (a + l) + i = b + (a + l + i)" { arith }; rewrite [e]; apply vs; diffs; arith }
  { unfold [afar_def]; intro; arith }
  { unfold [afar_def]; intro; arith }
  { unfold [afar_def]; intro; arith }
qed

theorem mu_join3: !b n a l s1 s2 s3 U V D E h. a + l <= n ==>
  stars (Pcons (Mu (b + a) l s2) (Pcons (Mu b a s1) (Pcons (Mu (b + (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h ==>
  stars (Pcons (Mu b n (sq_cat s1 (sq_cat s2 s3))) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Mu (b + a) l s2) (Pcons (Mu b a s1) (Pcons (Mu (b + (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def, sq_len_cat, sq_at_cat]
  simp []
  conjs
  { have e "cup (rng b n) nob = cup (rng (b + a) l) (cup (rng b a) (cup (rng (b + (a + l)) (DIFF n (a + l))) nob))" { apply rng_split3; assumption }; rewrite [e] }
  { simp [cup_nob] }
  { diffs; arith }
  { diffs; arith }
  { intro; cases "i < a"
    { have c "i < a" { assumption }; simp [c]; apply h11; assumption }
    { have c "~(i < a)" { assumption }; simp [c]; cases "DIFF i a < l"
      { have d "DIFF i a < l" { assumption }; simp [d]; have r "U (b + a + DIFF i a) /\ h (b + a + DIFF i a) = sq_at s2 (DIFF i a)" { apply h7; assumption }; have e "b + a + DIFF i a = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption }
      { have d "~(DIFF i a < l)" { assumption }; simp [d]; have r "U (b + (a + l) + DIFF (DIFF i a) l) /\ h (b + (a + l) + DIFF (DIFF i a) l) = sq_at s3 (DIFF (DIFF i a) l)" { apply h15; diffs; arith }; have e "b + (a + l) + DIFF (DIFF i a) l = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption } } }
  { intro; cases "i < a"
    { apply h12; assumption }
    { cases "i < a + l"
      { have r "(V:num -> bool) (b + a + DIFF i a)" { apply h8; diffs; arith }; have e "b + a + DIFF i a = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption }
      { have r "(V:num -> bool) (b + (a + l) + DIFF i (a + l))" { apply h16; diffs; arith }; have e "b + (a + l) + DIFF i (a + l) = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption } } }
qed

theorem cs_lift: !xs zs m ys f p r z c U V Q. (!D E h. stars xs U V D E h ==> stars zs U V D E h) ==> tri f (cst p r z c (stars (Pcons m (pcat zs ys)) U V)) Q ==> tri f (cst p r z c (stars (Pcons m (pcat xs ys)) U V)) Q
proof
  intro
  have i "!D E h. stars xs U V D E h ==> stars zs U V D E h" { assumption }
  apply cs_mem "f" "p" "r" "z" "c" "stars (Pcons m (pcat xs ys)) U V" "stars (Pcons m (pcat zs ys)) U V" "Q" >> { assumption | { intro; apply stars_tail "m" "pcat xs ys" >> { assumption | { intro; apply stars_front "xs" >> { assumption | { intro; apply i; assumption } } } } } }
qed

theorem rng_split2: !b n l. l <= n ==> cup (rng b n) nob = cup (rng b l) (cup (rng (b + l) (DIFF n l)) nob)
proof
  intro; ext; rewrite [cup_at, rng_at, nob_def]; simp []; split
  { intro; cases "x < b + l" { left; conjs >> arith } { right; conjs >> { diffs; arith } } }
  { intro; diffs; auto }
qed

theorem mu_split2: !b n s l U V D E h. l <= n ==> stars (Pcons (Mu b n s) Pend) U V D E h ==>
  stars (Pcons (Mu b l (sq_sub s 0 l)) (Pcons (Mu (b + l) (DIFF n l) (sq_sub s l n)) Pend)) U V D E h
proof
  intro
  have st "stars (Pcons (Mu b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def]
  have rs "!i. i < n ==> U (b + i) /\ h (b + i) = sq_at s i" { assumption }
  have vs "!i. i < n ==> (V:num -> bool) (b + i)" { assumption }
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def, sq_len_sub, sq_at_sub]
  simp []
  conjs
  { apply rng_split2; assumption }
  { simp [cup_nob] }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + i) /\ h (b + i) = sq_at s i" { apply rs; arith }; have c "i < DIFF l 0" { diffs; arith }; simp [c]; assumption }
  { intro; apply vs; arith }
  { diffs; arith }
  { intro; have r "U (b + (l + i)) /\ h (b + (l + i)) = sq_at s (l + i)" { apply rs; diffs; arith }; have e "b + l + i = b + (l + i)" { arith }; simp [e]; assumption }
  { intro; have e "b + l + i = b + (l + i)" { arith }; rewrite [e]; apply vs; diffs; arith }
  { unfold [afar_def]; intro; arith }
qed

theorem mu_join2: !b n l s1 s2 U V D E h. l <= n ==>
  stars (Pcons (Mu b l s1) (Pcons (Mu (b + l) (DIFF n l) s2) Pend)) U V D E h ==>
  stars (Pcons (Mu b n (sq_cat s1 s2)) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Mu b l s1) (Pcons (Mu (b + l) (DIFF n l) s2) Pend)) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def, sq_len_cat, sq_at_cat]
  simp []
  conjs
  { have e "cup (rng b n) nob = cup (rng b l) (cup (rng (b + l) (DIFF n l)) nob)" { apply rng_split2; assumption }; rewrite [e] }
  { simp [cup_nob] }
  { diffs; arith }
  { diffs; arith }
  { intro; cases "i < l"
    { have c "i < l" { assumption }; simp [c]; apply h7; assumption }
    { have c "~(i < l)" { assumption }; simp [c]; have r "U (b + l + DIFF i l) /\ h (b + l + DIFF i l) = sq_at s2 (DIFF i l)" { apply h11; diffs; arith }; have e "b + l + DIFF i l = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption } }
  { intro; cases "i < l"
    { apply h8; assumption }
    { have r "(V:num -> bool) (b + l + DIFF i l)" { apply h12; diffs; arith }; have e "b + l + DIFF i l = b + i" { diffs; arith }; simp_at r [e]; assumption } }
qed

theorem ro_split2: !b n s l U V D E h. l <= n ==> stars (Pcons (Ro b n s) Pend) U V D E h ==>
  stars (Pcons (Ro b l (sq_sub s 0 l)) (Pcons (Ro (b + l) (DIFF n l) (sq_sub s l n)) Pend)) U V D E h
proof
  intro
  have st "stars (Pcons (Ro b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def]
  have rs "!i. i < n ==> U (b + i) /\ h (b + i) = sq_at s i" { assumption }
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def, sq_len_sub, sq_at_sub]
  simp []
  conjs
  { simp [cup_nob] }
  { apply rng_split2; assumption }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + i) /\ h (b + i) = sq_at s i" { apply rs; arith }; have c "i < DIFF l 0" { diffs; arith }; simp [c]; assumption }
  { diffs; arith }
  { intro; have r "U (b + (l + i)) /\ h (b + (l + i)) = sq_at s (l + i)" { apply rs; diffs; arith }; have e "b + l + i = b + (l + i)" { arith }; simp [e]; assumption }
qed

theorem ro_join2: !b n l s1 s2 U V D E h. l <= n ==>
  stars (Pcons (Ro b l s1) (Pcons (Ro (b + l) (DIFF n l) s2) Pend)) U V D E h ==>
  stars (Pcons (Ro b n (sq_cat s1 s2)) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Ro b l s1) (Pcons (Ro (b + l) (DIFF n l) s2) Pend)) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def, sq_len_cat, sq_at_cat]
  simp []
  conjs
  { simp [cup_nob] }
  { have e "cup (rng b n) nob = cup (rng b l) (cup (rng (b + l) (DIFF n l)) nob)" { apply rng_split2; assumption }; rewrite [e] }
  { diffs; arith }
  { diffs; arith }
  { intro; cases "i < l"
    { have c "i < l" { assumption }; simp [c]; apply h7; assumption }
    { have c "~(i < l)" { assumption }; simp [c]; have r "U (b + l + DIFF i l) /\ h (b + l + DIFF i l) = sq_at s2 (DIFF i l)" { apply h10; diffs; arith }; have e "b + l + DIFF i l = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption } }
qed

theorem cs_mu_split2: !x n s l m ys f p r z c U V Q. l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Mu x n s) Pend" "Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply mu_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join2: !x n l s1 s2 m ys f p r z c U V Q. l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)" "Pcons (Mu x n (sq_cat s1 s2)) Pend" >> { { intro; apply mu_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_split2: !x n s l m ys f p r z c U V Q. l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Ro x n s) Pend" "Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply ro_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join2: !x n l s1 s2 m ys f p r z c U V Q. l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)" "Pcons (Ro x n (sq_cat s1 s2)) Pend" >> { { intro; apply ro_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_split3: !x n s a l m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Mu x n s) Pend" "Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply mu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join3: !x n a l s1 s2 s3 m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply mu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem ro_split3: !b n s a l U V D E h. a + l <= n ==> stars (Pcons (Ro b n s) Pend) U V D E h ==>
  stars (Pcons (Ro (b + a) l (sq_sub s a (a + l))) (Pcons (Ro b a (sq_sub s 0 a)) (Pcons (Ro (b + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))) U V D E h
proof
  intro
  have st "stars (Pcons (Ro b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def]
  have rs "!i. i < n ==> U (b + i) /\ h (b + i) = sq_at s i" { assumption }
  have ln "sq_len s = n" { assumption }
  have dd "E = cup (rng b n) nob" { assumption }
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def, sq_len_sub, sq_at_sub]
  simp []
  conjs
  { simp [cup_nob] }
  { apply rng_split3; assumption }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + (a + i)) /\ h (b + (a + i)) = sq_at s (a + i)" { apply rs; arith }; have c "i < DIFF (a + l) a" { diffs; arith }; have e "b + a + i = b + (a + i)" { arith }; simp [c, e]; assumption }
  { diffs; arith }
  { arith }
  { intro; have r "U (b + i) /\ h (b + i) = sq_at s i" { apply rs; arith }; have c "i < DIFF a 0" { diffs; arith }; simp [c]; assumption }
  { diffs; arith }
  { intro; have r "U (b + (a + l + i)) /\ h (b + (a + l + i)) = sq_at s (a + l + i)" { apply rs; diffs; arith }; have e "b + (a + l) + i = b + (a + l + i)" { arith }; simp [e]; assumption }
qed

theorem ro_join3: !b n a l s1 s2 s3 U V D E h. a + l <= n ==>
  stars (Pcons (Ro (b + a) l s2) (Pcons (Ro b a s1) (Pcons (Ro (b + (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h ==>
  stars (Pcons (Ro b n (sq_cat s1 (sq_cat s2 s3))) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Ro (b + a) l s2) (Pcons (Ro b a s1) (Pcons (Ro (b + (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, reads_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def, sq_len_cat, sq_at_cat]
  simp []
  conjs
  { simp [cup_nob] }
  { have e "cup (rng b n) nob = cup (rng (b + a) l) (cup (rng b a) (cup (rng (b + (a + l)) (DIFF n (a + l))) nob))" { apply rng_split3; assumption }; rewrite [e] }
  { diffs; arith }
  { diffs; arith }
  { intro; cases "i < a"
    { have c "i < a" { assumption }; simp [c]; apply h10; assumption }
    { have c "~(i < a)" { assumption }; simp [c]; cases "DIFF i a < l"
      { have d "DIFF i a < l" { assumption }; simp [d]; have r "U (b + a + DIFF i a) /\ h (b + a + DIFF i a) = sq_at s2 (DIFF i a)" { apply h7; assumption }; have e "b + a + DIFF i a = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption }
      { have d "~(DIFF i a < l)" { assumption }; simp [d]; have r "U (b + (a + l) + DIFF (DIFF i a) l) /\ h (b + (a + l) + DIFF (DIFF i a) l) = sq_at s3 (DIFF (DIFF i a) l)" { apply h13; diffs; arith }; have e "b + (a + l) + DIFF (DIFF i a) l = b + i" { diffs; arith }; simp_at r [e]; conjs >> assumption } } }
qed

theorem rng_wsplit3: !b n a l. a + l <= n ==> cup (rng b (8 * n)) nob = cup (rng (b + 8 * a) (8 * l)) (cup (rng b (8 * a)) (cup (rng (b + 8 * (a + l)) (8 * DIFF n (a + l))) nob))
proof
  intro; ext; rewrite [cup_at, rng_at, nob_def]; simp []; split
  { intro; cases "x < b + 8 * a" { right; left; conjs >> arith } { cases "x < b + 8 * (a + l)" { left; conjs >> arith } { right; right; conjs >> { diffs; arith } } } }
  { intro; diffs; auto }
qed

theorem wmu_split3: !b n s a l U V D E h. a + l <= n ==> stars (Pcons (Wmu b n s) Pend) U V D E h ==>
  stars (Pcons (Wmu (b + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu b a (sq_sub s 0 a)) (Pcons (Wmu (b + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))) U V D E h
proof
  intro
  have st "stars (Pcons (Wmu b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, readq_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, readq_def, sq_len_sub, sq_at_sub]
  simp []
  conjs
  { apply rng_wsplit3; assumption }
  { simp [cup_nob] }
  { diffs; arith }
  { arith }
  { intro; apply h7; arith }
  { intro; have r "load 8 h (b + 8 * (a + i)) = sq_at s (a + i)" { apply h8; arith }; have c "i < DIFF (a + l) a" { diffs; arith }; have e "b + 8 * a + 8 * i = b + 8 * (a + i)" { arith }; simp [c, e]; assumption }
  { intro; apply h9; arith }
  { diffs; arith }
  { arith }
  { intro; apply h7; arith }
  { intro; have r "load 8 h (b + 8 * i) = sq_at s i" { apply h8; arith }; have c "i < DIFF a 0" { diffs; arith }; simp [c]; assumption }
  { intro; apply h9; arith }
  { diffs; arith }
  { intro; apply h7; diffs; arith }
  { intro; have r "load 8 h (b + 8 * (a + l + i)) = sq_at s (a + l + i)" { apply h8; diffs; arith }; have e "b + 8 * (a + l) + 8 * i = b + 8 * (a + l + i)" { arith }; simp [e]; assumption }
  { intro; apply h9; diffs; arith }
  { unfold [afar_def]; intro; arith }
  { unfold [afar_def]; intro; arith }
  { unfold [afar_def]; intro; arith }
qed

theorem wmu_bytes: !b n s U V D E h. stars (Pcons (Wmu b n s) Pend) U V D E h ==> stars (Pcons (Mu b (8 * n) (sq_of (8 * n) (\i. h (b + i)))) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Wmu b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, readq_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, reads_def]
  simp []
  conjs >> { assumption | { intro; apply h6; arith } | { intro; apply h8; arith } }
qed

theorem cs_wbytes: !x k w m ys f p r z c U V Q. (!t. tri f (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q) ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have hh "!t. tri f (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q" { assumption }
  have te "tri f (sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))) Q" { apply tri_ex; intro; simp []; apply hh }
  apply tri_conseq "f" "sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))" "Q" >> { assumption | { intro; unfold_at h2 [cst_def]; unfold [sex_def, cst_def]; exists "sq_of (8 * k) (\i. memory s (x + i))"; conjs >> { assumption | {
     have e1 "Pcons (Wmu x k w) ys = pcat (Pcons (Wmu x k w) Pend) ys" { simp [pcat_def] }
     have e2 "Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) ys = pcat (Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) Pend) ys" { simp [pcat_def] }
     have a "stars (Pcons m (Pcons (Wmu x k w) ys)) U V D E (memory s)" { assumption }
     rewrite [e2]; unfold_at a [e1]
     apply stars_tail "m" "pcat (Pcons (Wmu x k w) Pend) ys" >> { assumption | { intro; apply stars_front "Pcons (Wmu x k w) Pend" >> { assumption | { intro; apply wmu_bytes "x" "k" "w"; assumption } } } } } } } | { intro; assumption } }
qed

theorem cs_ro_split3: !x n s a l m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Ro x n s) Pend" "Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply ro_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join3: !x n a l s1 s2 s3 m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply ro_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_split3: !x n s a l m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Wmu x n s) ys = pcat (Pcons (Wmu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Wmu x n s) Pend" "Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply wmu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_name: !x f p r z c A Q. (!v. r x = v ==> tri f (cst p r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  have hh "!v. r x = v ==> tri f (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_rebase: !y x m ys f p r z c U V Q. x = y ==> tri f (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> tri f (cst p r z c (stars (Pcons m (Pcons x ys)) U V)) Q
proof
  intro
  have e "x = y" { assumption }
  rewrite [e]; assumption
qed

primrec pseq:
  (!a n s. pseq (Ro a n s) = s) /\ (!a n s. pseq (Mu a n s) = s) /\
  (!a n s. pseq (Wro a n s) = s) /\ (!a n s. pseq (Wmu a n s) = s);

primrec pwith:
  (!a n s t. pwith (Ro a n s) t = Ro a n t) /\ (!a n s t. pwith (Mu a n s) t = Mu a n t) /\
  (!a n s t. pwith (Wro a n s) t = Wro a n t) /\ (!a n s t. pwith (Wmu a n s) t = Wmu a n t);

theorem pwith_same: !x. pwith x (pseq x) = x
proof
  apply piece_induct
  { intro; simp [pwith_def, pseq_def] }
  { intro; simp [pwith_def, pseq_def] }
  { intro; simp [pwith_def, pseq_def] }
  { intro; simp [pwith_def, pseq_def] }
qed

theorem pset_same: !xs k. pset xs k (pnth xs k) = xs
proof
  apply pieces_induct
  { intro; simp [pset_def] }
  { intro; cases "k = 0"
    { have k0 "k = 0" { assumption }; simp [pset_def, pnth_def, k0] }
    { have k0 "~(k = 0)" { assumption }; have i "pset x1 (DIFF k 1) (pnth x1 (DIFF k 1)) = x1" { apply h1 }; simp [pset_def, pnth_def, k0, i] } }
qed

theorem cs_seq: !k m xs f p r z c U V Q. (!t. t = pseq (pnth xs k) ==> tri f (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q) ==>
  tri f (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have hh "!t. t = pseq (pnth xs k) ==> tri f (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q" { assumption }
  have e "pset xs k (pwith (pnth xs k) (pseq (pnth xs k))) = xs" { rewrite [pwith_same, pset_same] }
  have t "tri f (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) (pseq (pnth xs k))))) U V)) Q" { apply hh "pseq (pnth xs k)"; simp [] }
  unfold_at t [e]; assumption
qed

theorem cs_namel: !x f p r z c A Q. (!v. v = r x ==> tri f (cst p r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  have hh "!v. v = r x ==> tri f (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_list: !ys m xs f p r z c U V Q. xs = ys ==> tri f (cst p r z c (stars (Pcons m ys) U V)) Q ==> tri f (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "xs = ys" { assumption }
  rewrite [e]; assumption
qed

theorem one_bound: !x a n s U V D E h. rep_one x U V D E h ==> (x = Mu a n s \/ x = Ro a n s) ==> a + n < WORD /\ sq_len s = n
proof
  intro
  cases h2
  { have e "x = Mu a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_mut_def, reads_def]; conjs >> assumption }
  { have e "x = Ro a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_ro_def, reads_def]; conjs >> assumption }
qed

theorem stars_bound: !xs k a n s U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> a + n < WORD /\ sq_len s = n
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s \/ pnth Pend k = Ro a n s" { assumption }; unfold_at e [pnth_def]
    cases h3 { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Mu a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Mu a n s)" { apply piece_Ro_Mu }; absurd } { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Ro a n s" { assumption }; unfold_at q [piece_Ro_inj]; have a0 "0 = a" { cases h4; assumption }; have n0 "0 = n" { cases h4; cases h6; assumption }; have e3 "sq_of 0 (\i. 0) = s" { assumption }; split { rewrite [WORD_def]; arith } { have l1 "sq_len (sq_of 0 (\i. 0)) = 0" { simp [sq_len_of] }; unfold_at l1 [e3]; arith } } }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Mu a n s \/ x0 = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply one_bound "x0" "a" "n" "s" "U" "V" "D1" "E1" "h" >> assumption }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Mu a n s \/ pnth x1 (DIFF k 1) = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply h1 "DIFF k 1" "a" "n" "s" "U" "V" "D2" "E2" "h" >> assumption } }
qed

theorem cs_bound: !k a n s xs f p r z c U V Q. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> (a + n < WORD ==> sq_len s = n ==> tri f (cst p r z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + n < WORD /\ sq_len s = n" >> { { intro; simp_at h3 []; apply h2 >> assumption } | assumption |  { intro; apply stars_bound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem if01_eq0: !x. ((if x then 0 else 1) = 0) = x
proof
  intro
  cases "x" { simp [h1] } { simp [h1] }
qed

theorem if10_eq0: !x. ((if x then 1 else 0) = 0) = ~x
proof
  intro
  cases "x" { simp [h1] } { simp [h1] }
qed

theorem cs_mu_split3e: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_mu_split3 "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_split3e: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_ro_split3 "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_split3e: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_wmu_split3 "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_mu_join3e: !x n a l e s1 s2 s3 m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_mu_join3 "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_join3e: !x n a l e s1 s2 s3 m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_ro_join3 "x" "n" "a" "l" >> { arith | assumption }
qed

theorem sq_cat_sub2: !s l n. l <= n ==> sq_len s = n ==> sq_cat (sq_sub s 0 l) (sq_sub s l n) = s
proof
  intro
  apply sq_ext
  { simp [sq_len_cat, sq_len_sub]; diffs; arith }
  { intro; simp [sq_at_cat, sq_len_sub, sq_at_sub]; diffs; auto }
qed

theorem sq_cat_sub3: !s a e n. a <= e ==> e <= n ==> sq_len s = n ==> sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s
proof
  intro
  apply sq_ext
  { simp [sq_len_cat, sq_len_sub]; diffs; arith }
  { intro; simp [sq_at_cat, sq_len_sub, sq_at_sub, sq_len_cat]; diffs; auto }
qed

theorem cs_mu_join3s: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_mu_join3e "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join3s: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_ro_join3e "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_mu_join2s: !x n s l m ys f p r z c U V Q. l <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_mu_join2 "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join2s: !x n s l m ys f p r z c U V Q. l <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_ro_join2 "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_wbytese: !x k l w m ys f p r z c U V Q. 8 * k = l ==> (!t. tri f (cst p r z c (stars (Pcons m (Pcons (Mu x l t) ys)) U V)) Q) ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have ee "l = 8 * k" { arith }
  unfold_at h2 [ee]
  apply cs_wbytes "x" "k" "w"
  assumption
qed

theorem wmu_join3: !b n a l s1 s2 s3 U V D E h. a + l <= n ==>
  stars (Pcons (Wmu (b + 8 * a) l s2) (Pcons (Wmu b a s1) (Pcons (Wmu (b + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h ==>
  stars (Pcons (Wmu b n (sq_cat s1 (sq_cat s2 s3))) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Wmu (b + 8 * a) l s2) (Pcons (Wmu b a s1) (Pcons (Wmu (b + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, readq_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, readq_def, sq_len_cat, sq_at_cat]
  simp []
  conjs
  { have e "cup (rng b (8 * n)) nob = cup (rng (b + 8 * a) (8 * l)) (cup (rng b (8 * a)) (cup (rng (b + 8 * (a + l)) (8 * DIFF n (a + l))) nob))" { apply rng_wsplit3; assumption }; rewrite [e] }
  { simp [cup_nob] }
  { diffs; arith }
  { diffs; arith }
  { intro; cases "p < b + 8 * a"
    { apply h12; arith }
    { cases "p < b + 8 * (a + l)" { apply h7; arith } { apply h17; diffs; arith } } }
  { intro; cases "i < a"
    { have c "i < a" { assumption }; simp [c]; apply h13; assumption }
    { have c "~(i < a)" { assumption }; simp [c]; cases "DIFF i a < l"
      { have d "DIFF i a < l" { assumption }; simp [d]; have r "load 8 h (b + 8 * a + 8 * DIFF i a) = sq_at s2 (DIFF i a)" { apply h8; assumption }; have e "b + 8 * a + 8 * DIFF i a = b + 8 * i" { diffs; arith }; simp_at r [e]; assumption }
      { have d "~(DIFF i a < l)" { assumption }; simp [d]; have r "load 8 h (b + 8 * (a + l) + 8 * DIFF (DIFF i a) l) = sq_at s3 (DIFF (DIFF i a) l)" { apply h18; diffs; arith }; have e "b + 8 * (a + l) + 8 * DIFF (DIFF i a) l = b + 8 * i" { diffs; arith }; simp_at r [e]; assumption } } }
  { intro; cases "p < b + 8 * a"
    { apply h14; arith }
    { cases "p < b + 8 * (a + l)" { apply h9; arith } { apply h19; diffs; arith } } }
qed

theorem cs_wmu_join3: !x n a l s1 s2 s3 m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply wmu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_join3e: !x n a l e s1 s2 s3 m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_wmu_join3 "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_join3s: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_wmu_join3e "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem one_wlen: !x a n s U V D E h. rep_one x U V D E h ==> (x = Wmu a n s \/ x = Wro a n s) ==> sq_len s = n
proof
  intro
  cases h2
  { have e "x = Wmu a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_wmut_def]; assumption }
  { have e "x = Wro a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_wro_def]; assumption }
qed

theorem stars_wlen: !xs k a n s U V D E h. stars xs U V D E h ==> (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> sq_len s = n
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Wmu a n s \/ pnth Pend k = Wro a n s" { assumption }; unfold_at e [pnth_def]
    cases h3 { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Wmu a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Wmu a n s)" { apply piece_Ro_Wmu }; absurd } { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Wro a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Wro a n s)" { apply piece_Ro_Wro }; absurd } }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Wmu a n s \/ x0 = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply one_wlen "x0" "a" "n" "s" "U" "V" "D1" "E1" "h" >> assumption }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Wmu a n s \/ pnth x1 (DIFF k 1) = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply h1 "DIFF k 1" "a" "n" "s" "U" "V" "D2" "E2" "h" >> assumption } }
qed

theorem cs_wlen: !k a n s xs f p r z c U V Q. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (sq_len s = n ==> tri f (cst p r z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_len s = n" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wlen "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem one_wbound: !x a n s U V D E h. rep_one x U V D E h ==> (x = Wmu a n s \/ x = Wro a n s) ==> a + 8 * n < WORD
proof
  intro
  cases h2
  { have e "x = Wmu a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_wmut_def, readq_def]; assumption }
  { have e "x = Wro a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_wro_def, readq_def]; assumption }
qed

theorem stars_wbound: !xs k a n s U V D E h. stars xs U V D E h ==> (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> a + 8 * n < WORD
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Wmu a n s \/ pnth Pend k = Wro a n s" { assumption }; unfold_at e [pnth_def]
    cases h3 { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Wmu a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Wmu a n s)" { apply piece_Ro_Wmu }; absurd } { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Wro a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Wro a n s)" { apply piece_Ro_Wro }; absurd } }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Wmu a n s \/ x0 = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply one_wbound "x0" "a" "n" "s" "U" "V" "D1" "E1" "h" >> assumption }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Wmu a n s \/ pnth x1 (DIFF k 1) = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply h1 "DIFF k 1" "a" "n" "s" "U" "V" "D2" "E2" "h" >> assumption } }
qed

theorem cs_wbound: !k a n s xs f p r z c U V Q. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (a + 8 * n < WORD ==> tri f (cst p r z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + 8 * n < WORD" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wbound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed
