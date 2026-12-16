theorem @F@wro_stars_split3: !b n s a l U V D E h. a + l <= n ==> stars (Pcons (Wro b n s) Pend) U V D E h ==>
  stars (Pcons (Wro (b + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wro b a (sq_sub s 0 a)) (Pcons (Wro (b + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))) U V D E h
proof
  intro
  have st "stars (Pcons (Wro b n s) Pend) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, readq_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, readq_def, sq_len_sub, sq_at_sub]
  simp []
  conjs >> { { simp [cup_nob] } | { apply rng_wsplit3; assumption } | { diffs; arith } | arith | { intro; apply h7; diffs; arith } | { intro; have r "load 8 h (b + 8 * (a + i)) = sq_at s (a + i)" { apply h8; arith }; have c "i < DIFF (a + l) a" { diffs; arith }; have e "b + 8 * a + 8 * i = b + 8 * (a + i)" { arith }; simp [c, e]; assumption } | { intro; have r "load 8 h (b + 8 * i) = sq_at s i" { apply h8; arith }; have c "i < DIFF a 0" { diffs; arith }; simp [c]; assumption } | { intro; have r "load 8 h (b + 8 * (a + l + i)) = sq_at s (a + l + i)" { apply h8; diffs; arith }; have e "b + 8 * (a + l) + 8 * i = b + 8 * (a + l + i)" { arith }; simp [e]; assumption } }
qed

theorem @F@wro_stars_join3: !b n a l s1 s2 s3 U V D E h. a + l <= n ==>
  stars (Pcons (Wro (b + 8 * a) l s2) (Pcons (Wro b a s1) (Pcons (Wro (b + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h ==>
  stars (Pcons (Wro b n (sq_cat s1 (sq_cat s2 s3))) Pend) U V D E h
proof
  intro
  have st "stars (Pcons (Wro (b + 8 * a) l s2) (Pcons (Wro b a s1) (Pcons (Wro (b + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) U V D E h" { assumption }
  simp_at st [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, sunder_def, readq_def]
  rewrite [stars_iff, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def, all_ok_def, pok_def, spread_def, sunders_def, readq_def, sq_len_cat, sq_at_cat]
  simp []
  conjs >> { { simp [cup_nob] } | { have e "cup (rng b (8 * n)) nob = cup (rng (b + 8 * a) (8 * l)) (cup (rng b (8 * a)) (cup (rng (b + 8 * (a + l)) (8 * DIFF n (a + l))) nob))" { apply rng_wsplit3; assumption }; rewrite [e] } | { diffs; arith } | arith
  | { intro; cases "p < b + 8 * a"
    { apply h11; arith }
    { cases "p < b + 8 * (a + l)" { apply h7; arith } { apply h15; diffs; arith } } }
  | { intro; cases "i < a"
    { have c "i < a" { assumption }; simp [c]; apply h12; assumption }
    { have c "~(i < a)" { assumption }; simp [c]; cases "DIFF i a < l"
      { have d "DIFF i a < l" { assumption }; simp [d]; have r "load 8 h (b + 8 * a + 8 * DIFF i a) = sq_at s2 (DIFF i a)" { apply h8; assumption }; have e "b + 8 * a + 8 * DIFF i a = b + 8 * i" { diffs; arith }; simp_at r [e]; assumption }
      { have d "~(DIFF i a < l)" { assumption }; simp [d]; have r "load 8 h (b + 8 * (a + l) + 8 * DIFF (DIFF i a) l) = sq_at s3 (DIFF (DIFF i a) l)" { apply h16; diffs; arith }; have e "b + 8 * (a + l) + 8 * DIFF (DIFF i a) l = b + 8 * i" { diffs; arith }; simp_at r [e]; assumption } } } }
qed

theorem @F@wro_split3: !x n s a l m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wro x a (sq_sub s 0 a)) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Wro x n s) ys = pcat (Pcons (Wro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Wro x n s) Pend" "Pcons (Wro (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wro x a (sq_sub s 0 a)) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply @F@wro_stars_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem @F@wro_split3e: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro (x + 8 * a) l (sq_sub s a e)) (Pcons (Wro x a (sq_sub s 0 a)) (Pcons (Wro (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply @F@wro_split3 "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem @F@wro_join3: !x n a l s1 s2 s3 m ys f p r z c U V Q. a + l <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro (x + 8 * a) l s2) (Pcons (Wro x a s1) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Wro (x + 8 * a) l s2) (Pcons (Wro x a s1) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Wro (x + 8 * a) l s2) (Pcons (Wro x a s1) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift "Pcons (Wro (x + 8 * a) l s2) (Pcons (Wro x a s1) (Pcons (Wro (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Wro x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply @F@wro_stars_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem @F@wro_join3e: !x n a l e s1 s2 s3 m ys f p r z c U V Q. a + l = e ==> e <= n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro (x + 8 * a) l s2) (Pcons (Wro x a s1) (Pcons (Wro (x + 8 * e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply @F@wro_join3 "x" "n" "a" "l" >> { arith | assumption }
qed

theorem @F@wro_join3s: !x n s a l e m ys f p r z c U V Q. a + l = e ==> e <= n ==> sq_len s = n ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro x n s) ys)) U V)) Q ==>
  tri f (cst p r z c (stars (Pcons m (Pcons (Wro (x + 8 * a) l (sq_sub s a e)) (Pcons (Wro x a (sq_sub s 0 a)) (Pcons (Wro (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply @F@wro_join3e "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed
