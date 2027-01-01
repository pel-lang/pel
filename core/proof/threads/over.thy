theorem store_over: !k h1 h2 a v j. j < k ==> store k h1 a v (a + j) = store k h2 a v (a + j)
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [store_def]
    cases "j = 0"
    { rewrite [h3]; apply store_point; simp [UPDATE_def] }
    { have one "1 <= j" { arith }; note d diff_spec "j" "1"
      have e "a + j = a + 1 + DIFF j 1" { arith }
      rewrite [e]; apply h1; arith } }
qed

theorem aok_far: !q r n a k. (!j. j < k ==> ~(q = a + j)) ==> aok (spare q) r n a k = aok anywhere r n a k
proof
  intro; unfold [aok_def, spare_def, anywhere_def]
  have e "(!j. j < k ==> ~(a + j = q)) = T" { have f "!j. j < k ==> ~(a + j = q)" { intro; note w h1 "j"; arith }; simp [f] }
  have t "(!j. j < k ==> T) = T" { simp }
  rewrite [e, t]
qed

theorem aok_same: !q r n a k. ~(?j. j < k /\ q = a + j) ==> aok (spare q) r n a k = aok anywhere r n a k
proof
  intro; apply aok_far; intro
  have some "?j. j < k /\ q = a + j" { exists "j"; split >> assumption }
  absurd
qed

theorem aok_some: !q r n a k. aok (spare q) r n a k ==> aok anywhere r n a k
proof intro; apply aok_every "spare q"; assumption qed

theorem amem_over: !q g k kd t n a r s z c p h1 h2 nf vf.
  ~(amem k kd t n a r s anywhere (spare q) z c p g nf vf = amem k kd t n a r s anywhere anywhere z c p g nf vf) ==>
  memory (amem k kd t n a r s anywhere anywhere z c p h1 nf vf) q = memory (amem k kd t n a r s anywhere anywhere z c p h2 nf vf) q
proof
  intro; unfold_at h1 [amem_def]; unfold [amem_def]
  by_cases "?j. j < k /\ q = a + j"
  { cases h2; cases "kd = 0"
    { cases "aok anywhere r n a k"
      { have s "store k h1 a (aget 1 r t) (a + j) = store k h2 a (aget 1 r t) (a + j)" { apply store_over; assumption }
        simp [memory_def, h2, h3, h4, h5, s] }
      { have no "~aok (spare (a + j)) r n a k" { intro; have up "aok anywhere r n a k" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } }
    { simp_at h1 [h4] } }
  { have e "aok (spare q) r n a k = aok anywhere r n a k" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem apair_over: !q g k kd l t u n a r s z c p h1 h2 nf vf.
  ~(apair k kd l t u n a r s anywhere (spare q) z c p g nf vf = apair k kd l t u n a r s anywhere anywhere z c p g nf vf) ==>
  memory (apair k kd l t u n a r s anywhere anywhere z c p h1 nf vf) q = memory (apair k kd l t u n a r s anywhere anywhere z c p h2 nf vf) q
proof
  intro; unfold_at h1 [apair_def]; unfold [apair_def]
  by_cases "?j. j < 2 * k /\ q = a + j"
  { cases h2; cases "l = 0"
    { cases "aok anywhere r n a (2 * k)"
      { by_cases "j < k"
        { have s "store k h1 a (aget 1 r t) (a + j) = store k h2 a (aget 1 r t) (a + j)" { apply store_over; assumption }
          have t "store k (store k h1 a (aget 1 r t)) (a + k) (aget 1 r u) (a + j) = store k (store k h2 a (aget 1 r t)) (a + k) (aget 1 r u) (a + j)" { apply store_point; assumption }
          simp [memory_def, h2, h3, h4, h5, t] }
        { have up "k <= j" { arith }; note d diff_spec "j" "k"
          have e "a + j = a + k + DIFF j k" { arith }
          have t "store k (store k h1 a (aget 1 r t)) (a + k) (aget 1 r u) (a + k + DIFF j k) = store k (store k h2 a (aget 1 r t)) (a + k) (aget 1 r u) (a + k + DIFF j k)" { apply store_over; arith }
          simp [memory_def, h2, h3, h4, h5, e, t] } }
      { have no "~aok (spare (a + j)) r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } }
    { simp_at h1 [h4] } }
  { have e "aok (spare q) r n a (2 * k) = aok anywhere r n a (2 * k)" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem ago_over: !x q g r z c p h1 h2 nf vf.
  ~(ago x anywhere (spare q) r z c p g nf vf = ago x anywhere anywhere r z c p g nf vf) ==>
  memory (ago x anywhere anywhere r z c p h1 nf vf) q = memory (ago x anywhere anywhere r z c p h2 nf vf) q
proof
  apply ainstr_induct
  repeat { intro; unfold_at h1 [ago_def]; rewrite [ago_def] >> { { apply amem_over "q" "g" >> assumption } | { apply apair_over "q" "g" >> assumption } } |
    { intro; simp_at h1 [ago_def] } | { intro; absurd } }
qed

theorem wmem_over: !q x l k t n a r z c p h1 h2 nf vf.
  ~(wmem l k t n a anywhere (spare q) r z c p x nf vf = wmem l k t n a anywhere anywhere r z c p x nf vf) ==>
  memory (wmem l k t n a anywhere anywhere r z c p h1 nf vf) q = memory (wmem l k t n a anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wmem_def, wload_def, wstore_def]; unfold [wmem_def, wload_def, wstore_def]
  by_cases "?j. j < k /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a k"
      { have s "store k h1 a (wlane k (lanes r t) 0) (a + j) = store k h2 a (wlane k (lanes r t) 0) (a + j)" { apply store_over; assumption }
        simp [memory_def, h2, h3, h4, h5, s] }
      { have no "~aok (spare (a + j)) r n a k" { intro; have up "aok anywhere r n a k" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a k = aok anywhere r n a k" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wpair_over: !q x l k t u n a r z c p h1 h2 nf vf.
  ~(wpair l k t u n a anywhere (spare q) r z c p x nf vf = wpair l k t u n a anywhere anywhere r z c p x nf vf) ==>
  memory (wpair l k t u n a anywhere anywhere r z c p h1 nf vf) q = memory (wpair l k t u n a anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wpair_def]; unfold [wpair_def]
  by_cases "?j. j < (2 * k) /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a (2 * k)"
      { by_cases "j < k"
        { have s "store k h1 a (wlane k (lanes r t) 0) (a + j) = store k h2 a (wlane k (lanes r t) 0) (a + j)" { apply store_over; assumption }
          have t "store k (store k h1 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + j) = store k (store k h2 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + j)" { apply store_point; assumption }
          simp [memory_def, h2, h3, h4, h5, t] }
        { have up "k <= j" { arith }; note d diff_spec "j" "k"
          have e "a + j = a + k + DIFF j k" { arith }
          have t "store k (store k h1 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + k + DIFF j k) = store k (store k h2 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + k + DIFF j k)" { apply store_over; arith }
          simp [memory_def, h2, h3, h4, h5, e, t] } }
      { have no "~aok (spare (a + j)) r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a (2 * k) = aok anywhere r n a (2 * k)" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wmoved_over: !q x l k t lane n a v r z c p h1 h2 nf vf.
  ~(wmoved l k t lane n a v anywhere (spare q) r z c p x nf vf = wmoved l k t lane n a v anywhere anywhere r z c p x nf vf) ==>
  memory (wmoved l k t lane n a v anywhere anywhere r z c p h1 nf vf) q = memory (wmoved l k t lane n a v anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wmoved_def]; unfold [wmoved_def]
  by_cases "?j. j < k /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a k"
      { have s "store k h1 a (wlane k (lanes r t) lane) (a + j) = store k h2 a (wlane k (lanes r t) lane) (a + j)" { apply store_over; assumption }
        simp [memory_def, h2, h3, h4, h5, s] }
      { have no "~aok (spare (a + j)) r n a k" { intro; have up "aok anywhere r n a k" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a k = aok anywhere r n a k" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wmore_over: !q x l b g k y t n a v r z c p h1 h2 nf vf.
  ~(wmore l b g k y t n a v anywhere (spare q) r z c p x nf vf = wmore l b g k y t n a v anywhere anywhere r z c p x nf vf) ==>
  memory (wmore l b g k y t n a v anywhere anywhere r z c p h1 nf vf) q = memory (wmore l b g k y t n a v anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wmore_def]; unfold [wmore_def]
  by_cases "?j. j < y * g /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a (y * g)"
      { have s "store (y * g) h1 a (load (y * g) (wgather b g k y t r) 0) (a + j) = store (y * g) h2 a (load (y * g) (wgather b g k y t r) 0) (a + j)" { apply store_over; assumption }
        simp [memory_def, h2, h3, h4, h5, s] }
      { have no "~aok (spare (a + j)) r n a (y * g)" { intro; have up "aok anywhere r n a (y * g)" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a (y * g) = aok anywhere r n a (y * g)" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wpaired_over: !q x l k t u n a v r z c p h1 h2 nf vf.
  ~(wpaired l k t u n a v anywhere (spare q) r z c p x nf vf = wpaired l k t u n a v anywhere anywhere r z c p x nf vf) ==>
  memory (wpaired l k t u n a v anywhere anywhere r z c p h1 nf vf) q = memory (wpaired l k t u n a v anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wpaired_def]; unfold [wpaired_def]
  by_cases "?j. j < (2 * k) /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a (2 * k)"
      { by_cases "j < k"
        { have s "store k h1 a (wlane k (lanes r t) 0) (a + j) = store k h2 a (wlane k (lanes r t) 0) (a + j)" { apply store_over; assumption }
          have t "store k (store k h1 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + j) = store k (store k h2 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + j)" { apply store_point; assumption }
          simp [memory_def, h2, h3, h4, h5, t] }
        { have up "k <= j" { arith }; note d diff_spec "j" "k"
          have e "a + j = a + k + DIFF j k" { arith }
          have t "store k (store k h1 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + k + DIFF j k) = store k (store k h2 a (wlane k (lanes r t) 0)) (a + k) (wlane k (lanes r u) 0) (a + k + DIFF j k)" { apply store_over; arith }
          simp [memory_def, h2, h3, h4, h5, e, t] } }
      { have no "~aok (spare (a + j)) r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a (2 * k) = aok anywhere r n a (2 * k)" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wmany_over: !q x l g k t n a r z c p h1 h2 nf vf.
  ~(wmany l g k t n a anywhere (spare q) r z c p x nf vf = wmany l g k t n a anywhere anywhere r z c p x nf vf) ==>
  memory (wmany l g k t n a anywhere anywhere r z c p h1 nf vf) q = memory (wmany l g k t n a anywhere anywhere r z c p h2 nf vf) q
proof
  intro; unfold_at h1 [wmany_def]; unfold [wmany_def]
  by_cases "?j. j < (16 * g) /\ q = a + j"
  { cases h2; cases "l = 1"
    { simp_at h1 [h4] }
    { cases "aok anywhere r n a (16 * g)"
      { have s "store (16 * g) h1 a (load (16 * g) (wblend g k t r) 0) (a + j) = store (16 * g) h2 a (load (16 * g) (wblend g k t r) 0) (a + j)" { apply store_over; assumption }
        simp [memory_def, h2, h3, h4, h5, s] }
      { have no "~aok (spare (a + j)) r n a (16 * g)" { intro; have up "aok anywhere r n a (16 * g)" { apply aok_some "a + j"; assumption }; absurd }
        simp_at h1 [h4, h5, no] } } }
  { have e "aok (spare q) r n a (16 * g) = aok anywhere r n a (16 * g)" { apply aok_same; assumption }
    simp_at h1 [e] }
qed

theorem wgo_over: !v q g r z c p h1 h2 nf vf.
  ~(wgo v anywhere (spare q) r z c p g nf vf = wgo v anywhere anywhere r z c p g nf vf) ==>
  memory (wgo v anywhere anywhere r z c p h1 nf vf) q = memory (wgo v anywhere anywhere r z c p h2 nf vf) q
proof
  apply winstr_induct
  repeat { { intro; unfold_at h1 [wgo_def]; rewrite [wgo_def] >> { { apply wmem_over "q" "g" >> assumption } | { apply wmoved_over "q" "g" >> assumption } | { apply wmore_over "q" "g" >> assumption } | { apply wpair_over "q" "g" >> assumption } | { apply wpaired_over "q" "g" >> assumption } | { apply wmany_over "q" "g" >> assumption } } } |
    { intro; simp_at h1 [wgo_def] } | { intro; absurd } }
qed
