
theorem go_over: !i q g r z c p h1 h2 nf vf.
  ~(go i anywhere (spare q) r z c p g nf vf = go i anywhere anywhere r z c p g nf vf) ==>
  memory (go i anywhere anywhere r z c p h1 nf vf) q = memory (go i anywhere anywhere r z c p h2 nf vf) q
proof
  apply instr_induct
  repeat { intro; unfold_at h1 [go_def]; rewrite [go_def] >> { { apply ago_over "x0" "q" "g" >> assumption } | { apply wgo_over "x0" "q" "g" >> assumption } |
    { by_cases "q = WADD (r x1) (r x2)"
      { simp [anywhere_def, memory_def, UPDATE_def, h2] }
      { have e "spare q (WADD (r x1) (r x2))" { unfold [spare_def]; intro; arith }; simp_at h1 [e, anywhere_def] } } |
    { by_cases "?j. j < 8 /\ q = r 31 + x1 + j"
      { cases h2; have s "store 8 h1 (r 31 + x1) (r x0) (r 31 + x1 + j) = store 8 h2 (r 31 + x1) (r x0) (r 31 + x1 + j)" { apply store_over; assumption }
        cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD"
        { have all "!j. j < 8 ==> anywhere (r 31 + x1 + j)" { intro; unfold [anywhere_def] }
          simp [memory_def, h3, h4, h5, all, s] }
        { have n1 "~(MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!i. i < 8 ==> spare (r 31 + x1 + j) (r 31 + x1 + i)))" { intro; have b "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD" { conjs >> assumption }; absurd }
          have n2 "~(MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!i. i < 8 ==> anywhere (r 31 + x1 + i)))" { intro; have b "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD" { conjs >> assumption }; absurd }
          simp_at h1 [n1, n2] } }
      { have e "!j. j < 8 ==> spare q (r 31 + x1 + j)" { intro; unfold [spare_def]; intro
          have some "?j. j < 8 /\ q = r 31 + x1 + j" { exists "j"; split >> { assumption | arith } }; absurd }
        have all "!j. j < 8 ==> anywhere (r 31 + x1 + j)" { intro; unfold [anywhere_def] }
        simp_at h1 [e, all] } } |
    { by_cases "?j. j < 8 /\ q = r x1 + 8 * r x2 + j"
      { cases h2; have s "store 8 h1 (r x1 + 8 * r x2) (r x0) (r x1 + 8 * r x2 + j) = store 8 h2 (r x1 + 8 * r x2) (r x0) (r x1 + 8 * r x2 + j)" { apply store_over; assumption }
        cases "r x1 + 8 * r x2 + 8 < WORD"
        { have all "!j. j < 8 ==> anywhere (r x1 + 8 * r x2 + j)" { intro; unfold [anywhere_def] }
          simp [memory_def, h3, h4, all, s] }
        { have n1 "~(r x1 + 8 * r x2 + 8 < WORD /\ (!i. i < 8 ==> spare (r x1 + 8 * r x2 + j) (r x1 + 8 * r x2 + i)))" { intro; have b "r x1 + 8 * r x2 + 8 < WORD" { conjs >> assumption }; absurd }
          have n2 "~(r x1 + 8 * r x2 + 8 < WORD /\ (!i. i < 8 ==> anywhere (r x1 + 8 * r x2 + i)))" { intro; have b "r x1 + 8 * r x2 + 8 < WORD" { conjs >> assumption }; absurd }
          simp_at h1 [n1, n2] } }
      { have e "!j. j < 8 ==> spare q (r x1 + 8 * r x2 + j)" { intro; unfold [spare_def]; intro
          have some "?j. j < 8 /\ q = r x1 + 8 * r x2 + j" { exists "j"; split >> { assumption | arith } }; absurd }
        have all "!j. j < 8 ==> anywhere (r x1 + 8 * r x2 + j)" { intro; unfold [anywhere_def] }
        simp_at h1 [e, all] } } } |
    { intro; simp_at h1 [go_def] } | { intro; absurd } }
qed

theorem amem_side: !k kd t n a. (!A r s z c p h nf vf. amem k kd t n a r s A anywhere z c p h nf vf = amem k kd t n a r s anywhere anywhere z c p h nf vf) \/
  (!B r s z c p h nf vf. amem k kd t n a r s anywhere B z c p h nf vf = amem k kd t n a r s anywhere anywhere z c p h nf vf)
proof intro; cases "kd = 0" { left; intro; simp [amem_def, h1] } { right; intro; simp [amem_def, h1] } qed

theorem apair_side: !k kd l t u n a. (!A r s z c p h nf vf. apair k kd l t u n a r s A anywhere z c p h nf vf = apair k kd l t u n a r s anywhere anywhere z c p h nf vf) \/
  (!B r s z c p h nf vf. apair k kd l t u n a r s anywhere B z c p h nf vf = apair k kd l t u n a r s anywhere anywhere z c p h nf vf)
proof intro; cases "l = 0" { left; intro; simp [apair_def, h1] } { right; intro; simp [apair_def, h1] } qed

theorem ago_side: !x. (!A r z c p h nf vf. ago x A anywhere r z c p h nf vf = ago x anywhere anywhere r z c p h nf vf) \/
  (!B r z c p h nf vf. ago x anywhere B r z c p h nf vf = ago x anywhere anywhere r z c p h nf vf)
proof
  apply ainstr_induct
  repeat { { intro; left; intro; simp } |
    { intro; cases "x1 = 0" { left; intro; rewrite [ago_def]; simp [amem_def, h1] } { right; intro; rewrite [ago_def]; simp [amem_def, h1] } } |
    { intro; cases "x0 = 0" { left; intro; rewrite [ago_def]; simp [amem_def, h1] } { right; intro; rewrite [ago_def]; simp [amem_def, h1] } } |
    { intro; cases "x1 = 0" { left; intro; rewrite [ago_def]; simp [apair_def, h1] } { right; intro; rewrite [ago_def]; simp [apair_def, h1] } } }
qed

theorem wmem_side: !l. (!k t n a A r z c p h nf vf. wmem l k t n a A anywhere r z c p h nf vf = wmem l k t n a anywhere anywhere r z c p h nf vf) \/
  (!k t n a B r z c p h nf vf. wmem l k t n a anywhere B r z c p h nf vf = wmem l k t n a anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wmem_def, wload_def, wstore_def, h1] } { left; intro; simp [wmem_def, wload_def, wstore_def, h1] } qed

theorem wpair_side: !l. (!k t u n a A r z c p h nf vf. wpair l k t u n a A anywhere r z c p h nf vf = wpair l k t u n a anywhere anywhere r z c p h nf vf) \/
  (!k t u n a B r z c p h nf vf. wpair l k t u n a anywhere B r z c p h nf vf = wpair l k t u n a anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wpair_def, h1] } { left; intro; simp [wpair_def, h1] } qed

theorem wmoved_side: !l. (!k t lane n a v A r z c p h nf vf. wmoved l k t lane n a v A anywhere r z c p h nf vf = wmoved l k t lane n a v anywhere anywhere r z c p h nf vf) \/
  (!k t lane n a v B r z c p h nf vf. wmoved l k t lane n a v anywhere B r z c p h nf vf = wmoved l k t lane n a v anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wmoved_def, h1] } { left; intro; simp [wmoved_def, h1] } qed

theorem wmore_side: !l. (!b g k y t n a v A r z c p h nf vf. wmore l b g k y t n a v A anywhere r z c p h nf vf = wmore l b g k y t n a v anywhere anywhere r z c p h nf vf) \/
  (!b g k y t n a v B r z c p h nf vf. wmore l b g k y t n a v anywhere B r z c p h nf vf = wmore l b g k y t n a v anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wmore_def, h1] } { left; intro; simp [wmore_def, h1] } qed

theorem wpaired_side: !l. (!k t u n a v A r z c p h nf vf. wpaired l k t u n a v A anywhere r z c p h nf vf = wpaired l k t u n a v anywhere anywhere r z c p h nf vf) \/
  (!k t u n a v B r z c p h nf vf. wpaired l k t u n a v anywhere B r z c p h nf vf = wpaired l k t u n a v anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wpaired_def, h1] } { left; intro; simp [wpaired_def, h1] } qed

theorem wmany_side: !l. (!g k t n a A r z c p h nf vf. wmany l g k t n a A anywhere r z c p h nf vf = wmany l g k t n a anywhere anywhere r z c p h nf vf) \/
  (!g k t n a B r z c p h nf vf. wmany l g k t n a anywhere B r z c p h nf vf = wmany l g k t n a anywhere anywhere r z c p h nf vf)
proof intro; cases "l = 1" { right; intro; simp [wmany_def, h1] } { left; intro; simp [wmany_def, h1] } qed

theorem wgo_side: !v. (!A r z c p h nf vf. wgo v A anywhere r z c p h nf vf = wgo v anywhere anywhere r z c p h nf vf) \/
  (!B r z c p h nf vf. wgo v anywhere B r z c p h nf vf = wgo v anywhere anywhere r z c p h nf vf)
proof
  apply winstr_induct
  repeat { { intro; left; intro; rewrite [wgo_def, wgo_def]; simp } |
    { intro; note w wmem_side "x0"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } | { intro; note w wmoved_side "x0"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; note w wmem_side "x1"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } | { intro; note w wmoved_side "x1"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; left; intro; simp [wgo_def, wmoved_def] } |
    { intro; note w wpair_side "x0"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } | { intro; note w wpaired_side "x0"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; note w wpair_side "x1"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } | { intro; note w wpaired_side "x1"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; note w wmore_side "x2"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; note w wmany_side "x0"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } |
    { intro; note w wmany_side "x1"; cases w { left; intro; rewrite [wgo_def, wgo_def, h1] } { right; intro; rewrite [wgo_def, wgo_def, h1] } } }
qed

theorem go_side: !i. (!A r z c p h nf vf. go i A anywhere r z c p h nf vf = go i anywhere anywhere r z c p h nf vf) \/
  (!B r z c p h nf vf. go i anywhere B r z c p h nf vf = go i anywhere anywhere r z c p h nf vf)
proof
  apply instr_induct
  repeat { { intro; left; intro; simp } | { intro; right; intro; simp } |
    { intro; note w ago_side "x0"; cases w { left; intro; rewrite [go_def, h1] } { right; intro; rewrite [go_def, h1] } } |
    { intro; note w wgo_side "x0"; cases w { left; intro; rewrite [go_def, h1] } { right; intro; rewrite [go_def, h1] } } }
qed
