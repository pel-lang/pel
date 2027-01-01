theorem onward: !p. ~(WADD p 4 = p)
proof
  intro; unfold_at h1 [WADD_def]
  cases "p < WORD"
  { unfold_at h2 [WORD_def]; unfold_at h1 [WORD_def]; arith }
  { have m "MOD (p + 4) WORD < WORD" { have pos "0 < WORD" { arith [WORD_def] }; note d div_mod "p + 4" "WORD"; cases d; assumption }; arith }
qed

theorem aok_spare: !r n a k j. j < k ==> ~aok (spare (a + j)) r n a k
proof intro; unfold_at h2 [aok_def, spare_def]; have w "~(a + j = a + j)" { apply h4; assumption }; have e "a + j = a + j" { arith }; absurd qed

theorem aok_every: !A r n a k. aok A r n a k ==> aok anywhere r n a k
proof intro; apply aok_wide "anywhere" "A" { apply covers_all } { assumption } qed

theorem aok_enough: !A r n a k. aok anywhere r n a k ==> (!j. j < k ==> ~A (a + j) ==> F) ==> aok A r n a k
proof
  intro; unfold_at h1 [aok_def]; unfold [aok_def]; conjs >> { assumption | { intro; by_cases "(A:num -> bool) (a + j)" >> { assumption | { note w h2 "j"; absurd } } } }
qed

theorem amem_enough: !g A k kd t n a r s z c p h nf vf.
  (!q. ~A q ==> amem k kd t n a r s (spare q) anywhere z c p g nf vf = amem k kd t n a r s anywhere anywhere z c p g nf vf) ==>
  amem k kd t n a r s A anywhere z c p h nf vf = amem k kd t n a r s anywhere anywhere z c p h nf vf
proof
  intro; unfold_at h1 [amem_def]; unfold [amem_def]
  cases "kd = 0"
  { simp }
  { cases "aok anywhere r n a k"
    { have yes "aok A r n a k"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a k" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a k" { intro; have up "aok anywhere r n a k" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
qed

theorem apair_enough: !g A k kd l t u n a r s z c p h nf vf.
  (!q. ~A q ==> apair k kd l t u n a r s (spare q) anywhere z c p g nf vf = apair k kd l t u n a r s anywhere anywhere z c p g nf vf) ==>
  apair k kd l t u n a r s A anywhere z c p h nf vf = apair k kd l t u n a r s anywhere anywhere z c p h nf vf
proof
  intro; unfold_at h1 [apair_def]; unfold [apair_def]
  cases "l = 0"
  { simp }
  { cases "aok anywhere r n a (2 * k)"
    { have yes "aok A r n a (2 * k)"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a (2 * k)" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
qed

theorem vgo_enough: !v g A r z c p h nf vf.
  (!q. ~A q ==> vgo v (spare q) r z c p g nf vf = vgo v anywhere r z c p g nf vf) ==>
  vgo v A r z c p h nf vf = vgo v anywhere r z c p h nf vf
proof
  apply vinstr_induct
  { intro; unfold_at h1 [vgo_def]; unfold [vgo_def]
    have all "!i. i < x0 ==> anywhere (WADD (WADD (r x2) (r x3)) i)" { intro; unfold [anywhere_def] }
    have yes "!j. j < x0 ==> (A:num -> bool) (WADD (WADD (r x2) (r x3)) j)"
    { intro; by_cases "(A:num -> bool) (WADD (WADD (r x2) (r x3)) j)" >> { assumption |
      { have no "~(!i. i < x0 ==> spare (WADD (WADD (r x2) (r x3)) j) (WADD (WADD (r x2) (r x3)) i))"
          { intro; have w "spare (WADD (WADD (r x2) (r x3)) j) (WADD (WADD (r x2) (r x3)) j)" { apply h4; assumption }
            unfold_at w [spare_def]; have e "WADD (WADD (r x2) (r x3)) j = WADD (WADD (r x2) (r x3)) j" { arith }; absurd }
        note w h1 "WADD (WADD (r x2) (r x3)) j"; simp_at w [all, no, mach_Mach_inj]; note o onward "p"; arith } } }
    simp [all, yes] }
  repeat { intro; simp }
qed

theorem ago_enough: !x g A r z c p h nf vf.
  (!q. ~A q ==> ago x (spare q) anywhere r z c p g nf vf = ago x anywhere anywhere r z c p g nf vf) ==>
  ago x A anywhere r z c p h nf vf = ago x anywhere anywhere r z c p h nf vf
proof
  apply ainstr_induct
  repeat { intro; rewrite [ago_def] >> { { unfold_at h1 [ago_def]; apply amem_enough "g" >> assumption } | { unfold_at h1 [ago_def]; apply apair_enough "g" >> assumption } | { simp } } }
qed

theorem wmem_enough: !x A l k t n a r z c p h nf vf.
  (!q. ~A q ==> wmem l k t n a (spare q) anywhere r z c p x nf vf = wmem l k t n a anywhere anywhere r z c p x nf vf) ==>
  wmem l k t n a A anywhere r z c p h nf vf = wmem l k t n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wmem_def, wload_def, wstore_def]; unfold [wmem_def, wload_def, wstore_def]
  cases "l = 1"
  { cases "aok anywhere r n a k"
    { have yes "aok A r n a k"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a k" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a k" { intro; have up "aok anywhere r n a k" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wpair_enough: !x A l k t u n a r z c p h nf vf.
  (!q. ~A q ==> wpair l k t u n a (spare q) anywhere r z c p x nf vf = wpair l k t u n a anywhere anywhere r z c p x nf vf) ==>
  wpair l k t u n a A anywhere r z c p h nf vf = wpair l k t u n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wpair_def]; unfold [wpair_def]
  cases "l = 1"
  { cases "aok anywhere r n a (2 * k)"
    { have yes "aok A r n a (2 * k)"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a (2 * k)" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wmoved_enough: !x A l k t lane n a v r z c p h nf vf.
  (!q. ~A q ==> wmoved l k t lane n a v (spare q) anywhere r z c p x nf vf = wmoved l k t lane n a v anywhere anywhere r z c p x nf vf) ==>
  wmoved l k t lane n a v A anywhere r z c p h nf vf = wmoved l k t lane n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wmoved_def]; unfold [wmoved_def]
  cases "l = 1"
  { cases "aok anywhere r n a k"
    { have yes "aok A r n a k"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a k" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a k" { intro; have up "aok anywhere r n a k" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wmore_enough: !x A l b g k y t n a v r z c p h nf vf.
  (!q. ~A q ==> wmore l b g k y t n a v (spare q) anywhere r z c p x nf vf = wmore l b g k y t n a v anywhere anywhere r z c p x nf vf) ==>
  wmore l b g k y t n a v A anywhere r z c p h nf vf = wmore l b g k y t n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wmore_def]; unfold [wmore_def]
  cases "l = 1"
  { cases "aok anywhere r n a (y * g)"
    { have yes "aok A r n a (y * g)"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a (y * g)" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a (y * g)" { intro; have up "aok anywhere r n a (y * g)" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wpaired_enough: !x A l k t u n a v r z c p h nf vf.
  (!q. ~A q ==> wpaired l k t u n a v (spare q) anywhere r z c p x nf vf = wpaired l k t u n a v anywhere anywhere r z c p x nf vf) ==>
  wpaired l k t u n a v A anywhere r z c p h nf vf = wpaired l k t u n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wpaired_def]; unfold [wpaired_def]
  cases "l = 1"
  { cases "aok anywhere r n a (2 * k)"
    { have yes "aok A r n a (2 * k)"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a (2 * k)" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a (2 * k)" { intro; have up "aok anywhere r n a (2 * k)" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wmany_enough: !x A l g k t n a r z c p h nf vf.
  (!q. ~A q ==> wmany l g k t n a (spare q) anywhere r z c p x nf vf = wmany l g k t n a anywhere anywhere r z c p x nf vf) ==>
  wmany l g k t n a A anywhere r z c p h nf vf = wmany l g k t n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h1 [wmany_def]; unfold [wmany_def]
  cases "l = 1"
  { cases "aok anywhere r n a (16 * g)"
    { have yes "aok A r n a (16 * g)"
      { apply aok_enough { assumption }
        { intro; have no "~aok (spare (a + j)) r n a (16 * g)" { apply aok_spare; assumption }
          note w h1 "a + j"; simp_at w [h2, h3, no, mach_Mach_inj]; note o onward "p"; arith } }
      simp [h2, h3, yes] }
    { have no "~aok A r n a (16 * g)" { intro; have up "aok anywhere r n a (16 * g)" { apply aok_every "A"; assumption }; absurd }
      simp [h2, h3, no] } }
  { simp }
qed

theorem wgo_enough: !v g A r z c p h nf vf.
  (!q. ~A q ==> wgo v (spare q) anywhere r z c p g nf vf = wgo v anywhere anywhere r z c p g nf vf) ==>
  wgo v A anywhere r z c p h nf vf = wgo v anywhere anywhere r z c p h nf vf
proof
  apply winstr_induct
  repeat { intro; rewrite [wgo_def] >> { { unfold_at h1 [wgo_def]; apply wmem_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wpair_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wmany_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wmoved_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wmore_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wpaired_enough "g" >> assumption } | { simp } } }
qed

theorem go_enough: !i g A r z c p h nf vf.
  (!q. ~A q ==> go i (spare q) anywhere r z c p g nf vf = go i anywhere anywhere r z c p g nf vf) ==>
  go i A anywhere r z c p h nf vf = go i anywhere anywhere r z c p h nf vf
proof
  apply instr_induct
  repeat { intro; rewrite [go_def] >> { { unfold_at h1 [go_def]; apply ago_enough "x0" "g" >> assumption } | { unfold_at h1 [go_def]; apply vgo_enough "x0" "g" >> assumption } | { unfold_at h1 [go_def]; apply wgo_enough "x0" "g" >> assumption } | { simp } |
    { have yes "(A:num -> bool) (WADD (r x1) (r x2))"
      { by_cases "(A:num -> bool) (WADD (r x1) (r x2))" >> { assumption |
        { note w h1 "WADD (r x1) (r x2)"; simp_at w [go_def, spare_def, anywhere_def, mach_Mach_inj]; note o onward "p"; arith } } }
      simp [yes, anywhere_def] } |
    { cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD"
      { have yes "!j. j < 8 ==> (A:num -> bool) (r 31 + x1 + j)"
        { intro; by_cases "(A:num -> bool) (r 31 + x1 + j)" >> { assumption |
          { have no "~(!i. i < 8 ==> spare (r 31 + x1 + j) (r 31 + x1 + i))"
              { intro; have w "spare (r 31 + x1 + j) (r 31 + x1 + j)" { apply h6; assumption }
                unfold_at w [spare_def]; have e "r 31 + x1 + j = r 31 + x1 + j" { arith }; absurd }
            note w h1 "r 31 + x1 + j"; simp_at w [go_def, no, anywhere_def, mach_Mach_inj]; note o onward "p"; arith } } }
        simp [yes, anywhere_def] }
      { have n1 "~(MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (A:num -> bool) (r 31 + x1 + j)))" { intro; have b "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD" { conjs >> assumption }; absurd }
        have n2 "~(MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> anywhere (r 31 + x1 + j)))" { intro; have b "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD" { conjs >> assumption }; absurd }
        simp [n1, n2] } } |
    { cases "r x1 + 8 * r x2 + 8 < WORD"
      { have yes "!j. j < 8 ==> (A:num -> bool) (r x1 + 8 * r x2 + j)"
        { intro; by_cases "(A:num -> bool) (r x1 + 8 * r x2 + j)" >> { assumption |
          { have no "~(!i. i < 8 ==> spare (r x1 + 8 * r x2 + j) (r x1 + 8 * r x2 + i))"
              { intro; have w "spare (r x1 + 8 * r x2 + j) (r x1 + 8 * r x2 + j)" { apply h5; assumption }
                unfold_at w [spare_def]; have e "r x1 + 8 * r x2 + j = r x1 + 8 * r x2 + j" { arith }; absurd }
            note w h1 "r x1 + 8 * r x2 + j"; simp_at w [go_def, no, anywhere_def, mach_Mach_inj]; note o onward "p"; arith } } }
        simp [yes, anywhere_def] }
      { have n1 "~(r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (A:num -> bool) (r x1 + 8 * r x2 + j)))" { intro; have b "r x1 + 8 * r x2 + 8 < WORD" { conjs >> assumption }; absurd }
        have n2 "~(r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> anywhere (r x1 + 8 * r x2 + j)))" { intro; have b "r x1 + 8 * r x2 + 8 < WORD" { conjs >> assumption }; absurd }
        simp [n1, n2] } } } }
qed
