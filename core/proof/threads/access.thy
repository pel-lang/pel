theorem onward: !p. ~(WADD p 4 = p)
proof
  intro; unfold_at h1 [WADD_def]
  cases "p < WORD"
  { unfold_at h2 [WORD_def]; unfold_at h1 [WORD_def]; arith }
  { have m "MOD (p + 4) WORD < WORD" { have pos "0 < WORD" { arith [WORD_def] }; note d div_mod "p + 4" "WORD"; cases d; assumption }; arith }
qed

theorem anywhere_all: !q. anywhere q = T
proof intro; unfold [anywhere_def] qed

theorem aok_wide: !A R r n a k. covers A R ==> aok R r n a k ==> aok A r n a k
proof
  intro; unfold_at h2 [aok_def]; unfold_at h1 [covers_def]; unfold [aok_def]; conjs >> { assumption | { intro; apply h1; apply h4; assumption } | { intro; apply h1; apply h5; assumption } }
qed

theorem covers_all: !R. covers anywhere R
proof intro; unfold [covers_def, anywhere_def]; simp qed

theorem amem_grant: !R W g k kd t n a r s A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(amem k kd t n a r s R W z c p g nf vf = Mach r z c p g nf vf) ==>
  amem k kd t n a r s A B z c p h nf vf = amem k kd t n a r s anywhere anywhere z c p h nf vf
proof
  intro; unfold_at h3 [amem_def]; unfold [amem_def]
  cases "kd = 0"
  { cases "aok W r n a k"
    { have one "aok B r n a k" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a k" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok R r n a k"
    { have one "aok A r n a k" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a k" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem apair_grant: !R W g k kd l t u n a r s A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(apair k kd l t u n a r s R W z c p g nf vf = Mach r z c p g nf vf) ==>
  apair k kd l t u n a r s A B z c p h nf vf = apair k kd l t u n a r s anywhere anywhere z c p h nf vf
proof
  intro; unfold_at h3 [apair_def]; unfold [apair_def]
  cases "l = 0"
  { cases "aok W r n a (2 * k)"
    { have one "aok B r n a (2 * k)" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a (2 * k)" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok R r n a (2 * k)"
    { have one "aok A r n a (2 * k)" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a (2 * k)" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem vgo_grant: !v R g A r z c p h nf vf. covers A R ==>
  ~(vgo v R r z c p g nf vf = Mach r z c p g nf vf) ==>
  vgo v A r z c p h nf vf = vgo v anywhere r z c p h nf vf
proof
  apply vinstr_induct
  { intro; unfold_at h2 [vgo_def]; unfold [vgo_def]
    cases "!i. i < x0 ==> (R:num -> bool) (WADD (WADD (r x2) (r x3)) i)"
    { have one "!i. i < x0 ==> (A:num -> bool) (WADD (WADD (r x2) (r x3)) i)" { intro; unfold_at h1 [covers_def]; apply h1; apply h3; assumption }
      have two "!i. i < x0 ==> anywhere (WADD (WADD (r x2) (r x3)) i)" { intro; unfold [anywhere_def] }
      simp [one, two] }
    { simp_at h2 [h3]; absurd } }
  repeat { intro; simp }
qed

theorem ago_grant: !x R W g A B r z c p h nf vf. covers A R ==> covers B W ==>
  ~(ago x R W r z c p g nf vf = Mach r z c p g nf vf) ==>
  ago x A B r z c p h nf vf = ago x anywhere anywhere r z c p h nf vf
proof
  apply ainstr_induct
  repeat { intro; rewrite [ago_def] >> { { unfold_at h3 [ago_def]; apply amem_grant "R" "W" "g" >> assumption } | { unfold_at h3 [ago_def]; apply apair_grant "R" "W" "g" >> assumption } | { simp } } }
qed

theorem wmem_grant: !R W x l k t n a r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wmem l k t n a R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wmem l k t n a A B r z c p h nf vf = wmem l k t n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wmem_def, wload_def, wstore_def]; unfold [wmem_def, wload_def, wstore_def]
  cases "l = 1"
  { cases "aok R r n a k"
    { have one "aok A r n a k" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a k" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok W r n a k"
    { have one "aok B r n a k" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a k" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem wpair_grant: !R W x l k t u n a r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wpair l k t u n a R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wpair l k t u n a A B r z c p h nf vf = wpair l k t u n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wpair_def]; unfold [wpair_def]
  cases "l = 1"
  { cases "aok R r n a (2 * k)"
    { have one "aok A r n a (2 * k)" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a (2 * k)" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok W r n a (2 * k)"
    { have one "aok B r n a (2 * k)" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a (2 * k)" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem wmany_grant: !R W x l g k t n a r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wmany l g k t n a R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wmany l g k t n a A B r z c p h nf vf = wmany l g k t n a anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wmany_def]; unfold [wmany_def]
  cases "l = 1"
  { cases "aok R r n a (16 * g)"
    { have one "aok A r n a (16 * g)" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a (16 * g)" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok W r n a (16 * g)"
    { have one "aok B r n a (16 * g)" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a (16 * g)" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem wgo_grant: !v R W g A B r z c p h nf vf. covers A R ==> covers B W ==>
  ~(wgo v R W r z c p g nf vf = Mach r z c p g nf vf) ==>
  wgo v A B r z c p h nf vf = wgo v anywhere anywhere r z c p h nf vf
proof
  apply winstr_induct
  repeat { intro; rewrite [wgo_def] >> { { unfold_at h3 [wgo_def]; apply wmem_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wpair_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wmany_grant "R" "W" "g" >> assumption } | { simp } } }
qed

theorem go_grant: !i R W g A B r z c p h nf vf. covers A R ==> covers B W ==>
  ~(go i R W r z c p g nf vf = Mach r z c p g nf vf) ==>
  go i A B r z c p h nf vf = go i anywhere anywhere r z c p h nf vf
proof
  apply instr_induct
  repeat { intro; rewrite [go_def] >> { { unfold_at h3 [go_def]; apply ago_grant "x0" "R" "W" "g" >> assumption } | { unfold_at h3 [go_def]; apply vgo_grant "x0" "R" "g" >> assumption } | { unfold_at h3 [go_def]; apply wgo_grant "x0" "R" "W" "g" >> assumption } | { simp } |
    { cases "(R:num -> bool) (WADD (r x1) (r x2))"
      { have one "(A:num -> bool) (WADD (r x1) (r x2))" { unfold_at h1 [covers_def]; apply h1; assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } |
    { cases "(W:num -> bool) (WADD (r x1) (r x2))"
      { have one "(B:num -> bool) (WADD (r x1) (r x2))" { unfold_at h2 [covers_def]; apply h2; assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } |
    { cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + x1 + j))"
      { have one "!j. j < 8 ==> (A:num -> bool) (r 31 + x1 + j)" { intro; unfold_at h1 [covers_def]; apply h1; apply h6 >> assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } |
    { cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r x1 + 8 * r x2 + j))"
      { have one "!j. j < 8 ==> (A:num -> bool) (r x1 + 8 * r x2 + j)" { intro; unfold_at h1 [covers_def]; apply h1; apply h5 >> assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } |
    { cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r 31 + x1 + j))"
      { have one "!j. j < 8 ==> (B:num -> bool) (r 31 + x1 + j)" { intro; unfold_at h2 [covers_def]; apply h2; apply h6 >> assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } |
    { cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r x1 + 8 * r x2 + j))"
      { have one "!j. j < 8 ==> (B:num -> bool) (r x1 + 8 * r x2 + j)" { intro; unfold_at h2 [covers_def]; apply h2; apply h5 >> assumption }
        simp [h4, one, anywhere_def] }
      { unfold_at h3 [go_def]; simp_at h3 [h4]; absurd } } } }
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
  repeat { intro; rewrite [wgo_def] >> { { unfold_at h1 [wgo_def]; apply wmem_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wpair_enough "g" >> assumption } | { unfold_at h1 [wgo_def]; apply wmany_enough "g" >> assumption } | { simp } } }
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
