define covers (D:num -> bool) (R:num -> bool) = !q. R q ==> D q;

define anywhere = \q:num. T;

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

theorem wmoved_grant: !R W x l k t lane n a v r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wmoved l k t lane n a v R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wmoved l k t lane n a v A B r z c p h nf vf = wmoved l k t lane n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wmoved_def]; unfold [wmoved_def]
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

theorem wmore_grant: !R W x l b g k y t n a v r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wmore l b g k y t n a v R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wmore l b g k y t n a v A B r z c p h nf vf = wmore l b g k y t n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wmore_def]; unfold [wmore_def]
  cases "l = 1"
  { cases "aok R r n a (y * g)"
    { have one "aok A r n a (y * g)" { apply aok_wide "A" "R" >> assumption }
      have two "aok anywhere r n a (y * g)" { apply aok_wide "anywhere" "R" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
  { cases "aok W r n a (y * g)"
    { have one "aok B r n a (y * g)" { apply aok_wide "B" "W" >> assumption }
      have two "aok anywhere r n a (y * g)" { apply aok_wide "anywhere" "W" { apply covers_all } { assumption } }
      simp [h4, one, two] }
    { simp_at h3 [h4, h5]; absurd } }
qed

theorem wpaired_grant: !R W x l k t u n a v r A B z c p h nf vf. covers A R ==> covers B W ==>
  ~(wpaired l k t u n a v R W r z c p x nf vf = Mach r z c p x nf vf) ==>
  wpaired l k t u n a v A B r z c p h nf vf = wpaired l k t u n a v anywhere anywhere r z c p h nf vf
proof
  intro; unfold_at h3 [wpaired_def]; unfold [wpaired_def]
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
  repeat { intro; rewrite [wgo_def] >> { { unfold_at h3 [wgo_def]; apply wmem_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wmoved_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wmore_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wpair_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wpaired_grant "R" "W" "g" >> assumption } | { unfold_at h3 [wgo_def]; apply wmany_grant "R" "W" "g" >> assumption } | { simp } } }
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
