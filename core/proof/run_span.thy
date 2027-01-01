theorem span_continue: !R W s u. runs R W s u ==> !t. runs R W u t ==> runs R W s t
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem span_then: !b u y g n o a e R W r z c h nf vf v zz cc nn ff d.
  span d a b R W r z c h nf vf u y g n o ==>
  span d b e R W u y g h n o v zz cc nn ff ==>
  a <= b ==> b <= e ==> span d a e R W r z c h nf vf v zz cc nn ff
proof
  intro; unfold_at h1 [span_def]; unfold_at h2 [span_def]; unfold [span_def]; conjs
  { apply reaches_trans "within a e (fetch h)" "R" "W" "Mach r z c a h nf vf" "Mach u y g b h n o"
    { apply widen_range "a" "e" "a" "b" >> { assumption | arith } }
    { apply widen_range "a" "e" "b" "e" >> { assumption | arith } } }
  { apply span_continue "R" "W" "Mach r z c a h nf vf" "Mach u y g b h n o" >> assumption }
  intro
  have kept "v i = u i" { apply h8 >> assumption }
  rewrite [kept]; apply h6 >> assumption
qed
