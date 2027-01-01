define pack_fixed (v:num -> num) (u:num -> num) =
  (!j. j < 64 ==> u j = v j) /\
  (!j. 16 <= j ==> ~scratch j ==> u j = v j) /\
  (!j. 23 <= j ==> vget u j = vget v j);

theorem pack_same: !v. pack_fixed v v
proof intro; unfold [pack_fixed_def]; simp qed

theorem pack_trans: !b a c. pack_fixed a b ==> pack_fixed b c ==> pack_fixed a c
proof
  intro; unfold_at h1 [pack_fixed_def]; unfold_at h2 [pack_fixed_def]; unfold [pack_fixed_def]
  conjs
  { intro; have eq "c j = b j" { apply h2; assumption }; rewrite [eq]; apply h1; assumption }
  { intro; have eq "c j = b j" { apply h5 >> assumption }; rewrite [eq]; apply h3 >> assumption }
  { intro; have eq "vget c j = vget b j" { apply h6; assumption }; rewrite [eq]; apply h4; assumption }
qed

theorem pack_vec: !v u d a. pack_fixed v u ==> (d < 8 \/ 16 <= d) ==> d < 23 ==>
  pack_fixed v (setv u d a)
proof
  intro; unfold_at h1 [pack_fixed_def]; unfold [pack_fixed_def]
  conjs
  { intro; have seen "setv u d a j = u j" { apply setv_other; left; arith }; rewrite [seen]; apply h1; assumption }
  { intro; have seen "setv u d a j = u j"
    { apply setv_other; cases "j < 64 + 16 * d" { left; assumption }
      right; cases "64 + 16 * d + 16 <= j" { assumption }
      have saved "scratch j"
      { unfold [scratch_def]; split { arith }; cases h2 { left; arith } { right; split >> arith } }
      simp_at h7 [saved] }
    rewrite [seen]; apply h4 >> assumption }
  { intro; have seen "vget (setv u d a) j = vget u j" { apply vget_above; arith }; rewrite [seen]; apply h5; assumption }
qed

theorem pack_update: !v u d a. pack_fixed v u ==> d < 16 ==>
  pack_fixed (UPDATE v d a) (UPDATE u d a)
proof
  intro; unfold_at h1 [pack_fixed_def]; unfold [pack_fixed_def]
  conjs
  { intro; have eq "u j = v j" { apply h1; assumption }; rewrite [UPDATE_def, eq] }
  { intro; have eq "u j = v j" { apply h3 >> assumption }; rewrite [UPDATE_def, eq] }
  { intro
    have next "vget (UPDATE u d a) j = vget u j" { apply vget_upd; arith }
    have prev "vget (UPDATE v d a) j = vget v j" { apply vget_upd; arith }
    rewrite [next, prev]; apply h4; assumption }
qed

define pack_tables (v:num -> num) =
  v 9 = 578721382704613384 /\
  vget v 23 = vall 4112 /\
  vget v 24 = vall 158782817667724909582135624279842383188 /\
  vget v 25 = vall 325796146621045775713516282589746 /\
  vget v 26 = vall 158798437896437949597794739394448947062 /\
  vget v 28 = vall (lane_spread 0 8 0 0) /\
  vget v 29 = vall (lane_spread 0 15 0 0) /\
  vget v 30 = vall (lane_spread 3 9838263503687778304 0 0) /\
  vget v 31 = vall (lane_spread 2 134480385 0 0);
