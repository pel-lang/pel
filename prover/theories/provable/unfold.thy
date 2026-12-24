theorem spec_new_holds: spec_new_fit (@g. spec_new_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 1" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (if ((g a0 a1 a2 a3) = 1) then (if ((spec_twin a0 a1 a2 a4 a3) = 0) then 1 else 0) else 0)"
  have some "spec_new_fit g"
  { unfold [spec_new_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_new_fit g" "g"
  assumption
qed
theorem spec_new_open: !g. spec_new_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (if ((g a4 a0 a1 a2 a3) = 1) then (if ((spec_twin a0 a1 a2 a4 a3) = 0) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_new_fit_def]; conjs >> assumption qed
theorem spec_new_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_new 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_new (a4 + 1) a0 a1 a2 a3 = (if ((spec_new a4 a0 a1 a2 a3) = 1) then (if ((spec_twin a0 a1 a2 a4 a3) = 0) then 1 else 0) else 0))
proof unfold [spec_new_def]; apply spec_new_open "@g. spec_new_fit g"; apply spec_new_holds qed

theorem spec_image_holds: spec_image_fit (@g. spec_image_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). a4" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ~((spec_field a0 a1 a2 a3 0) = 16) then a4 else (if ((spec_field a0 a1 a2 a3 1) = a4) then (spec_field a0 a1 a2 a3 2) else (g a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4)))"
  have some "spec_image_fit g"
  { unfold [spec_image_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_image_fit g" "g"
  assumption
qed
theorem spec_image_open: !g. spec_image_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = a4) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ~((spec_field a0 a1 a2 a3 0) = 16) then a4 else (if ((spec_field a0 a1 a2 a3 1) = a4) then (spec_field a0 a1 a2 a3 2) else (g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4))))
proof intro; unfold_at h1 [spec_image_fit_def]; conjs >> assumption qed
theorem spec_image_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_image 0 a0 a1 a2 a3 a4 = a4) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_image (a5 + 1) a0 a1 a2 a3 a4 = (if ~((spec_field a0 a1 a2 a3 0) = 16) then a4 else (if ((spec_field a0 a1 a2 a3 1) = a4) then (spec_field a0 a1 a2 a3 2) else (spec_image a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4))))
proof unfold [spec_image_def]; apply spec_image_open "@g. spec_image_fit g"; apply spec_image_holds qed

theorem spec_built_holds: spec_built_fit (@g. spec_built_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num -> num -> num) (a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). (if ((spec_field a0 a1 a2 a5 0) = 6) then (if ((spec_field a0 a1 a2 a7 0) = 6) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((g a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6 (spec_field a0 a1 a2 a7 1)) = 1) then (if ((g a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6 (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((spec_field a0 a1 a2 a7 0) = 7) then (if ((spec_field a0 a1 a2 a7 1) = (spec_field a0 a1 a2 a5 1)) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((g a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) (a6 + 1) (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_leaf a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0)))"
  have some "spec_built_fit g"
  { unfold [spec_built_fit_def]; split
    { intro; simp }
    { intro; have next "a8 + 1 = SUC a8" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_built_fit g" "g"
  assumption
qed
theorem spec_built_open: !g. spec_built_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). g 0 a0 a1 a2 a3 a4 a5 a6 a7 = 0) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). g (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if ((spec_field a0 a1 a2 a5 0) = 6) then (if ((spec_field a0 a1 a2 a7 0) = 6) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((g a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6 (spec_field a0 a1 a2 a7 1)) = 1) then (if ((g a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6 (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((spec_field a0 a1 a2 a7 0) = 7) then (if ((spec_field a0 a1 a2 a7 1) = (spec_field a0 a1 a2 a5 1)) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((g a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) (a6 + 1) (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_leaf a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0))))
proof intro; unfold_at h1 [spec_built_fit_def]; conjs >> assumption qed
theorem spec_built_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_built 0 a0 a1 a2 a3 a4 a5 a6 a7 = 0) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num) (a7:num). spec_built (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if ((spec_field a0 a1 a2 a5 0) = 6) then (if ((spec_field a0 a1 a2 a7 0) = 6) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((spec_built a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6 (spec_field a0 a1 a2 a7 1)) = 1) then (if ((spec_built a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6 (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((spec_field a0 a1 a2 a7 0) = 7) then (if ((spec_field a0 a1 a2 a7 1) = (spec_field a0 a1 a2 a5 1)) then (if ((spec_field a0 a1 a2 a7 3) = (spec_field a0 a1 a2 a5 3)) then (if ((spec_built a8 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) (a6 + 1) (spec_field a0 a1 a2 a7 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_leaf a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0))))
proof unfold [spec_built_def]; apply spec_built_open "@g. spec_built_fit g"; apply spec_built_holds qed

theorem spec_holds_holds: spec_holds_fit (@g. spec_holds_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((spec_field a0 a1 a2 a4 0) = 9) then (if ((spec_field a0 a1 a2 a4 1) = a3) then 1 else (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else 0)"
  have some "spec_holds_fit g"
  { unfold [spec_holds_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_holds_fit g" "g"
  assumption
qed
theorem spec_holds_open: !g. spec_holds_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a4 0) = 9) then (if ((spec_field a0 a1 a2 a4 1) = a3) then 1 else (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else 0))
proof intro; unfold_at h1 [spec_holds_fit_def]; conjs >> assumption qed
theorem spec_holds_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_holds 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_holds (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a4 0) = 9) then (if ((spec_field a0 a1 a2 a4 1) = a3) then 1 else (if ((spec_holds a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else 0))
proof unfold [spec_holds_def]; apply spec_holds_open "@g. spec_holds_fit g"; apply spec_holds_holds qed

theorem spec_span_holds: spec_span_fit (@g. spec_span_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 1) = a5) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else (if ((spec_has a0 a1 a2 (spec_field a0 a1 a2 a3 1) a6) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else 0))))"
  have some "spec_span_fit g"
  { unfold [spec_span_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_span_fit g" "g"
  assumption
qed
theorem spec_span_open: !g. spec_span_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 1) = a5) then (if ((g a7 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else (if ((spec_has a0 a1 a2 (spec_field a0 a1 a2 a3 1) a6) = 1) then (if ((g a7 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else 0)))))
proof intro; unfold_at h1 [spec_span_fit_def]; conjs >> assumption qed
theorem spec_span_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_span 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_span (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 1) = a5) then (if ((spec_span a7 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else (if ((spec_has a0 a1 a2 (spec_field a0 a1 a2 a3 1) a6) = 1) then (if ((spec_span a7 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4 a5 a6) = 1) then 1 else 0) else 0)))))
proof unfold [spec_span_def]; apply spec_span_open "@g. spec_span_fit g"; apply spec_span_holds qed

theorem spec_avoid_holds: spec_avoid_fit (@g. spec_avoid_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((spec_field a0 a1 a2 a4 0) = 8) then 1 else (if ((spec_done a0 a1 a2 0 a3 (spec_field a0 a1 a2 a4 1) 0 (spec_field a0 a1 a2 a4 1)) = 1) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else 0))"
  have some "spec_avoid_fit g"
  { unfold [spec_avoid_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_avoid_fit g" "g"
  assumption
qed
theorem spec_avoid_open: !g. spec_avoid_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a4 0) = 8) then 1 else (if ((spec_done a0 a1 a2 0 a3 (spec_field a0 a1 a2 a4 1) 0 (spec_field a0 a1 a2 a4 1)) = 1) then (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else 0)))
proof intro; unfold_at h1 [spec_avoid_fit_def]; conjs >> assumption qed
theorem spec_avoid_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_avoid 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_avoid (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a4 0) = 8) then 1 else (if ((spec_done a0 a1 a2 0 a3 (spec_field a0 a1 a2 a4 1) 0 (spec_field a0 a1 a2 a4 1)) = 1) then (if ((spec_avoid a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else 0)))
proof unfold [spec_avoid_def]; apply spec_avoid_open "@g. spec_avoid_fit g"; apply spec_avoid_holds qed

theorem spec_recast_holds: spec_recast_fit (@g. spec_recast_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num) (a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). (if ((spec_field a0 a1 a2 a4 0) = 0) then (if (a5 = (spec_image (a3 + 1) a0 a1 a2 a3 a4)) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 8) then (if (a5 = a4) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((spec_field a0 a1 a2 a5 0) = 1) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 3) = (spec_field a0 a1 a2 a4 3)) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1) (spec_field a0 a1 a2 a5 1)) = 1) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if (3 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 2) = (spec_field a0 a1 a2 a4 2)) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then 1 else 0) else 0) else 0) else 0) else 0) else 0))))))"
  have some "spec_recast_fit g"
  { unfold [spec_recast_fit_def]; split
    { intro; simp }
    { intro; have next "a6 + 1 = SUC a6" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_recast_fit g" "g"
  assumption
qed
theorem spec_recast_open: !g. spec_recast_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). g 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). g (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((spec_field a0 a1 a2 a4 0) = 0) then (if (a5 = (spec_image (a3 + 1) a0 a1 a2 a3 a4)) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 8) then (if (a5 = a4) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((spec_field a0 a1 a2 a5 0) = 1) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 3) = (spec_field a0 a1 a2 a4 3)) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1) (spec_field a0 a1 a2 a5 1)) = 1) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if (3 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 2) = (spec_field a0 a1 a2 a4 2)) then (if ((g a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then 1 else 0) else 0) else 0) else 0) else 0) else 0)))))))
proof intro; unfold_at h1 [spec_recast_fit_def]; conjs >> assumption qed
theorem spec_recast_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). spec_recast 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num). spec_recast (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((spec_field a0 a1 a2 a4 0) = 0) then (if (a5 = (spec_image (a3 + 1) a0 a1 a2 a3 a4)) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 8) then (if (a5 = a4) then 1 else 0) else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((spec_field a0 a1 a2 a5 0) = 1) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 3) = (spec_field a0 a1 a2 a4 3)) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1) (spec_field a0 a1 a2 a5 1)) = 1) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((spec_field a0 a1 a2 a5 0) = 7) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2) (spec_field a0 a1 a2 a5 2)) = 1) then 1 else 0) else 0) else 0) else (if (3 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((spec_field a0 a1 a2 a5 0) = (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a5 1) = (spec_field a0 a1 a2 a4 1)) then (if ((spec_field a0 a1 a2 a5 2) = (spec_field a0 a1 a2 a4 2)) then (if ((spec_recast a6 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3) (spec_field a0 a1 a2 a5 3)) = 1) then 1 else 0) else 0) else 0) else 0) else 0) else 0)))))))
proof unfold [spec_recast_def]; apply spec_recast_open "@g. spec_recast_fit g"; apply spec_recast_holds qed

theorem spec_finds_holds: spec_finds_fit (@g. spec_finds_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). (if ((spec_field a0 a1 a2 a6 0) = 9) then (if ((spec_moves a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 1)) = 1) then 1 else (if ((g a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 2)) = 1) then 1 else 0)) else 0)"
  have some "spec_finds_fit g"
  { unfold [spec_finds_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_finds_fit g" "g"
  assumption
qed
theorem spec_finds_open: !g. spec_finds_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_field a0 a1 a2 a6 0) = 9) then (if ((spec_moves a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 1)) = 1) then 1 else (if ((g a7 a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 2)) = 1) then 1 else 0)) else 0))
proof intro; unfold_at h1 [spec_finds_fit_def]; conjs >> assumption qed
theorem spec_finds_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_finds 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_finds (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_field a0 a1 a2 a6 0) = 9) then (if ((spec_moves a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 1)) = 1) then 1 else (if ((spec_finds a7 a0 a1 a2 a3 a4 a5 (spec_field a0 a1 a2 a6 2)) = 1) then 1 else 0)) else 0))
proof unfold [spec_finds_def]; apply spec_finds_open "@g. spec_finds_fit g"; apply spec_finds_holds qed

theorem spec_images_holds: spec_images_fit (@g. spec_images_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). (if ((spec_field a0 a1 a2 a5 0) = 8) then 1 else (if ((spec_finds (a6 + 1) a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6) = 1) then (if ((g a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6) = 1) then 1 else 0) else 0))"
  have some "spec_images_fit g"
  { unfold [spec_images_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_images_fit g" "g"
  assumption
qed
theorem spec_images_open: !g. spec_images_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_field a0 a1 a2 a5 0) = 8) then 1 else (if ((spec_finds (a6 + 1) a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6) = 1) then (if ((g a7 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6) = 1) then 1 else 0) else 0)))
proof intro; unfold_at h1 [spec_images_fit_def]; conjs >> assumption qed
theorem spec_images_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_images 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num) (a5:num) (a6:num). spec_images (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_field a0 a1 a2 a5 0) = 8) then 1 else (if ((spec_finds (a6 + 1) a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 1) a6) = 1) then (if ((spec_images a7 a0 a1 a2 a3 a4 (spec_field a0 a1 a2 a5 2) a6) = 1) then 1 else 0) else 0)))
proof unfold [spec_images_def]; apply spec_images_open "@g. spec_images_fit g"; apply spec_images_holds qed

theorem spec_occurs_holds: spec_occurs_fit (@g. spec_occurs_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1)) = 1) then 1 else (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if (4 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((g a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else 0) else 0) else 0)))))"
  have some "spec_occurs_fit g"
  { unfold [spec_occurs_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_occurs_fit g" "g"
  assumption
qed

theorem spec_occurs_open: !g. spec_occurs_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1)) = 1) then 1 else (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if (4 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((g a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else 0) else 0) else 0))))))
proof intro; unfold_at h1 [spec_occurs_fit_def]; conjs >> assumption qed

theorem spec_occurs_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_occurs 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_occurs (a5 + 1) a0 a1 a2 a3 a4 = (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1)) = 1) then 1 else (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if (4 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else 0) else 0) else 0))))))
proof unfold [spec_occurs_def]; apply spec_occurs_open "@g. spec_occurs_fit g"; apply spec_occurs_holds qed

theorem spec_occurs_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_occurs 0 a0 a1 a2 a3 a4 = 0
proof note u spec_occurs_unfold; cases u; assumption qed

theorem spec_occurs_next: !(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_occurs (a5 + 1) a0 a1 a2 a3 a4 = (if (a3 = a4) then 1 else (if ((spec_field a0 a1 a2 a4 0) = 1) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a4) = 1) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 1)) = 1) then 1 else (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if ((spec_field a0 a1 a2 a4 0) = 7) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 2)) = 1) then 1 else 0)) else (if (4 <= (spec_field a0 a1 a2 a4 0)) then (if ((spec_field a0 a1 a2 a4 0) <= 5) then (if ((spec_occurs a5 a0 a1 a2 a3 (spec_field a0 a1 a2 a4 3)) = 1) then 1 else 0) else 0) else 0)))))
proof note u spec_occurs_unfold; cases u; assumption qed

theorem spec_needed_holds: spec_needed_fit (@g. spec_needed_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 17) then (if ((spec_occurs (a4 + 1) a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else 0))"
  have some "spec_needed_fit g"
  { unfold [spec_needed_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_needed_fit g" "g"
  assumption
qed

theorem spec_needed_open: !g. spec_needed_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 17) then (if ((spec_occurs (a4 + 1) a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else 0)))
proof intro; unfold_at h1 [spec_needed_fit_def]; conjs >> assumption qed

theorem spec_needed_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_needed 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_needed (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 17) then (if ((spec_occurs (a4 + 1) a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((spec_needed a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else 0)))
proof unfold [spec_needed_def]; apply spec_needed_open "@g. spec_needed_fit g"; apply spec_needed_holds qed

theorem spec_needed_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_needed 0 a0 a1 a2 a3 a4 = 0
proof note u spec_needed_unfold; cases u; assumption qed

theorem spec_needed_next: !(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_needed (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 17) then (if ((spec_occurs (a4 + 1) a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((spec_needed a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else 0))
proof note u spec_needed_unfold; cases u; assumption qed


theorem spec_covered_holds: spec_covered_fit (@g. spec_covered_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 0) then (if ((spec_occurs (a4 + 1) a0 a1 a2 a3 a4) = 1) then 1 else 0) else (if ((spec_field a0 a1 a2 a3 0) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a3) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if ((spec_field a0 a1 a2 a3 0) = 7) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if (4 <= (spec_field a0 a1 a2 a3 0)) then (if ((spec_field a0 a1 a2 a3 0) <= 5) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then 1 else 0) else 0) else 0))))))"
  have some "spec_covered_fit g"
  { unfold [spec_covered_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_covered_fit g" "g"
  assumption
qed
theorem spec_covered_open: !g. spec_covered_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 0) then (if ((spec_occurs (a4 + 1) a0 a1 a2 a3 a4) = 1) then 1 else 0) else (if ((spec_field a0 a1 a2 a3 0) = 1) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a3) = 1) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if ((spec_field a0 a1 a2 a3 0) = 7) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if (4 <= (spec_field a0 a1 a2 a3 0)) then (if ((spec_field a0 a1 a2 a3 0) <= 5) then (if ((g a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then 1 else 0) else 0) else 0)))))))
proof intro; unfold_at h1 [spec_covered_fit_def]; conjs >> assumption qed
theorem spec_covered_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_covered 0 a0 a1 a2 a3 a4 = 0) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_covered (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 a3 0) = 0) then (if ((spec_occurs (a4 + 1) a0 a1 a2 a3 a4) = 1) then 1 else 0) else (if ((spec_field a0 a1 a2 a3 0) = 1) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else (if ((spec_forks a0 a1 a2 a3) = 1) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 1) a4) = 1) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if ((spec_field a0 a1 a2 a3 0) = 7) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 2) a4) = 1) then 1 else 0) else 0) else (if (4 <= (spec_field a0 a1 a2 a3 0)) then (if ((spec_field a0 a1 a2 a3 0) <= 5) then (if ((spec_covered a5 a0 a1 a2 (spec_field a0 a1 a2 a3 3) a4) = 1) then 1 else 0) else 0) else 0)))))))
proof unfold [spec_covered_def]; apply spec_covered_open "@g. spec_covered_fit g"; apply spec_covered_holds qed

theorem spec_params_holds: spec_params_fit (@g. spec_params_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 0" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 (spec_field a0 a1 a2 a3 1) 0) = 0) then (if ((g a0 a1 a2 (spec_field a0 a1 a2 a3 2)) = 1) then 1 else 0) else 0))"
  have some "spec_params_fit g"
  { unfold [spec_params_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_params_fit g" "g"
  assumption
qed
theorem spec_params_open: !g. spec_params_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 (spec_field a0 a1 a2 a3 1) 0) = 0) then (if ((g a4 a0 a1 a2 (spec_field a0 a1 a2 a3 2)) = 1) then 1 else 0) else 0)))
proof intro; unfold_at h1 [spec_params_fit_def]; conjs >> assumption qed
theorem spec_params_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_params 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_params (a4 + 1) a0 a1 a2 a3 = (if ((spec_field a0 a1 a2 a3 0) = 8) then 1 else (if ((spec_field a0 a1 a2 (spec_field a0 a1 a2 a3 1) 0) = 0) then (if ((spec_params a4 a0 a1 a2 (spec_field a0 a1 a2 a3 2)) = 1) then 1 else 0) else 0)))
proof unfold [spec_params_def]; apply spec_params_open "@g. spec_params_fit g"; apply spec_params_holds qed
