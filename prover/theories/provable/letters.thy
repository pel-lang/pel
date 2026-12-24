theorem spec_lettered_holds: spec_lettered_fit (@g. spec_lettered_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 0" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (((g a0 a1 a2 a3) * 256) + (load 4 a0 (a1 + ((DIFF (a3 + (a4 + 1)) 1) * 4))))"
  have some "spec_lettered_fit g"
  { unfold [spec_lettered_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_lettered_fit g" "g"
  assumption
qed

theorem spec_lettered_open: !g. spec_lettered_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (((g a4 a0 a1 a2 a3) * 256) + (load 4 a0 (a1 + ((DIFF (a3 + (a4 + 1)) 1) * 4)))))
proof intro; unfold_at h1 [spec_lettered_fit_def]; conjs >> assumption qed

theorem spec_lettered_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_lettered 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_lettered (a4 + 1) a0 a1 a2 a3 = (((spec_lettered a4 a0 a1 a2 a3) * 256) + (load 4 a0 (a1 + ((DIFF (a3 + (a4 + 1)) 1) * 4)))))
proof unfold [spec_lettered_def]; apply spec_lettered_open "@g. spec_lettered_fit g"; apply spec_lettered_holds qed

theorem spec_lettered_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_lettered 0 a0 a1 a2 a3 = 0
proof note u spec_lettered_unfold; cases u; assumption qed

theorem spec_lettered_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_lettered (a4 + 1) a0 a1 a2 a3 = (((spec_lettered a4 a0 a1 a2 a3) * 256) + (load 4 a0 (a1 + ((DIFF (a3 + (a4 + 1)) 1) * 4))))
proof note u spec_lettered_unfold; cases u; assumption qed

