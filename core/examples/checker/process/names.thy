theorem spec_word_from_holds: spec_word_from_fit (@g. spec_word_from_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((a0 (a1 + a3)) = 0) then (a3 + 1) else (g a0 a1 a2))"
  have some "spec_word_from_fit g"
  { unfold [spec_word_from_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_word_from_fit g" "g"
  assumption
qed

theorem spec_word_from_open: !g. spec_word_from_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (a3 + 1) else (g a3 a0 a1 a2)))
proof intro; unfold_at h1 [spec_word_from_fit_def]; conjs >> assumption qed

theorem spec_word_from_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_word_from 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_word_from (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (a3 + 1) else (spec_word_from a3 a0 a1 a2)))
proof unfold [spec_word_from_def]; apply spec_word_from_open "@g. spec_word_from_fit g"; apply spec_word_from_holds qed

theorem spec_word_from_0: !(a0:num -> num) (a1:num) (a2:num). spec_word_from 0 a0 a1 a2 = 0
proof note u spec_word_from_unfold; cases u; assumption qed

theorem spec_word_from_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_word_from (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (a3 + 1) else (spec_word_from a3 a0 a1 a2))
proof note u spec_word_from_unfold; cases u; assumption qed

theorem spec_word_value_holds: spec_word_value_fit (@g. spec_word_value_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 0" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (((g a0 a1 a2 a3) * 256) + (a0 (a1 + (DIFF (a3 + (a4 + 1)) 1))))"
  have some "spec_word_value_fit g"
  { unfold [spec_word_value_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_word_value_fit g" "g"
  assumption
qed

theorem spec_word_value_open: !g. spec_word_value_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (((g a4 a0 a1 a2 a3) * 256) + (a0 (a1 + (DIFF (a3 + (a4 + 1)) 1)))))
proof intro; unfold_at h1 [spec_word_value_fit_def]; conjs >> assumption qed

theorem spec_word_value_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_word_value 0 a0 a1 a2 a3 = 0) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_word_value (a4 + 1) a0 a1 a2 a3 = (((spec_word_value a4 a0 a1 a2 a3) * 256) + (a0 (a1 + (DIFF (a3 + (a4 + 1)) 1)))))
proof unfold [spec_word_value_def]; apply spec_word_value_open "@g. spec_word_value_fit g"; apply spec_word_value_holds qed

theorem spec_word_value_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_word_value 0 a0 a1 a2 a3 = 0
proof note u spec_word_value_unfold; cases u; assumption qed

theorem spec_word_value_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_word_value (a4 + 1) a0 a1 a2 a3 = (((spec_word_value a4 a0 a1 a2 a3) * 256) + (a0 (a1 + (DIFF (a3 + (a4 + 1)) 1))))
proof note u spec_word_value_unfold; cases u; assumption qed

theorem spec_word_role_holds: spec_word_role_fit (@g. spec_word_role_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ~((a0 (a1 + a3)) = 0) then (g a0 a1 a2) else (spec_role_after (g a0 a1 a2) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 3255368509527782260) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 12716317700745571) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 49673048515685)))"
  have some "spec_word_role_fit g"
  { unfold [spec_word_role_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_word_role_fit g" "g"
  assumption
qed

theorem spec_word_role_open: !g. spec_word_role_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ~((a0 (a1 + a3)) = 0) then (g a3 a0 a1 a2) else (spec_role_after (g a3 a0 a1 a2) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 3255368509527782260) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 12716317700745571) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 49673048515685))))
proof intro; unfold_at h1 [spec_word_role_fit_def]; conjs >> assumption qed

theorem spec_word_role_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_word_role 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_word_role (a3 + 1) a0 a1 a2 = (if ~((a0 (a1 + a3)) = 0) then (spec_word_role a3 a0 a1 a2) else (spec_role_after (spec_word_role a3 a0 a1 a2) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 3255368509527782260) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 12716317700745571) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 49673048515685))))
proof unfold [spec_word_role_def]; apply spec_word_role_open "@g. spec_word_role_fit g"; apply spec_word_role_holds qed

theorem spec_word_role_0: !(a0:num -> num) (a1:num) (a2:num). spec_word_role 0 a0 a1 a2 = 0
proof note u spec_word_role_unfold; cases u; assumption qed

theorem spec_word_role_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_word_role (a3 + 1) a0 a1 a2 = (if ~((a0 (a1 + a3)) = 0) then (spec_word_role a3 a0 a1 a2) else (spec_role_after (spec_word_role a3 a0 a1 a2) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 3255368509527782260) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 12716317700745571) (spec_word_says a0 a1 a2 (spec_word_from a3 a0 a1 a2) a3 49673048515685)))
proof note u spec_word_role_unfold; cases u; assumption qed

theorem spec_names_missed_holds: spec_names_missed_fit (@g. spec_names_missed_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). 0" "\(g:(num -> num) -> num -> num -> num -> (num -> num) -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). (if ((a3 + (a7 + 1)) <= a2) then (if ((a0 (a1 + (DIFF (a3 + (a7 + 1)) 1))) = (a4 (a5 + a7))) then (g a0 a1 a2 a3 a4 a5 a6) else 1) else 1)"
  have some "spec_names_missed_fit g"
  { unfold [spec_names_missed_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_names_missed_fit g" "g"
  assumption
qed

theorem spec_names_missed_open: !g. spec_names_missed_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((a3 + (a7 + 1)) <= a2) then (if ((a0 (a1 + (DIFF (a3 + (a7 + 1)) 1))) = (a4 (a5 + a7))) then (g a7 a0 a1 a2 a3 a4 a5 a6) else 1) else 1))
proof intro; unfold_at h1 [spec_names_missed_fit_def]; conjs >> assumption qed

theorem spec_names_missed_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_names_missed 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_names_missed (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((a3 + (a7 + 1)) <= a2) then (if ((a0 (a1 + (DIFF (a3 + (a7 + 1)) 1))) = (a4 (a5 + a7))) then (spec_names_missed a7 a0 a1 a2 a3 a4 a5 a6) else 1) else 1))
proof unfold [spec_names_missed_def]; apply spec_names_missed_open "@g. spec_names_missed_fit g"; apply spec_names_missed_holds qed

theorem spec_names_missed_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_names_missed 0 a0 a1 a2 a3 a4 a5 a6 = 0
proof note u spec_names_missed_unfold; cases u; assumption qed

theorem spec_names_missed_next: !(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_names_missed (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((a3 + (a7 + 1)) <= a2) then (if ((a0 (a1 + (DIFF (a3 + (a7 + 1)) 1))) = (a4 (a5 + a7))) then (spec_names_missed a7 a0 a1 a2 a3 a4 a5 a6) else 1) else 1)
proof note u spec_names_missed_unfold; cases u; assumption qed

theorem spec_names_asked_holds: spec_names_asked_fit (@g. spec_names_asked_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). 0" "\(g:(num -> num) -> num -> num -> (num -> num) -> num -> num -> num) (a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). (if ((a3 (a4 + a6)) = 0) then (if ((spec_word_role a6 a3 a4 a5) = 3) then (if ((spec_word_says a3 a4 a5 (spec_word_from a6 a3 a4 a5) a6 49673048515685) = 0) then (if ((g a0 a1 a2 a3 a4 a5) = 18446744073709551615) then 18446744073709551615 else (if ((a6 + 1) < (spec_word_from a6 a3 a4 a5)) then 18446744073709551615 else (if ~((spec_names_missed (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)) a0 a1 a2 (g a0 a1 a2 a3 a4 a5) a3 (a4 + (spec_word_from a6 a3 a4 a5)) (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5))) = 0) then 18446744073709551615 else ((g a0 a1 a2 a3 a4 a5) + (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)))))) else (g a0 a1 a2 a3 a4 a5)) else (g a0 a1 a2 a3 a4 a5)) else (g a0 a1 a2 a3 a4 a5))"
  have some "spec_names_asked_fit g"
  { unfold [spec_names_asked_fit_def]; split
    { intro; simp }
    { intro; have next "a6 + 1 = SUC a6" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_names_asked_fit g" "g"
  assumption
qed

theorem spec_names_asked_open: !g. spec_names_asked_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((a3 (a4 + a6)) = 0) then (if ((spec_word_role a6 a3 a4 a5) = 3) then (if ((spec_word_says a3 a4 a5 (spec_word_from a6 a3 a4 a5) a6 49673048515685) = 0) then (if ((g a6 a0 a1 a2 a3 a4 a5) = 18446744073709551615) then 18446744073709551615 else (if ((a6 + 1) < (spec_word_from a6 a3 a4 a5)) then 18446744073709551615 else (if ~((spec_names_missed (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)) a0 a1 a2 (g a6 a0 a1 a2 a3 a4 a5) a3 (a4 + (spec_word_from a6 a3 a4 a5)) (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5))) = 0) then 18446744073709551615 else ((g a6 a0 a1 a2 a3 a4 a5) + (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)))))) else (g a6 a0 a1 a2 a3 a4 a5)) else (g a6 a0 a1 a2 a3 a4 a5)) else (g a6 a0 a1 a2 a3 a4 a5)))
proof intro; unfold_at h1 [spec_names_asked_fit_def]; conjs >> assumption qed

theorem spec_names_asked_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_names_asked 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_names_asked (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((a3 (a4 + a6)) = 0) then (if ((spec_word_role a6 a3 a4 a5) = 3) then (if ((spec_word_says a3 a4 a5 (spec_word_from a6 a3 a4 a5) a6 49673048515685) = 0) then (if ((spec_names_asked a6 a0 a1 a2 a3 a4 a5) = 18446744073709551615) then 18446744073709551615 else (if ((a6 + 1) < (spec_word_from a6 a3 a4 a5)) then 18446744073709551615 else (if ~((spec_names_missed (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)) a0 a1 a2 (spec_names_asked a6 a0 a1 a2 a3 a4 a5) a3 (a4 + (spec_word_from a6 a3 a4 a5)) (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5))) = 0) then 18446744073709551615 else ((spec_names_asked a6 a0 a1 a2 a3 a4 a5) + (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)))))) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5)) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5)) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5)))
proof unfold [spec_names_asked_def]; apply spec_names_asked_open "@g. spec_names_asked_fit g"; apply spec_names_asked_holds qed

theorem spec_names_asked_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_names_asked 0 a0 a1 a2 a3 a4 a5 = 0
proof note u spec_names_asked_unfold; cases u; assumption qed

theorem spec_names_asked_next: !(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_names_asked (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((a3 (a4 + a6)) = 0) then (if ((spec_word_role a6 a3 a4 a5) = 3) then (if ((spec_word_says a3 a4 a5 (spec_word_from a6 a3 a4 a5) a6 49673048515685) = 0) then (if ((spec_names_asked a6 a0 a1 a2 a3 a4 a5) = 18446744073709551615) then 18446744073709551615 else (if ((a6 + 1) < (spec_word_from a6 a3 a4 a5)) then 18446744073709551615 else (if ~((spec_names_missed (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)) a0 a1 a2 (spec_names_asked a6 a0 a1 a2 a3 a4 a5) a3 (a4 + (spec_word_from a6 a3 a4 a5)) (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5))) = 0) then 18446744073709551615 else ((spec_names_asked a6 a0 a1 a2 a3 a4 a5) + (DIFF (a6 + 1) (spec_word_from a6 a3 a4 a5)))))) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5)) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5)) else (spec_names_asked a6 a0 a1 a2 a3 a4 a5))
proof note u spec_names_asked_unfold; cases u; assumption qed

theorem word_begins: !j h s f g. (f = 0 \/ f = g + 1 /\ h (s + g) = 0) ==> (!x. f <= x ==> x < f + j ==> 0 < h (s + x)) ==> !k. spec_word_from (f + j) h s k = f
proof
  apply num_induct
  { intro; have e "f + 0 = f" { arith }; rewrite [e]; cases h1 { rewrite [h1, spec_word_from_0] }
    rewrite [h1, spec_word_from_next]; simp [h3] }
  intro; have e "f + SUC n = f + n + 1" { arith }; have pz "0 < h (s + (f + n))" { apply h3 >> arith }; have nz "~(h (s + (f + n)) = 0)" { arith }
  rewrite [e, spec_word_from_next]; simp [nz]; apply h1 "h" "s" "f" "g" { assumption } { intro; apply h3 >> arith }
qed

theorem role_stays: !j h s f k. (!x. f <= x ==> x < f + j ==> 0 < h (s + x)) ==> spec_word_role (f + j) h s k = spec_word_role f h s k
proof
  apply num_induct
  { intro; have e "f + 0 = f" { arith }; rewrite [e, reflexive] }
  intro; have e "f + SUC n = f + n + 1" { arith }; have pz "0 < h (s + (f + n))" { apply h2 >> arith }; have nz "~(h (s + (f + n)) = 0)" { arith }
  rewrite [e, spec_word_role_next]; simp [nz]; apply h1; intro; apply h2 >> arith
qed

theorem asked_stays: !j h s f k q t w. (!x. f <= x ==> x < f + j ==> 0 < h (s + x)) ==> spec_names_asked (f + j) q t w h s k = spec_names_asked f q t w h s k
proof
  apply num_induct
  { intro; have e "f + 0 = f" { arith }; rewrite [e, reflexive] }
  intro; have e "f + SUC n = f + n + 1" { arith }; have pz "0 < h (s + (f + n))" { apply h2 >> arith }; have nz "~(h (s + (f + n)) = 0)" { arith }
  rewrite [e, spec_names_asked_next]; simp [nz]; apply h1; intro; apply h2 >> arith
qed

theorem word_ends: !h s f z g k. f <= z ==> (f = 0 \/ f = g + 1 /\ h (s + g) = 0) ==> (!x. f <= x ==> x < z ==> 0 < h (s + x)) ==>
  spec_word_from z h s k = f /\ spec_word_role z h s k = spec_word_role f h s k /\ (!q t w. spec_names_asked z q t w h s k = spec_names_asked f q t w h s k)
proof
  intro; have e "f + DIFF z f = z" { diffs; arith }
  have a "spec_word_from (f + DIFF z f) h s k = f" { apply word_begins "DIFF z f" "h" "s" "f" "g" { assumption } { intro; apply h3 { assumption } { diffs; arith } } }
  have b "spec_word_role (f + DIFF z f) h s k = spec_word_role f h s k" { apply role_stays; intro; apply h3 { assumption } { diffs; arith } }
  have c "!q t w. spec_names_asked (f + DIFF z f) q t w h s k = spec_names_asked f q t w h s k" { intro; apply asked_stays; intro; apply h3 { assumption } { diffs; arith } }
  unfold_at a [e]; unfold_at b [e]; unfold_at c [e]; conjs >> assumption
qed

theorem value_step: !m h s k f. spec_word_value (m + 1) h s k f = spec_word_value m h s k f * 256 + h (s + (f + m))
proof intro; have e "DIFF (f + (m + 1)) 1 = f + m" { diffs; arith }; rewrite [spec_word_value_next, e, reflexive] qed

theorem peel: !m h s k f v d b. spec_word_value m h s k f = v ==> v = d * 256 + b ==> b < 256 ==> 0 < v ==> (!x. f <= x ==> x < f + m ==> h (s + x) < 256) ==>
  ?q. m = q + 1 /\ spec_word_value q h s k f = d /\ h (s + (f + q)) = b
proof
  intro; by_cases "m = 0" { have m0 "m = 0" { assumption }; unfold_at h1 [m0, spec_word_value_0]; have no "F" { arith }; absurd }
  exists "DIFF m 1"; have e "m = DIFF m 1 + 1" { diffs; arith }
  have byte "h (s + (f + DIFF m 1)) < 256" { apply h5 >> { diffs; arith } }
  have e2 "DIFF m 1 + 1 = m" { diffs; arith }; have whole "spec_word_value (DIFF m 1 + 1) h s k f = v" { rewrite [e2]; assumption }
  unfold_at whole [value_step]; conjs { assumption } { arith } { arith }
qed

theorem hide_only: !h s k f z. f <= z ==> (!x. f <= x ==> x <= z ==> h (s + x) < 256) ==> (!x. f <= x ==> x < z ==> 0 < h (s + x)) ==> h (s + z) = 0 ==>
  ~(spec_word_says h s k f z 49673048515685 = 0) ==> loaded hide_word h (s + f)
proof
  intro; unfold_at h5 [spec_word_says_def]
  by_cases "DIFF z f <= 8" { simp_at h5 [h6]
    by_cases "spec_word_value (DIFF z f) h s k f = 49673048515685" {
      note p5 peel "DIFF z f" "h" "s" "k" "f" "49673048515685" "194035345764" "101"
      have q5 "?q. DIFF z f = q + 1 /\ spec_word_value q h s k f = 194035345764 /\ h (s + (f + q)) = 101" { apply p5 >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q5
      have q4 "?p. q = p + 1 /\ spec_word_value p h s k f = 757950569 /\ h (s + (f + p)) = 100" { apply peel "q" "h" "s" "k" "f" "194035345764" >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q4
      have q3 "?o. p = o + 1 /\ spec_word_value o h s k f = 2960744 /\ h (s + (f + o)) = 105" { apply peel "p" "h" "s" "k" "f" "757950569" >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q3
      have q2 "?n. o = n + 1 /\ spec_word_value n h s k f = 11565 /\ h (s + (f + n)) = 104" { apply peel "o" "h" "s" "k" "f" "2960744" >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q2
      have q1 "?m. n = m + 1 /\ spec_word_value m h s k f = 45 /\ h (s + (f + m)) = 45" { apply peel "n" "h" "s" "k" "f" "11565" >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q1
      have q0 "?l. m = l + 1 /\ spec_word_value l h s k f = 0 /\ h (s + (f + l)) = 45" { apply peel "m" "h" "s" "k" "f" "45" >> { assumption | arith | { intro; apply h2 { assumption } { diffs; arith } } } }
      cases q0
      by_cases "l = 0"
      { have l0 "l = 0" { assumption }
        have at "h (s + (f + 0)) = 45 /\ h (s + (f + 1)) = 45 /\ h (s + (f + 2)) = 104 /\ h (s + (f + 3)) = 105 /\ h (s + (f + 4)) = 100 /\ h (s + (f + 5)) = 101"
        { have n1 "m = 1" { arith }; have n2 "n = 2" { arith }; have n3 "o = 3" { arith }; have n4 "p = 4" { arith }; have n5 "q = 5" { arith }
          unfold_at h25 [l0]; unfold_at h22 [n1]; unfold_at h19 [n2]; unfold_at h16 [n3]; unfold_at h13 [n4]; unfold_at h10 [n5]; conjs >> assumption }
        have ze "z = f + 6" { diffs; arith }
        have z0 "h (s + (f + 6)) = 0" { have z1 "h (s + z) = 0" { assumption }; unfold_at z1 [ze]; assumption }
        unfold [hide_word_def]; simp [loaded_def, add_assoc]; simp_at at [add_assoc]; simp_at z0 [add_assoc]; conjs >> assumption }
      have le "l = DIFF l 1 + 1" { diffs; arith }
      have v0 "spec_word_value l h s k f = 0" { assumption }; have v1 "spec_word_value (DIFF l 1 + 1) h s k f = 0" { have le2 "DIFF l 1 + 1 = l" { diffs; arith }; rewrite [le2]; assumption }
      unfold_at v1 [value_step]; have pos "0 < h (s + (f + DIFF l 1))" { apply h3 >> { diffs; arith } }; have no "F" { arith }; absurd }
    simp_at h5 [h7]; absurd }
  simp_at h5 [h6]; absurd
qed

theorem logic_says: !h s f z k. loaded logic_word h (s + f) ==> f <= z ==> h (s + z) = 0 ==> (!x. f <= x ==> x < z ==> 0 < h (s + x)) ==>
  z = f + 7 /\ spec_word_says h s k f z 3255368509527782260 = 0 /\ spec_word_says h s k f z 12716317700745571 = 1
proof
  intro; unfold_at h1 [logic_word_def, loaded_def, add_assoc]; simp_at h1 []
  have at "h (s + f) = 45 /\ h (s + (f + 1)) = 45 /\ h (s + (f + 2)) = 108 /\ h (s + (f + 3)) = 111 /\ h (s + (f + 4)) = 103 /\ h (s + (f + 5)) = 105 /\ h (s + (f + 6)) = 99 /\ h (s + (f + 7)) = 0" { simp_at h1 [add_assoc]; conjs >> assumption }
  cases at
  have ze "z = f + 7"
  { by_cases "f + 7 < z" { have pos "0 < h (s + (f + 7))" { apply h4 >> arith }; have no "F" { arith }; absurd }
    by_cases "z = f + 7" { assumption }
    have zz "h (s + z) = 0" { assumption }
    by_cases "z = f" { have e "z = f" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    by_cases "z = f + 1" { have e "z = f + 1" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    by_cases "z = f + 2" { have e "z = f + 2" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    by_cases "z = f + 3" { have e "z = f + 3" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    by_cases "z = f + 4" { have e "z = f + 4" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    by_cases "z = f + 5" { have e "z = f + 5" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
    have e "z = f + 6" { arith }; unfold_at zz [e]; have no "F" { arith }; absurd }
  have d "DIFF z f = 7" { diffs; arith }
  have v "spec_word_value 7 h s k f = 12716317700745571"
  { have v0 "spec_word_value 0 h s k f = 0" { rewrite [spec_word_value_0] }
    have v1 "spec_word_value 1 h s k f = 45" { note st value_step "0" "h" "s" "k" "f"; have n "0 + 1 = 1" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v0]; have b "h (s + (f + 0)) = 45" { rewrite [at0]; assumption }; arith }
    have v2 "spec_word_value 2 h s k f = 11565" { note st value_step "1" "h" "s" "k" "f"; have n "1 + 1 = 2" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v1]; have b "h (s + (f + 1)) = 45" { assumption }; arith }
    have v3 "spec_word_value 3 h s k f = 2960748" { note st value_step "2" "h" "s" "k" "f"; have n "2 + 1 = 3" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v2]; have b "h (s + (f + 2)) = 108" { assumption }; arith }
    have v4 "spec_word_value 4 h s k f = 757951599" { note st value_step "3" "h" "s" "k" "f"; have n "3 + 1 = 4" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v3]; have b "h (s + (f + 3)) = 111" { assumption }; arith }
    have v5 "spec_word_value 5 h s k f = 194035609447" { note st value_step "4" "h" "s" "k" "f"; have n "4 + 1 = 5" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v4]; have b "h (s + (f + 4)) = 103" { assumption }; arith }
    have v6 "spec_word_value 6 h s k f = 49673116018537" { note st value_step "5" "h" "s" "k" "f"; have n "5 + 1 = 6" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v5]; have b "h (s + (f + 5)) = 105" { assumption }; arith }
    have v7 "spec_word_value 7 h s k f = 12716317700745571" { note st value_step "6" "h" "s" "k" "f"; have n "6 + 1 = 7" { arith }; have at0 "f + 0 = f" { arith }; unfold_at st [n, v6]; have b "h (s + (f + 6)) = 99" { assumption }; arith }
    assumption }
  have d2 "DIFF (f + 7) f = 7" { diffs; arith }
  conjs { assumption } { unfold [spec_word_says_def]; simp [d, d2, v] } { unfold [spec_word_says_def]; simp [d, d2, v] }
qed

theorem word_zero: !h s f z k g. f <= z ==> h (s + z) = 0 ==> (f = 0 \/ f = g + 1 /\ h (s + g) = 0) ==> (!x. f <= x ==> x < z ==> 0 < h (s + x)) ==>
  spec_word_role (z + 1) h s k = spec_role_after (spec_word_role f h s k) (spec_word_says h s k f z 3255368509527782260) (spec_word_says h s k f z 12716317700745571) (spec_word_says h s k f z 49673048515685)
proof
  intro; note w word_ends "h" "s" "f" "z" "g" "k"
  have we "spec_word_from z h s k = f /\ spec_word_role z h s k = spec_word_role f h s k /\ (!q t w. spec_names_asked z q t w h s k = spec_names_asked f q t w h s k)" { apply w >> assumption }
  cases we; rewrite [spec_word_role_next]; simp [h2, h5, h6]
qed

theorem found: !n q t w o h s. (!j. j < n ==> o + j < w /\ q (t + (o + j)) = h (s + j)) ==> !c. spec_names_missed n q t w o h s c = 0
proof
  apply num_induct { intro; rewrite [spec_names_missed_0] }
  intro; have e "SUC n = n + 1" { arith }; have d "DIFF (o + (n + 1)) 1 = o + n" { diffs; arith }
  have last "o + n < w /\ q (t + (o + n)) = h (s + n)" { apply h2; arith }; cases last
  have in "o + (n + 1) <= w" { arith }
  rewrite [e, spec_names_missed_next, d]; simp [in, h4]; apply h1; intro; apply h2; arith
qed

theorem name_zero: !h s f z k g q t w o. f <= z ==> h (s + z) = 0 ==> (f = 0 \/ f = g + 1 /\ h (s + g) = 0) ==> (!x. f <= x ==> x < z ==> 0 < h (s + x)) ==>
  spec_word_role f h s k = 3 ==> spec_word_says h s k f z 49673048515685 = 0 ==> spec_names_asked f q t w h s k = o ==> o < 18446744073709551615 ==>
  (!j. f + j <= z ==> o + j < w /\ q (t + (o + j)) = h (s + (f + j))) ==>
  spec_names_asked (z + 1) q t w h s k = o + DIFF (z + 1) f
proof
  intro; note w word_ends "h" "s" "f" "z" "g" "k"
  have we "spec_word_from z h s k = f /\ spec_word_role z h s k = spec_word_role f h s k /\ (!q t w. spec_names_asked z q t w h s k = spec_names_asked f q t w h s k)" { apply w >> assumption }
  cases we
  have m "!c. spec_names_missed (DIFF (z + 1) f) q t w o h (s + f) c = 0" { apply found; intro; have g1 "o + j < w /\ q (t + (o + j)) = h (s + (f + j))" { apply h9; diffs; arith }; cases g1; have e "s + f + j = s + (f + j)" { arith }; rewrite [e]; conjs >> assumption }
  have big "~(o = 18446744073709551615)" { arith }
  have begun "~(z + 1 < f)" { arith }
  rewrite [spec_names_asked_next]; simp [h2, h10, h11, h12, h5, h6, h7, big, begun, m]
qed

define laid (h:num -> num) s k (f:num -> num) (z:num -> num) =
  (f 0 = 0 /\ (!i. i < k + 3 ==> f i <= z i /\ h (s + z i) = 0 /\ (!x. f i <= x ==> x < z i ==> 0 < h (s + x))) /\ (!i. i < k + 2 ==> f (i + 1) = z i + 1));

theorem climbs: !d h s k f z i. laid h s k f z ==> i + d < k + 3 ==> z i <= z (i + d)
proof
  apply num_induct { intro; have e "i + 0 = i" { arith }; rewrite [e]; arith }
  intro; have a "z i <= z (i + n)" { apply h1 "h" "s" "k" "f" >> { assumption | arith } }
  unfold_at h2 [laid_def]
  have b "f (i + n + 1) = z (i + n) + 1" { apply h5; arith }
  have c "f (i + n + 1) <= z (i + n + 1) /\ h (s + z (i + n + 1)) = 0 /\ (!x. f (i + n + 1) <= x ==> x < z (i + n + 1) ==> 0 < h (s + x))" { apply h4; arith }
  cases c; have e "i + SUC n = i + n + 1" { arith }; rewrite [e]; arith
qed

theorem reaches: !h s k f z i. laid h s k f z ==> i < k + 3 ==> z i <= z (k + 2)
proof
  intro; note c climbs "DIFF (k + 2) i" "h" "s" "k" "f" "z" "i"; have e "i + DIFF (k + 2) i = k + 2" { diffs; arith }; unfold_at c [e]
  apply h3; arith
qed

theorem word_laid: !h s k f z i. laid h s k f z ==> i < k + 3 ==> f i <= z i /\ h (s + z i) = 0 /\ (!x. f i <= x ==> x < z i ==> 0 < h (s + x)) /\ (?g. f i = 0 \/ f i = g + 1 /\ h (s + g) = 0)
proof
  intro; unfold_at h1 [laid_def]
  have c "f i <= z i /\ h (s + z i) = 0 /\ (!x. f i <= x ==> x < z i ==> 0 < h (s + x))" { apply h3; assumption }; cases c
  conjs { assumption } { assumption } { assumption }
  by_cases "i = 0" { have i0 "i = 0" { assumption }; exists "0"; left; rewrite [i0]; assumption }
  have e "DIFF i 1 + 1 = i" { diffs; arith }
  have b "f (DIFF i 1 + 1) = z (DIFF i 1) + 1" { apply h4; diffs; arith }; unfold_at b [e]
  have c2 "f (DIFF i 1) <= z (DIFF i 1) /\ h (s + z (DIFF i 1)) = 0 /\ (!x. f (DIFF i 1) <= x ==> x < z (DIFF i 1) ==> 0 < h (s + x))" { apply h3; diffs; arith }; cases c2
  exists "z (DIFF i 1)"; right; conjs >> assumption
qed

theorem opening_words: !h s k f z c. laid h s k f z ==> loaded logic_word h (s + f 1) ==>
  spec_word_role (f 2) h s c = 3 /\ (!q t w. spec_names_asked (f 2) q t w h s c = 0)
proof
  intro
  have l "laid h s k f z" { assumption }; unfold_at l [laid_def]
  have f0 "f 0 = 0" { assumption }; have next "!i. i < k + 2 ==> f (i + 1) = z i + 1" { assumption }
  have f1 "f 1 = z 0 + 1" { have g "f (0 + 1) = z 0 + 1" { apply next; arith }; have e "0 + 1 = 1" { arith }; unfold_at g [e]; assumption }
  have f2 "f 2 = z 1 + 1" { have g "f (1 + 1) = z 1 + 1" { apply next; arith }; have e "1 + 1 = 2" { arith }; unfold_at g [e]; assumption }
  have a "f 0 <= z 0 /\ h (s + z 0) = 0 /\ (!x. f 0 <= x ==> x < z 0 ==> 0 < h (s + x)) /\ (?g. f 0 = 0 \/ f 0 = g + 1 /\ h (s + g) = 0)" { apply word_laid "h" "s" "k" >> { assumption | arith } }
  have b "f 1 <= z 1 /\ h (s + z 1) = 0 /\ (!x. f 1 <= x ==> x < z 1 ==> 0 < h (s + x)) /\ (?g. f 1 = 0 \/ f 1 = g + 1 /\ h (s + g) = 0)" { apply word_laid "h" "s" "k" >> { assumption | arith } }
  cases a; cases b
  have r0 "spec_word_role (z 0 + 1) h s c = spec_role_after (spec_word_role (f 0) h s c) (spec_word_says h s c (f 0) (z 0) 3255368509527782260) (spec_word_says h s c (f 0) (z 0) 12716317700745571) (spec_word_says h s c (f 0) (z 0) 49673048515685)" { apply word_zero "h" "s" "f 0" "z 0" "c" "g" >> assumption }
  have r1 "spec_word_role (f 1) h s c = 1" { rewrite [f1, r0, f0, spec_word_role_0]; simp [spec_role_after_def] }
  have r2 "spec_word_role (z 1 + 1) h s c = spec_role_after (spec_word_role (f 1) h s c) (spec_word_says h s c (f 1) (z 1) 3255368509527782260) (spec_word_says h s c (f 1) (z 1) 12716317700745571) (spec_word_says h s c (f 1) (z 1) 49673048515685)" { apply word_zero "h" "s" "f 1" "z 1" "c" "g'" >> assumption }
  have w0 "spec_word_from (z 0) h s c = f 0 /\ spec_word_role (z 0) h s c = spec_word_role (f 0) h s c /\ (!q t w. spec_names_asked (z 0) q t w h s c = spec_names_asked (f 0) q t w h s c)" { apply word_ends "h" "s" "f 0" "z 0" "g" >> assumption }
  have w1 "spec_word_from (z 1) h s c = f 1 /\ spec_word_role (z 1) h s c = spec_word_role (f 1) h s c /\ (!q t w. spec_names_asked (z 1) q t w h s c = spec_names_asked (f 1) q t w h s c)" { apply word_ends "h" "s" "f 1" "z 1" "g'" >> assumption }
  cases w0; cases w1
  have role0 "spec_word_role (z 0) h s c = 0" { have m "spec_word_role (z 0) h s c = spec_word_role (f 0) h s c" { assumption }; rewrite [m, f0, spec_word_role_0] }
  have role1 "spec_word_role (z 1) h s c = 1" { have m "spec_word_role (z 1) h s c = spec_word_role (f 1) h s c" { assumption }; rewrite [m]; assumption }
  have before "!q t w. spec_names_asked (z 0 + 1) q t w h s c = 0" { intro; have m "!q t w. spec_names_asked (z 0) q t w h s c = spec_names_asked (f 0) q t w h s c" { assumption }; have z0 "h (s + z 0) = 0" { assumption }; rewrite [spec_names_asked_next]; simp [z0, role0, m, f0, spec_names_asked_0] }
  conjs
  { have sy "z 1 = f 1 + 7 /\ spec_word_says h s c (f 1) (z 1) 3255368509527782260 = 0 /\ spec_word_says h s c (f 1) (z 1) 12716317700745571 = 1" { apply logic_says >> assumption } ;cases sy; rewrite [f2, r2]; have a1 "spec_word_says h s c (f 1) (z 1) 3255368509527782260 = 0" { assumption }; have a2 "spec_word_says h s c (f 1) (z 1) 12716317700745571 = 1" { assumption }; rewrite [r1, a1, a2]; simp [spec_role_after_def] }
  intro; have m "!q t w. spec_names_asked (z 1) q t w h s c = spec_names_asked (f 1) q t w h s c" { assumption }; have z1 "h (s + z 1) = 0" { assumption }; rewrite [f2, spec_names_asked_next]; simp [z1, role1, m, before]
qed

theorem all_names: !i h s k f z c q t w. laid h s k f z ==> loaded logic_word h (s + f 1) ==> (!x. x <= z (k + 2) ==> h (s + x) < 256) ==>
  (!i. 2 <= i ==> i < k + 3 ==> ~loaded hide_word h (s + f i)) ==> z (k + 2) + 1 < 18446744073709551615 ==>
  (!j. f 2 + j <= z (k + 2) ==> j < w /\ q (t + j) = h (s + (f 2 + j))) ==> i < k + 1 ==>
  spec_word_role (f (i + 2)) h s c = 3 /\ f 2 + spec_names_asked (f (i + 2)) q t w h s c = f (i + 2) /\ spec_word_role (z (i + 2) + 1) h s c = 3 /\ f 2 + spec_names_asked (z (i + 2) + 1) q t w h s c = z (i + 2) + 1
proof
  have one "!i h s k f z c q t w. laid h s k f z ==> (!x. x <= z (k + 2) ==> h (s + x) < 256) ==> (!i. 2 <= i ==> i < k + 3 ==> ~loaded hide_word h (s + f i)) ==> z (k + 2) + 1 < 18446744073709551615 ==> (!j. f 2 + j <= z (k + 2) ==> j < w /\ q (t + j) = h (s + (f 2 + j))) ==> i < k + 1 ==> spec_word_role (f (i + 2)) h s c = 3 /\ f 2 + spec_names_asked (f (i + 2)) q t w h s c = f (i + 2) ==> spec_word_role (f (i + 2)) h s c = 3 /\ f 2 + spec_names_asked (f (i + 2)) q t w h s c = f (i + 2) /\ spec_word_role (z (i + 2) + 1) h s c = 3 /\ f 2 + spec_names_asked (z (i + 2) + 1) q t w h s c = z (i + 2) + 1"
  { intro
    have a "f (i + 2) <= z (i + 2) /\ h (s + z (i + 2)) = 0 /\ (!x. f (i + 2) <= x ==> x < z (i + 2) ==> 0 < h (s + x)) /\ (?g. f (i + 2) = 0 \/ f (i + 2) = g + 1 /\ h (s + g) = 0)" { apply word_laid "h" "s" "k" >> { assumption | arith } }
    cases a
    have most "z (i + 2) <= z (k + 2)" { apply reaches "h" "s" "k" "f" >> { assumption | arith } }
    have nohide "spec_word_says h s c (f (i + 2)) (z (i + 2)) 49673048515685 = 0"
    { by_cases "spec_word_says h s c (f (i + 2)) (z (i + 2)) 49673048515685 = 0" { assumption }
      have bad "loaded hide_word h (s + f (i + 2))" { apply hide_only "h" "s" "c" "f (i + 2)" "z (i + 2)" >> { assumption | { intro; apply h2; arith } } }
      have good "~loaded hide_word h (s + f (i + 2))" { apply h3 >> arith }; absurd }
    have r "spec_word_role (z (i + 2) + 1) h s c = spec_role_after (spec_word_role (f (i + 2)) h s c) (spec_word_says h s c (f (i + 2)) (z (i + 2)) 3255368509527782260) (spec_word_says h s c (f (i + 2)) (z (i + 2)) 12716317700745571) (spec_word_says h s c (f (i + 2)) (z (i + 2)) 49673048515685)" { apply word_zero "h" "s" "f (i + 2)" "z (i + 2)" "c" "g" >> assumption }
    have was "spec_word_role (f (i + 2)) h s c = 3" { assumption }
    have count "f 2 + spec_names_asked (f (i + 2)) q t w h s c = f (i + 2)" { assumption }
    have r3 "spec_word_role (z (i + 2) + 1) h s c = 3" { rewrite [r, was, nohide]; simp [spec_role_after_def] }
    have n "spec_names_asked (z (i + 2) + 1) q t w h s c = spec_names_asked (f (i + 2)) q t w h s c + DIFF (z (i + 2) + 1) (f (i + 2))"
    { apply name_zero "h" "s" "f (i + 2)" "z (i + 2)" "c" "g" >> { assumption | arith | { rewrite [reflexive] } | { intro
      have g1 "spec_names_asked (f (i + 2)) q t w h s c + j < w /\ q (t + (spec_names_asked (f (i + 2)) q t w h s c + j)) = h (s + (f 2 + (spec_names_asked (f (i + 2)) q t w h s c + j)))" { apply h5; arith }
      have e "f 2 + (spec_names_asked (f (i + 2)) q t w h s c + j) = f (i + 2) + j" { arith }; unfold_at g1 [e]; conjs >> assumption } } }
    conjs { assumption } { assumption } { assumption } { rewrite [n]; diffs; arith } }
  apply num_induct
  { intro; have e "0 + 2 = 2" { arith }; note fw opening_words "h" "s" "k" "f" "z" "c"
    have fg "spec_word_role (f 2) h s c = 3 /\ (!q t w. spec_names_asked (f 2) q t w h s c = 0)" { apply fw >> assumption }; cases fg
    have none "!q t w. spec_names_asked (f 2) q t w h s c = 0" { assumption }
    apply one "0" "h" "s" "k" "f" "z" "c" "q" "t" "w" >> { assumption | { rewrite [e]; assumption } | { rewrite [e, none]; arith } } }
  intro; have e "SUC n + 2 = n + 2 + 1" { arith }
  have last "spec_word_role (f (n + 2)) h s c = 3 /\ f 2 + spec_names_asked (f (n + 2)) q t w h s c = f (n + 2) /\ spec_word_role (z (n + 2) + 1) h s c = 3 /\ f 2 + spec_names_asked (z (n + 2) + 1) q t w h s c = z (n + 2) + 1" { apply h1 "h" "s" "k" >> { assumption | arith } }
  cases last
  have step "f (n + 2 + 1) = z (n + 2) + 1" { have l "laid h s k f z" { assumption }; unfold_at l [laid_def]; have next "!i. i < k + 2 ==> f (i + 1) = z i + 1" { assumption }; apply next; arith }
  apply one "SUC n" "h" "s" "k" "f" "z" "c" "q" "t" "w" >> { assumption | { rewrite [e, step]; assumption } }
qed

theorem hide_ends: !m a z. loaded hide_word m a ==> a <= z ==> m z = 0 ==> a + 6 <= z
proof
  intro; unfold_at h1 [hide_word_def, loaded_def, add_assoc]; simp_at h1 []
  have at "m a = 45 /\ m (a + 1) = 45 /\ m (a + 2) = 104 /\ m (a + 3) = 105 /\ m (a + 4) = 100 /\ m (a + 5) = 101" { conjs >> assumption }
  cases at; have zz "m z = 0" { assumption }
  by_cases "z = a" { have e "z = a" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  by_cases "z = a + 1" { have e "z = a + 1" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  by_cases "z = a + 2" { have e "z = a + 2" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  by_cases "z = a + 3" { have e "z = a + 3" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  by_cases "z = a + 4" { have e "z = a + 4" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  by_cases "z = a + 5" { have e "z = a + 5" { assumption }; unfold_at zz [e]; have no "F" { arith }; absurd }
  arith
qed

theorem logic_ends: !h a z. loaded logic_word h a ==> a <= z ==> h z = 0 ==> (!x. a <= x ==> x < z ==> ~(h x = 0)) ==> z = a + 7
proof
  intro; note l logic_says "h" "a" "0" "DIFF z a" "0"
  have e "a + DIFF z a = z" { diffs; arith }; have e0 "a + 0 = a" { arith }
  have g "DIFF z a = 0 + 7 /\ spec_word_says h a 0 0 (DIFF z a) 3255368509527782260 = 0 /\ spec_word_says h a 0 0 (DIFF z a) 12716317700745571 = 1"
  { apply l { rewrite [e0]; assumption } { arith } { rewrite [e]; assumption } { intro; have nz "~(h (a + x) = 0)" { intro; have bad "~(h (a + x) = 0)" { have all "!x. a <= x ==> x < z ==> ~(h x = 0)" { assumption }; apply all { arith } { diffs; arith } }; absurd }; arith } }
  cases g; diffs; arith
qed

theorem loaded_same: !xs h m p. loaded xs h p ==> (!x. p <= x ==> x < p + extent xs ==> m x = h x) ==> loaded xs m p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  intro; unfold_at h2 [loaded_def]; unfold_at h3 [extent_def]; unfold [loaded_def]
  have same "!x. p <= x ==> x < p + (extent x1 + 1) ==> m x = h x" { assumption }
  split { have e "m p = h p" { apply same >> arith }; rewrite [e]; assumption }
  apply h1 "h" "m" "p + 1" { assumption } { intro; apply same >> arith }
qed

define words_at (h:num -> num) (a:num -> num) (e:num -> num) k =
  ((!i. i < k + 3 ==> a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))) /\ (!i. i < k + 2 ==> a (i + 1) = e i + 1));

theorem words_after: !i h a e k. words_at h a e k ==> i < k + 3 ==> a 0 <= a i
proof
  apply num_induct { intro; arith }
  intro; have b "a 0 <= a n" { apply h1 "h" "a" "e" "k" >> { assumption | arith } }
  unfold_at h2 [words_at_def]; have c "a (n + 1) = e n + 1" { apply h4; arith }
  have d "a n <= e n /\ h (e n) = 0 /\ (!x. a n <= x ==> x < e n ==> ~(h x = 0))" { apply h2; arith }
  cases d; have ee "SUC n = n + 1" { arith }; rewrite [ee]; arith
qed

theorem words_before: !d h a e k i. words_at h a e k ==> i + d < k + 3 ==> e i <= e (i + d)
proof
  apply num_induct { intro; have q "i + 0 = i" { arith }; rewrite [q]; arith }
  intro; have b "e i <= e (i + n)" { apply h1 "h" "a" "e" "k" >> { assumption | arith } }
  unfold_at h2 [words_at_def]; have c "a (i + n + 1) = e (i + n) + 1" { apply h4; arith }
  have d "a (i + n + 1) <= e (i + n + 1) /\ h (e (i + n + 1)) = 0 /\ (!x. a (i + n + 1) <= x ==> x < e (i + n + 1) ==> ~(h x = 0))" { apply h2; arith }
  cases d; have ee "i + SUC n = i + n + 1" { arith }; rewrite [ee]; arith
qed

theorem words_last: !h a e k i. words_at h a e k ==> i < k + 3 ==> e i <= e (k + 2)
proof
  intro; have q "i + DIFF (k + 2) i = k + 2" { diffs; arith }
  have g "e i <= e (i + DIFF (k + 2) i)" { apply words_before "DIFF (k + 2) i" "h" "a" "e" "k" { assumption } { rewrite [q]; arith } }
  unfold_at g [q]; assumption
qed

theorem same_end: !h a y z. a <= y ==> a <= z ==> h y = 0 ==> h z = 0 ==> (!x. a <= x ==> x < y ==> ~(h x = 0)) ==> (!x. a <= x ==> x < z ==> ~(h x = 0)) ==> y = z
proof
  intro; by_cases "y < z" { have n "~(h y = 0)" { apply h6 >> assumption }; absurd }
  by_cases "z < y" { have n "~(h z = 0)" { apply h5 >> assumption }; absurd }
  arith
qed

theorem wish_meant: !h m k a e w t n b.
  words_at h a e k ==> loaded logic_word h (a 1) ==> (!i. 2 <= i ==> i < k + 3 ==> ~(loaded hide_word h (a i))) ==>
  a 2 + w = e (k + 2) + 1 ==> (!j. j < w ==> h (t + j) = h (a 2 + j)) ==>
  a 0 + n = e (k + 2) + 1 ==> n < 9223372036854775808 ==>
  (!x. a 0 <= x ==> x < a 0 + n ==> m x = h x /\ h x < 256) ==> (!j. j < w ==> m (t + j) = h (t + j)) ==>
  spec_names_asked n m t w m (a 0) b = w
proof
  intro
  have ws "words_at h a e k" { assumption }
  unfold_at ws [words_at_def]
  have each "!i. i < k + 3 ==> a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))" { assumption }
  have next "!i. i < k + 2 ==> a (i + 1) = e i + 1" { assumption }
  have seen "!x. a 0 <= x ==> x < a 0 + n ==> m x = h x /\ h x < 256" { assumption }
  have low "!i. i < k + 3 ==> a 0 <= a i /\ e i <= e (k + 2) /\ a i <= e i"
  { intro; conjs { apply words_after "i" "h" "a" "e" "k" >> assumption } { apply words_last "h" "a" "e" "k" "i" >> assumption } { have g "a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))" { apply each; assumption }; cases g; assumption } }
  obtain "?s. s = a 0" { exists "a 0"; rewrite [reflexive] }
  have s0 "a 0 = s" { arith }
  have back "!i. i < k + 3 ==> s + DIFF (a i) s = a i /\ s + DIFF (e i) s = e i"
  { intro; have g "a 0 <= a i /\ e i <= e (k + 2) /\ a i <= e i" { apply low; assumption }; cases g; conjs { diffs; arith } { diffs; arith } }
  have two "2 < k + 3" { arith }
  have la "s + DIFF (a 1) s = a 1 /\ s + DIFF (e 1) s = e 1" { apply back; arith }; cases la
  have lb "s + DIFF (a 2) s = a 2 /\ s + DIFF (e 2) s = e 2" { apply back; arith }; cases lb
  have lc "s + DIFF (a (k + 2)) s = a (k + 2) /\ s + DIFF (e (k + 2)) s = e (k + 2)" { apply back; arith }; cases lc
  obtain "?f:num -> num. f = (\i. DIFF (a i) s)" { exists "\i. DIFF (a i) s"; rewrite [reflexive] }
  obtain "?z:num -> num. z = (\i. DIFF (e i) s)" { exists "\i. DIFF (e i) s"; rewrite [reflexive] }
  have fm "f = (\i. DIFF (a i) s)" { assumption }
  have zm "z = (\i. DIFF (e i) s)" { assumption }
  have fi "!i. f i = DIFF (a i) s" { intro; rewrite [fm, reflexive] }
  have zi "!i. z i = DIFF (e i) s" { intro; rewrite [zm, reflexive] }
  have laid_out "laid m s k f z"
  { unfold [laid_def]; rewrite [fi, zi]; conjs
    { rewrite [s0]; diffs; arith }
    { intro; have g "a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))" { apply each; assumption }; cases g
      have l "a 0 <= a i /\ e i <= e (k + 2) /\ a i <= e i" { apply low; assumption }; cases l
      have bk "s + DIFF (a i) s = a i /\ s + DIFF (e i) s = e i" { apply back; assumption }; cases bk
      conjs { diffs; arith }
      { have se "m (e i) = h (e i) /\ h (e i) < 256" { apply seen >> arith }; cases se; have be "s + DIFF (e i) s = e i" { assumption }; rewrite [be]; arith }
      intro; have nz "~(h (s + x) = 0)" { have all "!x. a i <= x ==> x < e i ==> ~(h x = 0)" { assumption }; apply all >> { diffs; arith } }
      have se "m (s + x) = h (s + x) /\ h (s + x) < 256" { apply seen >> { diffs; arith } }; cases se; arith }
    intro; have g "a (i + 1) = e i + 1" { apply next; assumption }; have l "a 0 <= a i /\ e i <= e (k + 2) /\ a i <= e i" { apply low; arith }; cases l; diffs; arith }
  have end "s + z (k + 2) = e (k + 2)" { rewrite [zi]; assumption }
  have f1 "s + f 1 = a 1" { rewrite [fi]; assumption }
  have f2 "s + f 2 = a 2" { rewrite [fi]; assumption }
  have n1 "z (k + 2) + 1 = n" { arith }
  have last "a 0 <= a 1 /\ e 1 <= e (k + 2) /\ a 1 <= e 1" { apply low; arith }; cases last
  have one "a 1 <= e 1 /\ h (e 1) = 0 /\ (!x. a 1 <= x ==> x < e 1 ==> ~(h x = 0))" { apply each; arith }; cases one
  have e7 "e 1 = a 1 + 7" { apply logic_ends "h" >> assumption }
  have logic "loaded logic_word m (s + f 1)"
  { rewrite [f1]; apply loaded_same "logic_word" "h" { assumption } { intro; have x8 "extent logic_word = 8" { simp [logic_word_def, extent_def] }; have se "m x = h x /\ h x < 256" { apply seen >> arith }; cases se; assumption } }
  have nohide "!i. 2 <= i ==> i < k + 3 ==> ~loaded hide_word m (s + f i)"
  { intro; have bk "s + DIFF (a i) s = a i /\ s + DIFF (e i) s = e i" { apply back; assumption }; cases bk
    have bad "loaded hide_word m (a i)" { have g "loaded hide_word m (s + f i)" { assumption }; have q "s + f i = a i" { rewrite [fi]; assumption }; unfold_at g [q]; assumption }
    have g "a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))" { apply each; assumption }; cases g
    have l "a 0 <= a i /\ e i <= e (k + 2) /\ a i <= e i" { apply low; assumption }; cases l
    have se "m (e i) = h (e i) /\ h (e i) < 256" { apply seen >> arith }; cases se
    have long "a i + 6 <= e i" { apply hide_ends "m" >> { assumption | arith } }
    have worse "loaded hide_word h (a i)" { apply loaded_same "hide_word" "m" { assumption } { intro; have x7 "extent hide_word = 7" { simp [hide_word_def, extent_def] }; have sx "m x = h x /\ h x < 256" { apply seen >> arith }; cases sx; arith } }
    have fine "~loaded hide_word h (a i)" { apply h3 >> assumption }; absurd }
  have small "!x. x <= z (k + 2) ==> m (s + x) < 256" { intro; have se "m (s + x) = h (s + x) /\ h (s + x) < 256" { apply seen >> arith }; cases se; arith }
  have named "!j. f 2 + j <= z (k + 2) ==> j < w /\ m (t + j) = m (s + (f 2 + j))"
  { intro; have jw "j < w" { arith }; conjs { assumption }
    have x1 "m (t + j) = h (t + j)" { apply h9; assumption }; have x2 "h (t + j) = h (a 2 + j)" { apply h5; assumption }
    have lk "a 0 <= a 2 /\ e 2 <= e (k + 2) /\ a 2 <= e 2" { apply low; arith }; cases lk
    have x3 "m (a 2 + j) = h (a 2 + j) /\ h (a 2 + j) < 256" { apply seen >> arith }; cases x3
    have q "s + (f 2 + j) = a 2 + j" { arith }; rewrite [q]; arith }
  have got "spec_word_role (f (k + 2)) m s b = 3 /\ f 2 + spec_names_asked (f (k + 2)) m t w m s b = f (k + 2) /\ spec_word_role (z (k + 2) + 1) m s b = 3 /\ f 2 + spec_names_asked (z (k + 2) + 1) m t w m s b = z (k + 2) + 1" { apply all_names "k" "m" "s" "k" "f" "z" "b" "m" "t" "w" >> { assumption | arith } }
  cases got; have sum "f 2 + spec_names_asked (z (k + 2) + 1) m t w m s b = z (k + 2) + 1" { assumption }
  unfold_at sum [n1]; rewrite [s0]; arith
qed

theorem spec_zeros_inside_holds: spec_zeros_inside_fit (@g. spec_zeros_inside_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((a0 (a1 + a3)) = 0) then (if ((a3 + 1) < a2) then 1 else (g a0 a1 a2)) else (g a0 a1 a2))"
  have some "spec_zeros_inside_fit g"
  { unfold [spec_zeros_inside_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_zeros_inside_fit g" "g"
  assumption
qed

theorem spec_zeros_inside_open: !g. spec_zeros_inside_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (if ((a3 + 1) < a2) then 1 else (g a3 a0 a1 a2)) else (g a3 a0 a1 a2)))
proof intro; unfold_at h1 [spec_zeros_inside_fit_def]; conjs >> assumption qed

theorem spec_zeros_inside_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_zeros_inside 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_zeros_inside (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (if ((a3 + 1) < a2) then 1 else (spec_zeros_inside a3 a0 a1 a2)) else (spec_zeros_inside a3 a0 a1 a2)))
proof unfold [spec_zeros_inside_def]; apply spec_zeros_inside_open "@g. spec_zeros_inside_fit g"; apply spec_zeros_inside_holds qed

theorem spec_zeros_inside_0: !(a0:num -> num) (a1:num) (a2:num). spec_zeros_inside 0 a0 a1 a2 = 0
proof note u spec_zeros_inside_unfold; cases u; assumption qed

theorem spec_zeros_inside_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_zeros_inside (a3 + 1) a0 a1 a2 = (if ((a0 (a1 + a3)) = 0) then (if ((a3 + 1) < a2) then 1 else (spec_zeros_inside a3 a0 a1 a2)) else (spec_zeros_inside a3 a0 a1 a2))
proof note u spec_zeros_inside_unfold; cases u; assumption qed

theorem no_zeros: !n h s c. (!i. i < n ==> i + 1 < c ==> ~(h (s + i) = 0)) ==> spec_zeros_inside n h s c = 0
proof
  apply num_induct { intro; rewrite [spec_zeros_inside_0] }
  intro; have e "SUC n = n + 1" { arith }; have b "spec_zeros_inside n h s c = 0" { apply h1; intro; have g "~(h (s + i) = 0)" { apply h2 >> arith }; absurd }
  rewrite [e, spec_zeros_inside_next]; by_cases "h (s + n) = 0"
  { by_cases "n + 1 < c" { have g "~(h (s + n) = 0)" { apply h2 >> arith }; absurd } simp [h3, h4, b] }
  simp [h3, b]
qed

theorem zeros_none: !n h s c. spec_zeros_inside n h s c = 0 ==> !i. i < n ==> i + 1 < c ==> 0 < h (s + i)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have e "SUC n = n + 1" { arith }; unfold_at h2 [e, spec_zeros_inside_next]
  by_cases "h (s + n) = 0"
  { by_cases "n + 1 < c" { simp_at h2 [h5, h6]; absurd }
    simp_at h2 [h5, h6]; by_cases "i = n" { have no "F" { arith }; absurd } apply h1 "h" "s" "c" >> { assumption | arith } }
  simp_at h2 [h5]; by_cases "i = n" { have ii "i = n" { assumption }; rewrite [ii]; arith } apply h1 "h" "s" "c" >> { assumption | arith }
qed

theorem missed_all: !n q t w o h s c. spec_names_missed n q t w o h s c = 0 ==> !j. j < n ==> o + j < w /\ q (t + (o + j)) = h (s + j)
proof
  apply num_induct { intro; have no "F" { arith }; absurd }
  intro; have e "SUC n = n + 1" { arith }; have d "DIFF (o + (n + 1)) 1 = o + n" { diffs; arith }; unfold_at h2 [e, spec_names_missed_next, d]
  by_cases "o + (n + 1) <= w" { by_cases "q (t + (o + n)) = h (s + n)"
    { simp_at h2 [h4, h5]; by_cases "j = n" { have jj "j = n" { assumption }; rewrite [jj]; conjs { arith } { assumption } } apply h1 "q" "t" "w" "o" "h" "s" "c" >> { assumption | arith } }
    simp_at h2 [h4, h5]; absurd }
  simp_at h2 [h4]; absurd
qed

theorem opened_is: !(r:num -> num) h p n v e. (if e = 0 then (if opened_next r h p n then v + 1 else lost_track) else r file_open) = spec_reader_opened (r 48) h (r 54) (r 55) (r 47) h p n v e
proof
  intro; unfold [spec_reader_opened_def, lost_track_def, file_open_def]; by_cases "e = 0"
  { simp [h1]; by_cases "opened_next r h p n"
    { have o "opened_next r h p n" { assumption }; unfold_at o [opened_next_def, file_open_def, names_opened_def, names_size_def, names_at_def]
      have a "spec_names_missed n h (r 54) (r 55) (r 47) h p n = 0" { apply found; assumption }
      have b "spec_zeros_inside n h p n = 0" { apply no_zeros; intro; have g "~(h (p + i) = 0)" { apply h5; assumption }; absurd }
      simp [h2, h3, a, b] }
    simp [h2]; by_cases "r 48 = 0"
    { simp [h3]; by_cases "spec_names_missed n h (r 54) (r 55) (r 47) h p n = 0"
      { simp [h4]; by_cases "spec_zeros_inside n h p n = 0"
        { have good "opened_next r h p n" { unfold [opened_next_def, file_open_def, names_opened_def, names_size_def, names_at_def]
            have ma "!j. j < n ==> r 47 + j < r 55 /\ h (r 54 + (r 47 + j)) = h (p + j)" { apply missed_all "n" "h" "r 54" "r 55" "r 47" "h" "p" "n"; assumption }
            have za "!i. i < n ==> i + 1 < n ==> 0 < h (p + i)" { apply zeros_none "n" "h" "p" "n"; assumption }
            conjs { assumption } { assumption } { intro; have p "0 < h (p + i)" { apply za >> arith }; arith } }
          absurd }
        simp [h5] }
      simp [h4] }
    simp [h3] }
  simp [h1]
qed

theorem read_is: !(r:num -> num) v e. open_after_read r v e = spec_reader_read (r 48) (r 0) (r 2) v e
proof
  intro; have o "r 0 + 1 + 8589934592 = r 0 + 8589934593" { arith }
  unfold [open_after_read_def, spec_reader_read_def, lost_track_def, file_open_def, read_out_def]; rewrite [o]
  by_cases "4294967296 <= r 0" { simp [h1] }
  by_cases "r 48 = r 0 + 1" { simp [h1, h2] }
  by_cases "r 48 = r 0 + 8589934593" { simp [h1, h2, h3] }
  simp [h1, h2, h3]
qed

theorem closed_is: !(r:num -> num). (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open) = spec_reader_closed (r 48) (r 0)
proof
  intro; have o "MOD (r 0) 4294967296 + 1 + 8589934592 = MOD (r 0) 4294967296 + 8589934593" { arith }
  unfold [spec_reader_closed_def, lost_track_def, file_open_def, read_out_def]; rewrite [o, reflexive]
qed

