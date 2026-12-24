theorem spec_width_holds: spec_width_fit (@g. spec_width_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((g a0 a1 a2) = a3) then (if (32 < (a0 (a1 + a3))) then (a3 + 1) else (g a0 a1 a2)) else (g a0 a1 a2))"
  have some "spec_width_fit g"
  { unfold [spec_width_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_width_fit g" "g"
  assumption
qed

theorem spec_width_open: !g. spec_width_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((g a3 a0 a1 a2) = a3) then (if (32 < (a0 (a1 + a3))) then (a3 + 1) else (g a3 a0 a1 a2)) else (g a3 a0 a1 a2)))
proof intro; unfold_at h1 [spec_width_fit_def]; conjs >> assumption qed

theorem spec_width_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_width 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_width (a3 + 1) a0 a1 a2 = (if ((spec_width a3 a0 a1 a2) = a3) then (if (32 < (a0 (a1 + a3))) then (a3 + 1) else (spec_width a3 a0 a1 a2)) else (spec_width a3 a0 a1 a2)))
proof unfold [spec_width_def]; apply spec_width_open "@g. spec_width_fit g"; apply spec_width_holds qed

theorem spec_width_0: !(a0:num -> num) (a1:num) (a2:num). spec_width 0 a0 a1 a2 = 0
proof note u spec_width_unfold; cases u; assumption qed

theorem spec_width_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_width (a3 + 1) a0 a1 a2 = (if ((spec_width a3 a0 a1 a2) = a3) then (if (32 < (a0 (a1 + a3))) then (a3 + 1) else (spec_width a3 a0 a1 a2)) else (spec_width a3 a0 a1 a2))
proof note u spec_width_unfold; cases u; assumption qed

theorem spec_start_of_holds: spec_start_of_fit (@g. spec_start_of_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). a3" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (((g a0 a1 a2 a3) + (spec_word a0 a1 a2 (g a0 a1 a2 a3))) + 1)"
  have some "spec_start_of_fit g"
  { unfold [spec_start_of_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_start_of_fit g" "g"
  assumption
qed

theorem spec_start_of_open: !g. spec_start_of_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = a3) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (((g a4 a0 a1 a2 a3) + (spec_word a0 a1 a2 (g a4 a0 a1 a2 a3))) + 1))
proof intro; unfold_at h1 [spec_start_of_fit_def]; conjs >> assumption qed

theorem spec_start_of_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_start_of 0 a0 a1 a2 a3 = a3) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_start_of (a4 + 1) a0 a1 a2 a3 = (((spec_start_of a4 a0 a1 a2 a3) + (spec_word a0 a1 a2 (spec_start_of a4 a0 a1 a2 a3))) + 1))
proof unfold [spec_start_of_def]; apply spec_start_of_open "@g. spec_start_of_fit g"; apply spec_start_of_holds qed

theorem spec_start_of_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_start_of 0 a0 a1 a2 a3 = a3
proof note u spec_start_of_unfold; cases u; assumption qed

theorem spec_start_of_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_start_of (a4 + 1) a0 a1 a2 a3 = (((spec_start_of a4 a0 a1 a2 a3) + (spec_word a0 a1 a2 (spec_start_of a4 a0 a1 a2 a3))) + 1)
proof note u spec_start_of_unfold; cases u; assumption qed

theorem spec_packed_holds: spec_packed_fit (@g. spec_packed_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (((g a0 a1 a2) * 256) + (spec_last_byte a0 a1 a2 (a3 + 1)))"
  have some "spec_packed_fit g"
  { unfold [spec_packed_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_packed_fit g" "g"
  assumption
qed

theorem spec_packed_open: !g. spec_packed_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (((g a3 a0 a1 a2) * 256) + (spec_last_byte a0 a1 a2 (a3 + 1))))
proof intro; unfold_at h1 [spec_packed_fit_def]; conjs >> assumption qed

theorem spec_packed_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_packed 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_packed (a3 + 1) a0 a1 a2 = (((spec_packed a3 a0 a1 a2) * 256) + (spec_last_byte a0 a1 a2 (a3 + 1))))
proof unfold [spec_packed_def]; apply spec_packed_open "@g. spec_packed_fit g"; apply spec_packed_holds qed

theorem spec_packed_0: !(a0:num -> num) (a1:num) (a2:num). spec_packed 0 a0 a1 a2 = 0
proof note u spec_packed_unfold; cases u; assumption qed

theorem spec_packed_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_packed (a3 + 1) a0 a1 a2 = (((spec_packed a3 a0 a1 a2) * 256) + (spec_last_byte a0 a1 a2 (a3 + 1)))
proof note u spec_packed_unfold; cases u; assumption qed

theorem spec_number_holds: spec_number_fit (@g. spec_number_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 0" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (((g a0 a1 a2) * 10) + (DIFF (spec_last_byte a0 a1 a2 (a3 + 1)) 48))"
  have some "spec_number_fit g"
  { unfold [spec_number_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_number_fit g" "g"
  assumption
qed

theorem spec_number_open: !g. spec_number_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (((g a3 a0 a1 a2) * 10) + (DIFF (spec_last_byte a0 a1 a2 (a3 + 1)) 48)))
proof intro; unfold_at h1 [spec_number_fit_def]; conjs >> assumption qed

theorem spec_number_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_number 0 a0 a1 a2 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_number (a3 + 1) a0 a1 a2 = (((spec_number a3 a0 a1 a2) * 10) + (DIFF (spec_last_byte a0 a1 a2 (a3 + 1)) 48)))
proof unfold [spec_number_def]; apply spec_number_open "@g. spec_number_fit g"; apply spec_number_holds qed

theorem spec_number_0: !(a0:num -> num) (a1:num) (a2:num). spec_number 0 a0 a1 a2 = 0
proof note u spec_number_unfold; cases u; assumption qed

theorem spec_number_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_number (a3 + 1) a0 a1 a2 = (((spec_number a3 a0 a1 a2) * 10) + (DIFF (spec_last_byte a0 a1 a2 (a3 + 1)) 48))
proof note u spec_number_unfold; cases u; assumption qed

theorem spec_tally_in_holds: spec_tally_in_fit (@g. spec_tally_in_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a4:num). 0" "\(g:(num -> num) -> num -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (g a0 a1 a2 a4) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 0 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then ((g a0 a1 a2 a4) + 1) else (g a0 a1 a2 a4))))"
  have some "spec_tally_in_fit g"
  { unfold [spec_tally_in_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_tally_in_fit g" "g"
  assumption
qed

theorem spec_tally_in_open: !g. spec_tally_in_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a4:num). g 0 a0 a1 a2 a4 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). g (a3 + 1) a0 a1 a2 a4 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (g a3 a0 a1 a2 a4) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 0 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then ((g a3 a0 a1 a2 a4) + 1) else (g a3 a0 a1 a2 a4)))))
proof intro; unfold_at h1 [spec_tally_in_fit_def]; conjs >> assumption qed

theorem spec_tally_in_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a4:num). spec_tally_in 0 a0 a1 a2 a4 = 0) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). spec_tally_in (a3 + 1) a0 a1 a2 a4 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (spec_tally_in a3 a0 a1 a2 a4) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 0 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then ((spec_tally_in a3 a0 a1 a2 a4) + 1) else (spec_tally_in a3 a0 a1 a2 a4)))))
proof unfold [spec_tally_in_def]; apply spec_tally_in_open "@g. spec_tally_in_fit g"; apply spec_tally_in_holds qed

theorem spec_tally_in_0: !(a0:num -> num) (a1:num) (a2:num) (a4:num). spec_tally_in 0 a0 a1 a2 a4 = 0
proof note u spec_tally_in_unfold; cases u; assumption qed

theorem spec_tally_in_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num). spec_tally_in (a3 + 1) a0 a1 a2 a4 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (spec_tally_in a3 a0 a1 a2 a4) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 0 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then ((spec_tally_in a3 a0 a1 a2 a4) + 1) else (spec_tally_in a3 a0 a1 a2 a4))))
proof note u spec_tally_in_unfold; cases u; assumption qed

theorem spec_line_in_holds: spec_line_in_fit (@g. spec_line_in_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). 4294967295" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (g a0 a1 a2 a4 a5) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 4294967295 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then (if ((spec_tally_in a3 a0 a1 a2 a4) = a5) then a3 else (g a0 a1 a2 a4 a5)) else (g a0 a1 a2 a4 a5))))"
  have some "spec_line_in_fit g"
  { unfold [spec_line_in_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_line_in_fit g" "g"
  assumption
qed

theorem spec_line_in_open: !g. spec_line_in_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). g 0 a0 a1 a2 a4 a5 = 4294967295) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). g (a3 + 1) a0 a1 a2 a4 a5 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (g a3 a0 a1 a2 a4 a5) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 4294967295 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then (if ((spec_tally_in a3 a0 a1 a2 a4) = a5) then a3 else (g a3 a0 a1 a2 a4 a5)) else (g a3 a0 a1 a2 a4 a5)))))
proof intro; unfold_at h1 [spec_line_in_fit_def]; conjs >> assumption qed

theorem spec_line_in_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). spec_line_in 0 a0 a1 a2 a4 a5 = 4294967295) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). spec_line_in (a3 + 1) a0 a1 a2 a4 a5 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (spec_line_in a3 a0 a1 a2 a4 a5) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 4294967295 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then (if ((spec_tally_in a3 a0 a1 a2 a4) = a5) then a3 else (spec_line_in a3 a0 a1 a2 a4 a5)) else (spec_line_in a3 a0 a1 a2 a4 a5)))))
proof unfold [spec_line_in_def]; apply spec_line_in_open "@g. spec_line_in_fit g"; apply spec_line_in_holds qed

theorem spec_line_in_0: !(a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). spec_line_in 0 a0 a1 a2 a4 a5 = 4294967295
proof note u spec_line_in_unfold; cases u; assumption qed

theorem spec_line_in_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num) (a4:num) (a5:num). spec_line_in (a3 + 1) a0 a1 a2 a4 a5 = (if ((spec_fresh_line a0 a1 a2 a3) = 0) then (spec_line_in a3 a0 a1 a2 a4 a5) else (if ((spec_kind_in a0 a1 a2 a3) = 8) then 4294967295 else (if ((spec_class (spec_kind_in a0 a1 a2 a3)) = a4) then (if ((spec_tally_in a3 a0 a1 a2 a4) = a5) then a3 else (spec_line_in a3 a0 a1 a2 a4 a5)) else (spec_line_in a3 a0 a1 a2 a4 a5))))
proof note u spec_line_in_unfold; cases u; assumption qed

theorem spec_digits_holds: spec_digits_fit (@g. spec_digits_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 1" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((g a0 a1 a2) = 1) then (if ((spec_digit (spec_last_byte a0 a1 a2 (a3 + 1))) = 1) then 1 else 0) else 0)"
  have some "spec_digits_fit g"
  { unfold [spec_digits_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_digits_fit g" "g"
  assumption
qed

theorem spec_digits_open: !g. spec_digits_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((g a3 a0 a1 a2) = 1) then (if ((spec_digit (spec_last_byte a0 a1 a2 (a3 + 1))) = 1) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_digits_fit_def]; conjs >> assumption qed

theorem spec_digits_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_digits 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_digits (a3 + 1) a0 a1 a2 = (if ((spec_digits a3 a0 a1 a2) = 1) then (if ((spec_digit (spec_last_byte a0 a1 a2 (a3 + 1))) = 1) then 1 else 0) else 0))
proof unfold [spec_digits_def]; apply spec_digits_open "@g. spec_digits_fit g"; apply spec_digits_holds qed

theorem spec_digits_0: !(a0:num -> num) (a1:num) (a2:num). spec_digits 0 a0 a1 a2 = 1
proof note u spec_digits_unfold; cases u; assumption qed

theorem spec_digits_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_digits (a3 + 1) a0 a1 a2 = (if ((spec_digits a3 a0 a1 a2) = 1) then (if ((spec_digit (spec_last_byte a0 a1 a2 (a3 + 1))) = 1) then 1 else 0) else 0)
proof note u spec_digits_unfold; cases u; assumption qed

theorem spec_count_holds: spec_count_fit (@g. spec_count_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). a4" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((spec_ended a0 a1 a2 a3 a4) = 1) then a4 else (g a0 a1 a2 a3 (a4 + 1)))"
  have some "spec_count_fit g"
  { unfold [spec_count_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_count_fit g" "g"
  assumption
qed

theorem spec_count_open: !g. spec_count_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = a4) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_ended a0 a1 a2 a3 a4) = 1) then a4 else (g a5 a0 a1 a2 a3 (a4 + 1))))
proof intro; unfold_at h1 [spec_count_fit_def]; conjs >> assumption qed

theorem spec_count_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_count 0 a0 a1 a2 a3 a4 = a4) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_count (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_ended a0 a1 a2 a3 a4) = 1) then a4 else (spec_count a5 a0 a1 a2 a3 (a4 + 1))))
proof unfold [spec_count_def]; apply spec_count_open "@g. spec_count_fit g"; apply spec_count_holds qed

theorem spec_count_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_count 0 a0 a1 a2 a3 a4 = a4
proof note u spec_count_unfold; cases u; assumption qed

theorem spec_count_next: !(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_count (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_ended a0 a1 a2 a3 a4) = 1) then a4 else (spec_count a5 a0 a1 a2 a3 (a4 + 1)))
proof note u spec_count_unfold; cases u; assumption qed

theorem spec_spaced_holds: spec_spaced_fit (@g. spec_spaced_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 1" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((g a0 a1 a2 a3 a4) = 1) then (if ((spec_last_byte a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 32) then (if (1 <= (spec_word a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3))) then (if ((spec_form a4 a5) = 2) then 1 else (if ((spec_form a4 a5) = 1) then (if ((spec_figures a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 1) then 1 else 0) else 0)) else 0) else 0) else 0)"
  have some "spec_spaced_fit g"
  { unfold [spec_spaced_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_spaced_fit g" "g"
  assumption
qed

theorem spec_spaced_open: !g. spec_spaced_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 1) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((g a5 a0 a1 a2 a3 a4) = 1) then (if ((spec_last_byte a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 32) then (if (1 <= (spec_word a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3))) then (if ((spec_form a4 a5) = 2) then 1 else (if ((spec_form a4 a5) = 1) then (if ((spec_figures a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 1) then 1 else 0) else 0)) else 0) else 0) else 0))
proof intro; unfold_at h1 [spec_spaced_fit_def]; conjs >> assumption qed

theorem spec_spaced_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_spaced 0 a0 a1 a2 a3 a4 = 1) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_spaced (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_spaced a5 a0 a1 a2 a3 a4) = 1) then (if ((spec_last_byte a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 32) then (if (1 <= (spec_word a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3))) then (if ((spec_form a4 a5) = 2) then 1 else (if ((spec_form a4 a5) = 1) then (if ((spec_figures a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 1) then 1 else 0) else 0)) else 0) else 0) else 0))
proof unfold [spec_spaced_def]; apply spec_spaced_open "@g. spec_spaced_fit g"; apply spec_spaced_holds qed

theorem spec_spaced_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_spaced 0 a0 a1 a2 a3 a4 = 1
proof note u spec_spaced_unfold; cases u; assumption qed

theorem spec_spaced_next: !(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_spaced (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_spaced a5 a0 a1 a2 a3 a4) = 1) then (if ((spec_last_byte a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 32) then (if (1 <= (spec_word a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3))) then (if ((spec_form a4 a5) = 2) then 1 else (if ((spec_form a4 a5) = 1) then (if ((spec_figures a0 a1 a2 (spec_start_of (a5 + 1) a0 a1 a2 a3)) = 1) then 1 else 0) else 0)) else 0) else 0) else 0)
proof note u spec_spaced_unfold; cases u; assumption qed

theorem spec_entry_of_holds: spec_entry_of_fit (@g. spec_entry_of_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). 4294967295" "\(g:(num -> num) -> num -> num -> num -> (num -> num) -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). (if ((spec_named a0 a1 a2 a3 a4 a5 a6 a7) = 1) then a7 else (g a0 a1 a2 a3 a4 a5 a6))"
  have some "spec_entry_of_fit g"
  { unfold [spec_entry_of_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_entry_of_fit g" "g"
  assumption
qed

theorem spec_entry_of_open: !g. spec_entry_of_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 4294967295) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_named a0 a1 a2 a3 a4 a5 a6 a7) = 1) then a7 else (g a7 a0 a1 a2 a3 a4 a5 a6)))
proof intro; unfold_at h1 [spec_entry_of_fit_def]; conjs >> assumption qed

theorem spec_entry_of_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_entry_of 0 a0 a1 a2 a3 a4 a5 a6 = 4294967295) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_entry_of (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_named a0 a1 a2 a3 a4 a5 a6 a7) = 1) then a7 else (spec_entry_of a7 a0 a1 a2 a3 a4 a5 a6)))
proof unfold [spec_entry_of_def]; apply spec_entry_of_open "@g. spec_entry_of_fit g"; apply spec_entry_of_holds qed

theorem spec_entry_of_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_entry_of 0 a0 a1 a2 a3 a4 a5 a6 = 4294967295
proof note u spec_entry_of_unfold; cases u; assumption qed

theorem spec_entry_of_next: !(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num). spec_entry_of (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_named a0 a1 a2 a3 a4 a5 a6 a7) = 1) then a7 else (spec_entry_of a7 a0 a1 a2 a3 a4 a5 a6))
proof note u spec_entry_of_unfold; cases u; assumption qed

theorem spec_spells_holds: spec_spells_fit (@g. spec_spells_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). 1" "\(g:(num -> num) -> num -> num -> num -> (num -> num) -> num -> num -> num -> num) (a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). (if ((g a0 a1 a2 a3 a4 a5 a6 a7) = 1) then (if ((spec_prior a4 a5 a6 (a7 + (a8 + 1))) = (spec_last_byte a0 a1 a2 (a3 + (a8 + 1)))) then 1 else 0) else 0)"
  have some "spec_spells_fit g"
  { unfold [spec_spells_fit_def]; split
    { intro; simp }
    { intro; have next "a8 + 1 = SUC a8" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_spells_fit g" "g"
  assumption
qed

theorem spec_spells_open: !g. spec_spells_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). g 0 a0 a1 a2 a3 a4 a5 a6 a7 = 1) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). g (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if ((g a8 a0 a1 a2 a3 a4 a5 a6 a7) = 1) then (if ((spec_prior a4 a5 a6 (a7 + (a8 + 1))) = (spec_last_byte a0 a1 a2 (a3 + (a8 + 1)))) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_spells_fit_def]; conjs >> assumption qed

theorem spec_spells_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). spec_spells 0 a0 a1 a2 a3 a4 a5 a6 a7 = 1) /\ (!(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). spec_spells (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if ((spec_spells a8 a0 a1 a2 a3 a4 a5 a6 a7) = 1) then (if ((spec_prior a4 a5 a6 (a7 + (a8 + 1))) = (spec_last_byte a0 a1 a2 (a3 + (a8 + 1)))) then 1 else 0) else 0))
proof unfold [spec_spells_def]; apply spec_spells_open "@g. spec_spells_fit g"; apply spec_spells_holds qed

theorem spec_spells_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). spec_spells 0 a0 a1 a2 a3 a4 a5 a6 a7 = 1
proof note u spec_spells_unfold; cases u; assumption qed

theorem spec_spells_next: !(a8:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num -> num) (a5:num) (a6:num) (a7:num). spec_spells (a8 + 1) a0 a1 a2 a3 a4 a5 a6 a7 = (if ((spec_spells a8 a0 a1 a2 a3 a4 a5 a6 a7) = 1) then (if ((spec_prior a4 a5 a6 (a7 + (a8 + 1))) = (spec_last_byte a0 a1 a2 (a3 + (a8 + 1)))) then 1 else 0) else 0)
proof note u spec_spells_unfold; cases u; assumption qed

theorem spec_shape_at_holds: spec_shape_at_fit (@g. spec_shape_at_fit g)
proof
  use num_rec "\(a0:num) (a1:num). a0" "\(g:num -> num -> num) (a2:num) (a0:num) (a1:num). (DIV (spec_loaded (g a0 a1) a1) 4)"
  have some "spec_shape_at_fit g"
  { unfold [spec_shape_at_fit_def]; split
    { intro; simp }
    { intro; have next "a2 + 1 = SUC a2" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_shape_at_fit g" "g"
  assumption
qed

theorem spec_shape_at_open: !g. spec_shape_at_fit g ==> (!(a0:num) (a1:num). g 0 a0 a1 = a0) /\ (!(a2:num) (a0:num) (a1:num). g (a2 + 1) a0 a1 = (DIV (spec_loaded (g a2 a0 a1) a1) 4))
proof intro; unfold_at h1 [spec_shape_at_fit_def]; conjs >> assumption qed

theorem spec_shape_at_unfold: (!(a0:num) (a1:num). spec_shape_at 0 a0 a1 = a0) /\ (!(a2:num) (a0:num) (a1:num). spec_shape_at (a2 + 1) a0 a1 = (DIV (spec_loaded (spec_shape_at a2 a0 a1) a1) 4))
proof unfold [spec_shape_at_def]; apply spec_shape_at_open "@g. spec_shape_at_fit g"; apply spec_shape_at_holds qed

theorem spec_shape_at_0: !(a0:num) (a1:num). spec_shape_at 0 a0 a1 = a0
proof note u spec_shape_at_unfold; cases u; assumption qed

theorem spec_shape_at_next: !(a2:num) (a0:num) (a1:num). spec_shape_at (a2 + 1) a0 a1 = (DIV (spec_loaded (spec_shape_at a2 a0 a1) a1) 4)
proof note u spec_shape_at_unfold; cases u; assumption qed

theorem spec_given_holds: spec_given_fit (@g. spec_given_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). 0" "\(g:(num -> num) -> num -> num -> (num -> num) -> num -> num -> num -> num) (a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). (if ((g a0 a1 a2 a3 a4 a5 a7) = 1) then 1 else (if ((spec_gives a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0))"
  have some "spec_given_fit g"
  { unfold [spec_given_fit_def]; split
    { intro; simp }
    { intro; have next "a6 + 1 = SUC a6" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_given_fit g" "g"
  assumption
qed

theorem spec_given_open: !g. spec_given_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). g 0 a0 a1 a2 a3 a4 a5 a7 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). g (a6 + 1) a0 a1 a2 a3 a4 a5 a7 = (if ((g a6 a0 a1 a2 a3 a4 a5 a7) = 1) then 1 else (if ((spec_gives a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0)))
proof intro; unfold_at h1 [spec_given_fit_def]; conjs >> assumption qed

theorem spec_given_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). spec_given 0 a0 a1 a2 a3 a4 a5 a7 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). spec_given (a6 + 1) a0 a1 a2 a3 a4 a5 a7 = (if ((spec_given a6 a0 a1 a2 a3 a4 a5 a7) = 1) then 1 else (if ((spec_gives a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0)))
proof unfold [spec_given_def]; apply spec_given_open "@g. spec_given_fit g"; apply spec_given_holds qed

theorem spec_given_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). spec_given 0 a0 a1 a2 a3 a4 a5 a7 = 0
proof note u spec_given_unfold; cases u; assumption qed

theorem spec_given_next: !(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a7:num). spec_given (a6 + 1) a0 a1 a2 a3 a4 a5 a7 = (if ((spec_given a6 a0 a1 a2 a3 a4 a5 a7) = 1) then 1 else (if ((spec_gives a0 a1 a2 a3 a4 a5 a6 a7) = 1) then 1 else 0))
proof note u spec_given_unfold; cases u; assumption qed

theorem spec_fixed_words_holds: spec_fixed_words_fit (@g. spec_fixed_words_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num). 1" "\(g:(num -> num) -> num -> num -> num) (a3:num) (a0:num -> num) (a1:num) (a2:num). (if ((g a0 a1 a2) = 1) then (if ((spec_fixed_name_at a0 a1 a2 a3) = 1) then 1 else 0) else 0)"
  have some "spec_fixed_words_fit g"
  { unfold [spec_fixed_words_fit_def]; split
    { intro; simp }
    { intro; have next "a3 + 1 = SUC a3" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_fixed_words_fit g" "g"
  assumption
qed

theorem spec_fixed_words_open: !g. spec_fixed_words_fit g ==> (!(a0:num -> num) (a1:num) (a2:num). g 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). g (a3 + 1) a0 a1 a2 = (if ((g a3 a0 a1 a2) = 1) then (if ((spec_fixed_name_at a0 a1 a2 a3) = 1) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_fixed_words_fit_def]; conjs >> assumption qed

theorem spec_fixed_words_unfold: (!(a0:num -> num) (a1:num) (a2:num). spec_fixed_words 0 a0 a1 a2 = 1) /\ (!(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_fixed_words (a3 + 1) a0 a1 a2 = (if ((spec_fixed_words a3 a0 a1 a2) = 1) then (if ((spec_fixed_name_at a0 a1 a2 a3) = 1) then 1 else 0) else 0))
proof unfold [spec_fixed_words_def]; apply spec_fixed_words_open "@g. spec_fixed_words_fit g"; apply spec_fixed_words_holds qed

theorem spec_fixed_words_0: !(a0:num -> num) (a1:num) (a2:num). spec_fixed_words 0 a0 a1 a2 = 1
proof note u spec_fixed_words_unfold; cases u; assumption qed

theorem spec_fixed_words_next: !(a3:num) (a0:num -> num) (a1:num) (a2:num). spec_fixed_words (a3 + 1) a0 a1 a2 = (if ((spec_fixed_words a3 a0 a1 a2) = 1) then (if ((spec_fixed_name_at a0 a1 a2 a3) = 1) then 1 else 0) else 0)
proof note u spec_fixed_words_unfold; cases u; assumption qed

theorem spec_in_order_holds: spec_in_order_fit (@g. spec_in_order_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). 0" "\(g:(num -> num) -> num -> num -> (num -> num) -> num -> num -> num -> num) (a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). (if ((spec_at_cell a0 a1 a2 (a6 * 8)) = 8) then 1 else (if ((spec_at_cell a0 a1 a2 ((spec_rest a0 a1 a2 a6) * 8)) = 8) then 1 else (if ((spec_precedes a3 a4 a5 (spec_label a0 a1 a2 a6) (spec_label a0 a1 a2 (spec_rest a0 a1 a2 a6))) = 1) then (if ((g a0 a1 a2 a3 a4 a5 (spec_rest a0 a1 a2 a6)) = 1) then 1 else 0) else 0)))"
  have some "spec_in_order_fit g"
  { unfold [spec_in_order_fit_def]; split
    { intro; simp }
    { intro; have next "a7 + 1 = SUC a7" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_in_order_fit g" "g"
  assumption
qed

theorem spec_in_order_open: !g. spec_in_order_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). g 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). g (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_at_cell a0 a1 a2 (a6 * 8)) = 8) then 1 else (if ((spec_at_cell a0 a1 a2 ((spec_rest a0 a1 a2 a6) * 8)) = 8) then 1 else (if ((spec_precedes a3 a4 a5 (spec_label a0 a1 a2 a6) (spec_label a0 a1 a2 (spec_rest a0 a1 a2 a6))) = 1) then (if ((g a7 a0 a1 a2 a3 a4 a5 (spec_rest a0 a1 a2 a6)) = 1) then 1 else 0) else 0))))
proof intro; unfold_at h1 [spec_in_order_fit_def]; conjs >> assumption qed

theorem spec_in_order_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). spec_in_order 0 a0 a1 a2 a3 a4 a5 a6 = 0) /\ (!(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). spec_in_order (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_at_cell a0 a1 a2 (a6 * 8)) = 8) then 1 else (if ((spec_at_cell a0 a1 a2 ((spec_rest a0 a1 a2 a6) * 8)) = 8) then 1 else (if ((spec_precedes a3 a4 a5 (spec_label a0 a1 a2 a6) (spec_label a0 a1 a2 (spec_rest a0 a1 a2 a6))) = 1) then (if ((spec_in_order a7 a0 a1 a2 a3 a4 a5 (spec_rest a0 a1 a2 a6)) = 1) then 1 else 0) else 0))))
proof unfold [spec_in_order_def]; apply spec_in_order_open "@g. spec_in_order_fit g"; apply spec_in_order_holds qed

theorem spec_in_order_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). spec_in_order 0 a0 a1 a2 a3 a4 a5 a6 = 0
proof note u spec_in_order_unfold; cases u; assumption qed

theorem spec_in_order_next: !(a7:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) (a6:num). spec_in_order (a7 + 1) a0 a1 a2 a3 a4 a5 a6 = (if ((spec_at_cell a0 a1 a2 (a6 * 8)) = 8) then 1 else (if ((spec_at_cell a0 a1 a2 ((spec_rest a0 a1 a2 a6) * 8)) = 8) then 1 else (if ((spec_precedes a3 a4 a5 (spec_label a0 a1 a2 a6) (spec_label a0 a1 a2 (spec_rest a0 a1 a2 a6))) = 1) then (if ((spec_in_order a7 a0 a1 a2 a3 a4 a5 (spec_rest a0 a1 a2 a6)) = 1) then 1 else 0) else 0)))
proof note u spec_in_order_unfold; cases u; assumption qed

theorem spec_referred_holds: spec_referred_fit (@g. spec_referred_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 1" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (if ((g a0 a1 a2 a3) = 1) then (if ((spec_points_back a0 a1 a2 a3 (a4 + 1)) = 1) then 1 else 0) else 0)"
  have some "spec_referred_fit g"
  { unfold [spec_referred_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_referred_fit g" "g"
  assumption
qed

theorem spec_referred_open: !g. spec_referred_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (if ((g a4 a0 a1 a2 a3) = 1) then (if ((spec_points_back a0 a1 a2 a3 (a4 + 1)) = 1) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_referred_fit_def]; conjs >> assumption qed

theorem spec_referred_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_referred 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_referred (a4 + 1) a0 a1 a2 a3 = (if ((spec_referred a4 a0 a1 a2 a3) = 1) then (if ((spec_points_back a0 a1 a2 a3 (a4 + 1)) = 1) then 1 else 0) else 0))
proof unfold [spec_referred_def]; apply spec_referred_open "@g. spec_referred_fit g"; apply spec_referred_holds qed

theorem spec_referred_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_referred 0 a0 a1 a2 a3 = 1
proof note u spec_referred_unfold; cases u; assumption qed

theorem spec_referred_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_referred (a4 + 1) a0 a1 a2 a3 = (if ((spec_referred a4 a0 a1 a2 a3) = 1) then (if ((spec_points_back a0 a1 a2 a3 (a4 + 1)) = 1) then 1 else 0) else 0)
proof note u spec_referred_unfold; cases u; assumption qed

theorem spec_all_letters_holds: spec_all_letters_fit (@g. spec_all_letters_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 1" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (if ((g a0 a1 a2 a3) = 1) then (if (32 < (spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1))) then (if ((spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1)) < 256) then 1 else 0) else 0) else 0)"
  have some "spec_all_letters_fit g"
  { unfold [spec_all_letters_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_all_letters_fit g" "g"
  assumption
qed

theorem spec_all_letters_open: !g. spec_all_letters_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (if ((g a4 a0 a1 a2 a3) = 1) then (if (32 < (spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1))) then (if ((spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1)) < 256) then 1 else 0) else 0) else 0))
proof intro; unfold_at h1 [spec_all_letters_fit_def]; conjs >> assumption qed

theorem spec_all_letters_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_all_letters 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_all_letters (a4 + 1) a0 a1 a2 a3 = (if ((spec_all_letters a4 a0 a1 a2 a3) = 1) then (if (32 < (spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1))) then (if ((spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1)) < 256) then 1 else 0) else 0) else 0))
proof unfold [spec_all_letters_def]; apply spec_all_letters_open "@g. spec_all_letters_fit g"; apply spec_all_letters_holds qed

theorem spec_all_letters_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_all_letters 0 a0 a1 a2 a3 = 1
proof note u spec_all_letters_unfold; cases u; assumption qed

theorem spec_all_letters_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_all_letters (a4 + 1) a0 a1 a2 a3 = (if ((spec_all_letters a4 a0 a1 a2 a3) = 1) then (if (32 < (spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1))) then (if ((spec_drawn a0 a1 a2 (DIFF (a3 + (a4 + 1)) 1)) < 256) then 1 else 0) else 0) else 0)
proof note u spec_all_letters_unfold; cases u; assumption qed

theorem spec_others_holds: spec_others_fit (@g. spec_others_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num). 1" "\(g:(num -> num) -> num -> num -> num -> num) (a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). (if ((g a0 a1 a2 a3) = 1) then (if (a4 = a3) then 1 else (if ~((spec_one_word a0 a1 a2 a3 a4) = 1) then 1 else 0)) else 0)"
  have some "spec_others_fit g"
  { unfold [spec_others_fit_def]; split
    { intro; simp }
    { intro; have next "a4 + 1 = SUC a4" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_others_fit g" "g"
  assumption
qed

theorem spec_others_open: !g. spec_others_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num). g 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). g (a4 + 1) a0 a1 a2 a3 = (if ((g a4 a0 a1 a2 a3) = 1) then (if (a4 = a3) then 1 else (if ~((spec_one_word a0 a1 a2 a3 a4) = 1) then 1 else 0)) else 0))
proof intro; unfold_at h1 [spec_others_fit_def]; conjs >> assumption qed

theorem spec_others_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_others 0 a0 a1 a2 a3 = 1) /\ (!(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_others (a4 + 1) a0 a1 a2 a3 = (if ((spec_others a4 a0 a1 a2 a3) = 1) then (if (a4 = a3) then 1 else (if ~((spec_one_word a0 a1 a2 a3 a4) = 1) then 1 else 0)) else 0))
proof unfold [spec_others_def]; apply spec_others_open "@g. spec_others_fit g"; apply spec_others_holds qed

theorem spec_others_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num). spec_others 0 a0 a1 a2 a3 = 1
proof note u spec_others_unfold; cases u; assumption qed

theorem spec_others_next: !(a4:num) (a0:num -> num) (a1:num) (a2:num) (a3:num). spec_others (a4 + 1) a0 a1 a2 a3 = (if ((spec_others a4 a0 a1 a2 a3) = 1) then (if (a4 = a3) then 1 else (if ~((spec_one_word a0 a1 a2 a3 a4) = 1) then 1 else 0)) else 0)
proof note u spec_others_unfold; cases u; assumption qed

theorem spec_same_letters_holds: spec_same_letters_fit (@g. spec_same_letters_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). 1" "\(g:(num -> num) -> num -> num -> num -> num -> num) (a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). (if ((g a0 a1 a2 a3 a4) = 1) then (if ((load 4 a0 (a1 + ((DIFF (a3 + (a5 + 1)) 1) * 4))) = (load 4 a0 (a1 + ((DIFF (a4 + (a5 + 1)) 1) * 4)))) then 1 else 0) else 0)"
  have some "spec_same_letters_fit g"
  { unfold [spec_same_letters_fit_def]; split
    { intro; simp }
    { intro; have next "a5 + 1 = SUC a5" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_same_letters_fit g" "g"
  assumption
qed

theorem spec_same_letters_open: !g. spec_same_letters_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g 0 a0 a1 a2 a3 a4 = 1) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). g (a5 + 1) a0 a1 a2 a3 a4 = (if ((g a5 a0 a1 a2 a3 a4) = 1) then (if ((load 4 a0 (a1 + ((DIFF (a3 + (a5 + 1)) 1) * 4))) = (load 4 a0 (a1 + ((DIFF (a4 + (a5 + 1)) 1) * 4)))) then 1 else 0) else 0))
proof intro; unfold_at h1 [spec_same_letters_fit_def]; conjs >> assumption qed

theorem spec_same_letters_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_same_letters 0 a0 a1 a2 a3 a4 = 1) /\ (!(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_same_letters (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_same_letters a5 a0 a1 a2 a3 a4) = 1) then (if ((load 4 a0 (a1 + ((DIFF (a3 + (a5 + 1)) 1) * 4))) = (load 4 a0 (a1 + ((DIFF (a4 + (a5 + 1)) 1) * 4)))) then 1 else 0) else 0))
proof unfold [spec_same_letters_def]; apply spec_same_letters_open "@g. spec_same_letters_fit g"; apply spec_same_letters_holds qed

theorem spec_same_letters_0: !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_same_letters 0 a0 a1 a2 a3 a4 = 1
proof note u spec_same_letters_unfold; cases u; assumption qed

theorem spec_same_letters_next: !(a5:num) (a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). spec_same_letters (a5 + 1) a0 a1 a2 a3 a4 = (if ((spec_same_letters a5 a0 a1 a2 a3 a4) = 1) then (if ((load 4 a0 (a1 + ((DIFF (a3 + (a5 + 1)) 1) * 4))) = (load 4 a0 (a1 + ((DIFF (a4 + (a5 + 1)) 1) * 4)))) then 1 else 0) else 0)
proof note u spec_same_letters_unfold; cases u; assumption qed

