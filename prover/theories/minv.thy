theorem all_lt_suc: !P n. (!j. j < n + 1 ==> P j) <=> (!j. j < n ==> P j) /\ P n
proof
  intro; split
  { intro; split { intro; apply h1; arith } { apply h1; arith } }
  { intro
    note o arith_lt_total "j" "n"
    cases o
    { apply h1; assumption }
    { have e "j = n" { arith }; rewrite [e]; assumption } }
qed

theorem all_lt_zero: !P. (!j. j < 0 ==> P j) <=> T
proof intro; simp qed

theorem min_zero: !a b. MIN a b = 0 <=> a = 0 \/ b = 0
proof
  intro; unfold [MIN_def]
  cases "a <= (b:num)"
  { have c "a <= b <=> T" { simp }
    rewrite [c, cond_true]; split
    { intro; left; assumption }
    { intro; cases h2 { assumption } { arith [arith_zero_le] } } }
  { have c "a <= b <=> F" { simp }
    have lt "b < a" { unfold_at h1 [arith_not_le]; assumption }
    rewrite [c, cond_false]; split
    { intro; right; assumption }
    { intro; cases h2 { arith [arith_zero_le] } { assumption } } }
qed

theorem all_sixteen: !P. (!j. j < 16 ==> P j) <=>
  P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\
  P 8 /\ P 9 /\ P 10 /\ P 11 /\ P 12 /\ P 13 /\ P 14 /\ P 15
proof
  intro
  have s1 "(!j. j < 1 ==> P j) <=> (!j. j < 0 ==> P j) /\ P 0"
    { have e "0 + 1 = 1" { simp }; note t all_lt_suc "P:num -> bool" "0"; unfold_at t [e]; assumption }
  have s2 "(!j. j < 2 ==> P j) <=> (!j. j < 1 ==> P j) /\ P 1"
    { have e "1 + 1 = 2" { simp }; note t all_lt_suc "P:num -> bool" "1"; unfold_at t [e]; assumption }
  have s3 "(!j. j < 3 ==> P j) <=> (!j. j < 2 ==> P j) /\ P 2"
    { have e "2 + 1 = 3" { simp }; note t all_lt_suc "P:num -> bool" "2"; unfold_at t [e]; assumption }
  have s4 "(!j. j < 4 ==> P j) <=> (!j. j < 3 ==> P j) /\ P 3"
    { have e "3 + 1 = 4" { simp }; note t all_lt_suc "P:num -> bool" "3"; unfold_at t [e]; assumption }
  have s5 "(!j. j < 5 ==> P j) <=> (!j. j < 4 ==> P j) /\ P 4"
    { have e "4 + 1 = 5" { simp }; note t all_lt_suc "P:num -> bool" "4"; unfold_at t [e]; assumption }
  have s6 "(!j. j < 6 ==> P j) <=> (!j. j < 5 ==> P j) /\ P 5"
    { have e "5 + 1 = 6" { simp }; note t all_lt_suc "P:num -> bool" "5"; unfold_at t [e]; assumption }
  have s7 "(!j. j < 7 ==> P j) <=> (!j. j < 6 ==> P j) /\ P 6"
    { have e "6 + 1 = 7" { simp }; note t all_lt_suc "P:num -> bool" "6"; unfold_at t [e]; assumption }
  have s8 "(!j. j < 8 ==> P j) <=> (!j. j < 7 ==> P j) /\ P 7"
    { have e "7 + 1 = 8" { simp }; note t all_lt_suc "P:num -> bool" "7"; unfold_at t [e]; assumption }
  have s9 "(!j. j < 9 ==> P j) <=> (!j. j < 8 ==> P j) /\ P 8"
    { have e "8 + 1 = 9" { simp }; note t all_lt_suc "P:num -> bool" "8"; unfold_at t [e]; assumption }
  have s10 "(!j. j < 10 ==> P j) <=> (!j. j < 9 ==> P j) /\ P 9"
    { have e "9 + 1 = 10" { simp }; note t all_lt_suc "P:num -> bool" "9"; unfold_at t [e]; assumption }
  have s11 "(!j. j < 11 ==> P j) <=> (!j. j < 10 ==> P j) /\ P 10"
    { have e "10 + 1 = 11" { simp }; note t all_lt_suc "P:num -> bool" "10"; unfold_at t [e]; assumption }
  have s12 "(!j. j < 12 ==> P j) <=> (!j. j < 11 ==> P j) /\ P 11"
    { have e "11 + 1 = 12" { simp }; note t all_lt_suc "P:num -> bool" "11"; unfold_at t [e]; assumption }
  have s13 "(!j. j < 13 ==> P j) <=> (!j. j < 12 ==> P j) /\ P 12"
    { have e "12 + 1 = 13" { simp }; note t all_lt_suc "P:num -> bool" "12"; unfold_at t [e]; assumption }
  have s14 "(!j. j < 14 ==> P j) <=> (!j. j < 13 ==> P j) /\ P 13"
    { have e "13 + 1 = 14" { simp }; note t all_lt_suc "P:num -> bool" "13"; unfold_at t [e]; assumption }
  have s15 "(!j. j < 15 ==> P j) <=> (!j. j < 14 ==> P j) /\ P 14"
    { have e "14 + 1 = 15" { simp }; note t all_lt_suc "P:num -> bool" "14"; unfold_at t [e]; assumption }
  have s16 "(!j. j < 16 ==> P j) <=> (!j. j < 15 ==> P j) /\ P 15"
    { have e "15 + 1 = 16" { simp }; note t all_lt_suc "P:num -> bool" "15"; unfold_at t [e]; assumption }
  rewrite [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, all_lt_zero]
  split >> intro >> conjs >> assumption | simp
qed

theorem minv_zero: !f. ~(MINV f = 0) <=> (!j. j < 16 ==> ~(f j = 0))
proof
  intro
  note s all_sixteen "\j. ~((f:num -> num) j = 0)"
  rewrite [s, MINV_def, min_zero, nnf_not_or]
qed
