theorem bulk_byte: !(h:num -> num) a v. v < 256 ==> (!p. h p < 256) ==>
  !p. UPDATE h a v p < 256
proof
  intro; cases "p = a" >> { simp [UPDATE_def]; { assumption | auto } }
qed

theorem bulk_cut: !a. a < 256 ==> MOD a 256 = a
proof
  intro; apply arith_mod "a" "256" "0" "a" >> arith
qed

theorem bulk_mod_word: !v. v < 18446744073709551616 ==> MOD v WORD = v
proof intro; apply written_fit; unfold [WORD_def]; assumption qed

theorem bulk_limit_8: !b0 b1 b2 b3 b4 b5 b6 b7. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  MOD (b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))) WORD = b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * (b7)))))))
proof
  intro; apply written_fit; unfold [WORD_def]; arith
qed

theorem bulk_away: !(h:num -> num) a v p w. ~(p = a) ==> h p = w ==> UPDATE h a v p = w
proof
  intro; simp [update_same]; assumption
qed

theorem bulk_prefix_1: !(P:num -> num -> bool) (h:num -> num) lower b n v.
  (!j. lower <= j /\ j < n ==> P j (h (b + j))) ==> P n v ==> !j. lower <= j /\ j < n + 1 ==> P j (UPDATE h (b + n) v (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + j = b + n)" { intro; arith }
    simp [update_same]; apply h1; split >> assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem bulk_prefix_at_1: !(P:num -> num -> bool) (h:num -> num) lower b a n v.
  (!j. lower <= j /\ j < n ==> P j (h (b + (a + j)))) ==> P n v ==>
  !j. lower <= j /\ j < n + 1 ==> P j (UPDATE h (b + (a + n)) v (b + (a + j)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  cases "j < n"
  { have ne "~(b + (a + j) = b + (a + n))" { intro; arith }
    simp [update_same]; apply h1; split >> assumption }
  { have e "j = n" { arith }
    rewrite [e, update_at]; assumption }
qed

theorem bulk_prefix_8: !(P:num -> num -> bool) (h:num -> num) lower b n v0 v1 v2 v3 v4 v5 v6 v7.
  (!j. lower <= j /\ j < n ==> P j (h (b + j))) ==>
  P n v0 ==> P (n + 1) v1 ==> P (n + 2) v2 ==> P (n + 3) v3 ==> P (n + 4) v4 ==> P (n + 5) v5 ==> P (n + 6) v6 ==> P (n + 7) v7 ==>
  !j. lower <= j /\ j < n + 8 ==> P j (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (b + n) v0) (b + n + 1) v1) (b + n + 2) v2) (b + n + 3) v3) (b + n + 4) v4) (b + n + 5) v5) (b + n + 6) v6) (b + n + 7) v7 (b + j))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have off1 "b + n + 1 = b + (n + 1)" { arith }
  have off2 "b + n + 2 = b + (n + 2)" { arith }
  have off3 "b + n + 3 = b + (n + 3)" { arith }
  have off4 "b + n + 4 = b + (n + 4)" { arith }
  have off5 "b + n + 5 = b + (n + 5)" { arith }
  have off6 "b + n + 6 = b + (n + 6)" { arith }
  have off7 "b + n + 7 = b + (n + 7)" { arith }
  have inc2 "n + 2 = n + 1 + 1" { arith }
  have inc3 "n + 3 = n + 2 + 1" { arith }
  have inc4 "n + 4 = n + 3 + 1" { arith }
  have inc5 "n + 5 = n + 4 + 1" { arith }
  have inc6 "n + 6 = n + 5 + 1" { arith }
  have inc7 "n + 7 = n + 6 + 1" { arith }
  have inc8 "n + 8 = n + 7 + 1" { arith }
  rewrite [off1, off2, off3, off4, off5, off6, off7]
  rewrite [inc8]; apply bulk_prefix_1 { rewrite [inc7]; apply bulk_prefix_1 { rewrite [inc6]; apply bulk_prefix_1 { rewrite [inc5]; apply bulk_prefix_1 { rewrite [inc4]; apply bulk_prefix_1 { rewrite [inc3]; apply bulk_prefix_1 { rewrite [inc2]; apply bulk_prefix_1 { apply bulk_prefix_1 >> assumption } { assumption } } { assumption } } { assumption } } { assumption } } { assumption } } { assumption } } { assumption }
qed

theorem bulk_prefix_at_8: !(P:num -> num -> bool) (h:num -> num) lower b a n v0 v1 v2 v3 v4 v5 v6 v7.
  (!j. lower <= j /\ j < n ==> P j (h (b + (a + j)))) ==>
  P n v0 ==> P (n + 1) v1 ==> P (n + 2) v2 ==> P (n + 3) v3 ==> P (n + 4) v4 ==> P (n + 5) v5 ==> P (n + 6) v6 ==> P (n + 7) v7 ==>
  !j. lower <= j /\ j < n + 8 ==> P j (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (b + (a + n)) v0) (b + (a + n) + 1) v1) (b + (a + n) + 2) v2) (b + (a + n) + 3) v3) (b + (a + n) + 4) v4) (b + (a + n) + 5) v5) (b + (a + n) + 6) v6) (b + (a + n) + 7) v7 (b + (a + j)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have off1 "b + (a + n) + 1 = b + (a + (n + 1))" { arith }
  have off2 "b + (a + n) + 2 = b + (a + (n + 2))" { arith }
  have off3 "b + (a + n) + 3 = b + (a + (n + 3))" { arith }
  have off4 "b + (a + n) + 4 = b + (a + (n + 4))" { arith }
  have off5 "b + (a + n) + 5 = b + (a + (n + 5))" { arith }
  have off6 "b + (a + n) + 6 = b + (a + (n + 6))" { arith }
  have off7 "b + (a + n) + 7 = b + (a + (n + 7))" { arith }
  have inc2 "n + 2 = n + 1 + 1" { arith }
  have inc3 "n + 3 = n + 2 + 1" { arith }
  have inc4 "n + 4 = n + 3 + 1" { arith }
  have inc5 "n + 5 = n + 4 + 1" { arith }
  have inc6 "n + 6 = n + 5 + 1" { arith }
  have inc7 "n + 7 = n + 6 + 1" { arith }
  have inc8 "n + 8 = n + 7 + 1" { arith }
  rewrite [off1, off2, off3, off4, off5, off6, off7]
  rewrite [inc8]; apply bulk_prefix_at_1 { rewrite [inc7]; apply bulk_prefix_at_1 { rewrite [inc6]; apply bulk_prefix_at_1 { rewrite [inc5]; apply bulk_prefix_at_1 { rewrite [inc4]; apply bulk_prefix_at_1 { rewrite [inc3]; apply bulk_prefix_at_1 { rewrite [inc2]; apply bulk_prefix_at_1 { apply bulk_prefix_at_1 >> assumption } { assumption } } { assumption } } { assumption } } { assumption } } { assumption } } { assumption } } { assumption }
qed
