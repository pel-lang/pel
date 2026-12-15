theorem bulk_suffix_at_1: !(P:num -> num -> bool) (h:num -> num) top b a n v0.
  (!j. n + 1 <= j /\ j < top ==> P j (h (b + (a + j)))) ==>
  P n v0 ==>
  !j. n <= j /\ j < top ==> P j (UPDATE h (b + (a + n)) v0 (b + (a + j)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have block "!j. n <= j /\ j < n + 1 ==> P j (UPDATE h (b + (a + n)) v0 (b + (a + j)))" {
    apply bulk_prefix_at_1 "P" >> { assumption | { intro; arith } } }
  intro
  cases "j < n + 1"
  { apply block >> assumption }
  { have same "UPDATE h (b + (a + n)) v0 (b + (a + j)) = h (b + (a + j))" {
      repeat { apply bulk_away { intro; arith } }; simp }
    rewrite [same]; apply h1 >> arith }
qed

theorem bulk_suffix_at_8: !(P:num -> num -> bool) (h:num -> num) top b a n v0 v1 v2 v3 v4 v5 v6 v7.
  (!j. n + 8 <= j /\ j < top ==> P j (h (b + (a + j)))) ==>
  P n v0 ==> P (n + 1) v1 ==> P (n + 2) v2 ==> P (n + 3) v3 ==> P (n + 4) v4 ==> P (n + 5) v5 ==> P (n + 6) v6 ==> P (n + 7) v7 ==>
  !j. n <= j /\ j < top ==> P j (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (b + (a + n)) v0) (b + (a + n) + 1) v1) (b + (a + n) + 2) v2) (b + (a + n) + 3) v3) (b + (a + n) + 4) v4) (b + (a + n) + 5) v5) (b + (a + n) + 6) v6) (b + (a + n) + 7) v7 (b + (a + j)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have block "!j. n <= j /\ j < n + 8 ==> P j (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (b + (a + n)) v0) (b + (a + n) + 1) v1) (b + (a + n) + 2) v2) (b + (a + n) + 3) v3) (b + (a + n) + 4) v4) (b + (a + n) + 5) v5) (b + (a + n) + 6) v6) (b + (a + n) + 7) v7 (b + (a + j)))" {
    apply bulk_prefix_at_8 "P" >> { assumption | { intro; arith } } }
  intro
  cases "j < n + 8"
  { apply block >> assumption }
  { have same "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h (b + (a + n)) v0) (b + (a + n) + 1) v1) (b + (a + n) + 2) v2) (b + (a + n) + 3) v3) (b + (a + n) + 4) v4) (b + (a + n) + 5) v5) (b + (a + n) + 6) v6) (b + (a + n) + 7) v7 (b + (a + j)) = h (b + (a + j))" {
      repeat { apply bulk_away { intro; arith } }; simp }
    rewrite [same]; apply h1 >> arith }
qed
