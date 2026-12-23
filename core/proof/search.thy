define first_hit (h:num -> num) p n x i =
  i <= n /\ (i < n ==> h (p + i) = x) /\ (!j. j < i ==> ~(h (p + j) = x));

theorem first_hit_exists: !n h p x. ?i. first_hit h p n x i
proof
  apply num_induct
  { intro; exists "0"; unfold [first_hit_def]; conjs >> { intro; { arith | absurd | simp } } }
  { intro
    have before "?i. first_hit h p n x i" { apply h1 }
    cases before
    unfold_at h2 [first_hit_def]
    cases "i < n"
    { exists "i"; unfold [first_hit_def]; conjs >> { assumption | arith | { intro; apply h3; arith } } }
    have edge "i = n" { arith }
    cases "h (p + n) = x"
    { exists "n"; unfold [first_hit_def]; conjs >> { arith | { intro; assumption } | { intro1; intro1; apply h4; arith } } }
    exists "SUC n"; unfold [first_hit_def]; conjs
    { arith }
    { intro; { arith | absurd } }
    { intro1; intro1; cases "j = n" { simp } { apply h4; arith } } }
qed

theorem first_hit_unique: !h p n x i k.
  first_hit h p n x i ==> first_hit h p n x k ==> i = k
proof
  intro; unfold_at h1 [first_hit_def]; unfold_at h2 [first_hit_def]
  cases "i < k"
  { have hit "h (p + i) = x" { apply h3; arith }
    have missing "~(h (p + i) = x)" { apply h6; arith }
    absurd }
  cases "k < i"
  { have hit "h (p + k) = x" { apply h5; arith }
    have missing "~(h (p + k) = x)" { apply h4; arith }
    absurd }
  arith
qed

theorem chosen_hit: !h p n x.
  first_hit h p n x (@i. i <= n /\ (i < n ==> h (p + i) = x) /\ (!j. j < i ==> ~(h (p + j) = x)))
proof
  intro
  have exists_hit "?i. first_hit h p n x i" { apply first_hit_exists }
  cases exists_hit
  unfold_at h1 [first_hit_def]
  unfold [first_hit_def]
  use select_ax "\k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x))" "i"
  { conjs >> assumption }
  conjs >> assumption
qed

theorem find_exact: !(h:num -> num) p n x i.
  i <= n ==> (i < n ==> h (p + i) = x) ==> (!j. j < i ==> ~(h (p + j) = x)) ==>
  (@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x))) = i
proof
  intro; apply first_hit_unique "h" "p" "n" "x" { apply chosen_hit }
  unfold [first_hit_def]; conjs >> assumption
qed

theorem find_same: !(h:num -> num) p n x i.
  i <= n ==> (i < n ==> h (p + i) = x) ==> (!j. 0 <= j ==> j < i ==> ~(h (p + j) = x)) ==>
  i = (@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x)))
proof
  intro
  have before "!j. j < i ==> ~(h (p + j) = x)" { intro1; intro1; apply h3 >> arith }
  have found "(@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x))) = i" { apply find_exact >> assumption }
  rewrite [found]
qed

theorem find_from_start: !(h:num -> num) p s n x i.
  s <= i ==> i <= n ==> (i < n ==> h (p + i) = x) ==>
  (!j. s <= j ==> j < i ==> ~(h (p + j) = x)) ==>
  (@k. k <= DIFF n s /\ (k < DIFF n s ==> h (p + s + k) = x) /\ (!j. j < k ==> ~(h (p + s + j) = x))) = DIFF i s
proof
  intro
  have whole "n = s + DIFF n s" { apply diff_spec; arith }
  have part "i = s + DIFF i s" { apply diff_spec; assumption }
  apply find_exact
  { arith }
  { intro
    have place "p + s + DIFF i s = p + i" { arith }
    rewrite [place]; apply h3; arith }
  intro1; intro1
  have place "p + s + j = p + (s + j)" { arith }
  rewrite [place]; apply h4 >> arith
qed

theorem find_bounded: !(h:num -> num) p n x.
  (@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x))) <= n
proof intro; note bound chosen_hit "h" "p" "n" "x"; unfold_at bound [first_hit_def]; assumption qed

theorem find_nonbyte: !(h:num -> num) p n x.
  ordinary p n h ==> 256 <= x ==> n = (@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x)))
proof
  intro
  have miss "(@k. k <= n /\ (k < n ==> h (p + k) = x) /\ (!j. j < k ==> ~(h (p + j) = x))) = n"
  { apply find_exact
    { arith }
    { intro; arith }
    { intro1; intro1; have byte "h (p + j) < 256" { apply typed_at "p" "n" "h" "j" >> assumption }
      arith } }
  arith
qed

theorem before_hit: !(h:num -> num) p x i k.
  (!j. j < i ==> ~(h (p + j) = x)) ==> h (p + k) = x ==> i <= k
proof
  intro; cases "k < i" { have miss "~(h (p + k) = x)" { apply h1; arith }; absurd }
  arith
qed

theorem retained_memory: !seed edge inv h.
  (!i a m. seed i a m ==> m = h) ==>
  (!i a m k b n. entails (edge i a m k b n) (n = m)) ==>
  !i a m. tracked seed edge inv i a m ==> m = h
proof
  intro; unfold_at h3 [tracked_def, visited_def]
  apply h3 "\k u w. w = h"
  { intro; apply h1 "k" "u" >> assumption }
  { intro; unfold_at h2 [entails_def]
    have same "n = h'" { apply h2 "k" "u" "h'" "j" "b" "n" >> assumption }
    simp }
qed
