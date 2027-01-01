define feeds test (admit:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> num -> (num -> num) -> bool)
    (first:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (output:(num -> num) -> (num -> num) -> num -> (num -> num) -> bool)
    (second:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (mapped:(num -> num) -> (num -> num) -> num -> (num -> num) -> bool) =
  !R W r h. admit R W r h ==>
    r 1 < WORD /\ (!x. first R W (UPDATE r 30 x) h) /\
    (!x k m. output (UPDATE r 30 x) h k m ==>
      k <= r 1 /\ ready_prefix R W (r 0) k m test /\
      (!u. u 0 = r 0 ==> u 1 = k ==> second R W u m /\
        (!v t. mapped u m v t ==> v = k /\ effect r h v t)));


define prefix_copy p n (h:num -> num) (test:num -> bool) rank k (m:num -> num) =
  pack_rank rank (\i. test (h (p + i))) n /\ k = rank n /\
  (!i. 0 <= i ==> i < n ==> test (h (p + i)) ==> m (p + rank i) = h (p + i));

theorem prefix_domain: !p n h test rank k m.
  ordinary p n h ==> prefix_copy p n h test rank k m ==>
  k <= n /\ ordinary p k m /\ (!j. j < k ==> test (m (p + j)))
proof
  intro; unfold_at h2 [prefix_copy_def]
  have shorter "k <= n"
  { rewrite [h3]; apply pack_limit "rank" "\i. test (h (p + i))" "n" >> { assumption | arith } }
  unfold_at h1 [ordinary_def]
  have each "!j. j < k ==> m (p + j) < 256 /\ test (m (p + j))"
  { intro; have found "?i. i < n /\ test (h (p + i)) /\ rank i = j"
    { apply pack_cover "n" "rank" "\i. test (h (p + i))" "n" >> { assumption | arith } }
    cases found
    have value "m (p + rank i) = h (p + i)" { apply h4 >> { assumption | arith } }
    simp_at value [h9]
    rewrite [h10]; split { apply h5; assumption } { assumption } }
  split { assumption }
  unfold [ordinary_def]; conjs
  { arith }
  { intro; use each "i"; assumption }
  { intro; use each "j"; assumption }
qed

theorem prefix_map: !p n h test rank k m op t.
  prefix_copy p n h test rank k m ==>
  (!j. k <= j ==> j < n ==> m (p + j) = h (p + j)) ==>
  framed (byte_in p n) h m ==>
  framed (byte_in p k) m t ==>
  (!j. j < k ==> t (p + j) = op (m (p + j))) ==>
  (!i. i < n ==> test (h (p + i)) ==> t (p + rank i) = op (h (p + i))) /\
  (!j. k <= j ==> j < n ==> t (p + j) = h (p + j)) /\
  framed (byte_in p n) h t
proof
  intro; unfold_at h1 [prefix_copy_def]
  have shorter "k <= n"
  { rewrite [h6]; apply pack_limit "rank" "\i. test (h (p + i))" "n" >> { assumption | arith } }
  unfold_at h4 [framed_def, byte_in_def]
  conjs
  { intro
    have inside "rank i < rank n"
    { apply pack_strict "rank" "\i. test (h (p + i))" "n" "i" "n" >> { assumption | arith } }
    have map "t (p + rank i) = op (m (p + rank i))" { apply h5; arith }
    have chosen "m (p + rank i) = h (p + i)" { apply h7 >> { assumption | arith } }
    rewrite [map, chosen] }
  { intro; have past "t (p + j) = m (p + j)" { apply h4; arith }
    rewrite [past]; apply h2 >> assumption }
  { unfold_at h3 [framed_def, byte_in_def]; unfold [framed_def, byte_in_def]; intro
    have past "t x = m x" { apply h4; intro; apply h8 >> arith }
    rewrite [past]; apply h3; assumption }
qed

theorem prefix_permits: !R p n k. permits R p n ==> k <= n ==> permits R p k
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def]; intro; apply h1; arith
qed


theorem pass_updates: !rank op test admit effect first output second mapped.
  (!R W r h. admit R W r h ==>
    ordinary (r 0) (r 1) h /\ r 1 < 9223372036854775808 /\
    permits R (r 0) (r 1) /\ permits W (r 0) (r 1) /\
    (!x. first R W (UPDATE r 30 x) h)) ==>
  (!r h k m. output r h k m ==>
    prefix_copy (r 0) (r 1) h test (\i. rank i h (r 0) (r 1)) k m /\
    (!j. k <= j ==> j < r 1 ==> m (r 0 + j) = h (r 0 + j)) /\
    framed (byte_in (r 0) (r 1)) h m) ==>
  (!R W u m. ordinary (u 0) (u 1) m ==> u 1 < 9223372036854775808 ==>
    permits R (u 0) (u 1) ==> permits W (u 0) (u 1) ==>
    (!j. j < u 1 ==> test (m (u 0 + j))) ==> second R W u m) ==>
  (!u m v t. mapped u m v t ==>
    v = u 1 /\ (!j. 0 <= j ==> j < u 1 ==> t (u 0 + j) = op (m (u 0 + j))) /\
    framed (byte_in (u 0) (u 1)) m t) ==>
  (!r h v t. v <= 18446744073709551615 ==> v = rank (r 1) h (r 0) (r 1) ==>
    (!i. i < r 1 ==> test (h (r 0 + i)) ==> t (r 0 + rank i h (r 0) (r 1)) = op (h (r 0 + i))) ==>
    (!j. v <= j ==> j < r 1 ==> t (r 0 + j) = h (r 0 + j)) ==>
    framed (byte_in (r 0) (r 1)) h t ==> effect r h v t) ==>
  feeds test admit effect first output second mapped
proof
  intro; unfold [feeds_def]; intro
  use h1 "R" "W" "r" "h"
  conjs
  { unfold [WORD_def]; arith }
  { assumption }
  intro; use h2 "UPDATE r 30 x" "h" "k" "m"
  simp_at h13 [UPDATE_def]; simp_at h14 [UPDATE_def]; simp_at h15 [UPDATE_def]
  use prefix_domain "r 0" "r 1" "h" "test" "\i. rank i h (r 0) (r 1)" "k" "m"
  split { assumption }
  split
  { unfold [ready_prefix_def]
    conjs >> { assumption | { apply prefix_permits "R" "r 0" "r 1" "k" >> assumption } |
      { apply prefix_permits "W" "r 0" "r 1" "k" >> assumption } } }
  intro; split
  { apply h3 >> { { rewrite [h19, h20]; assumption } | arith |
      { rewrite [h19, h20]; apply prefix_permits "R" "r 0" "r 1" "k" >> assumption } |
      { rewrite [h19, h20]; apply prefix_permits "W" "r 0" "r 1" "k" >> assumption } } }
  intro; use h4 "u" "m" "v" "t"
  simp_at h22 [h19, h20]; simp_at h23 [h19, h20]; simp_at h24 [h19, h20]
  have take "!j. j < k ==> t (r 0 + j) = op (m (r 0 + j))" { intro; apply h23 >> arith }
  use prefix_map "r 0" "r 1" "h" "test" "\i. rank i h (r 0) (r 1)" "k" "m" "op" "t"
  unfold_at h13 [prefix_copy_def]
  split { assumption }
  rewrite [h22]; apply h5 >> { assumption | arith }
qed
