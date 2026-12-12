define public_slot h i = sq_at h (2 + i);
define public_epoch h i = sq_at h (513 + i);
define public_free h j = sq_at h (1024 + j) + 1;
define public_value h i = sq_at h (1278 + public_slot h i);
define public_active h i = ~(public_slot h i = 0);
define public_open h j = sq_at h 0 <= j /\ 1279 + j < sq_len h;

theorem pool_count_exists: ?c. (!h. c 0 h = 0) /\
  (!n h. c (SUC n) h = c n h + (if public_active h n then 1 else 0))
proof
  use num_rec "\(h:seq). 0" "\(g:seq -> num) (n:num) h. g h + (if public_active h n then 1 else 0)"
  exists "g"; split >> intro >> simp
qed

specify pool_count_rule pool_count pool_count_exists;

define public_capacity h = 1279 <= sq_len h /\ sq_len h <= 1534 /\
  1279 + sq_at h 0 <= sq_len h /\ sq_at h 1 <= sq_at h 0;

define public_owners h = (!i. i < 511 ==>
  1279 + public_slot h i <= sq_len h /\ public_epoch h i <= 255 /\
  (public_active h i ==> 0 < public_epoch h i)) /\
  (!i k. i < 511 /\ k < 511 /\ public_active h i /\ public_slot h i = public_slot h k ==> i = k);

define public_unused h =
  (!j. public_open h j ==> 1279 + public_free h j <= sq_len h) /\
  (!j k. public_open h j /\ public_open h k /\ public_free h j = public_free h k ==> j = k) /\
  (!i j. i < 511 /\ public_open h j ==> ~(public_slot h i = public_free h j));

define public_vector h = !j. j < 255 ==> (public_active h (256 + j) <=> j < sq_at h 1);

define public_pool h = public_capacity h /\ pool_count 511 h = sq_at h 0 /\
  public_owners h /\ public_unused h /\ public_vector h;

define public_handle h i g = public_active h i /\ public_epoch h i = g;

define public_preserved h t k = !i. i < 511 /\ ~(i = k) ==>
  public_slot t i = public_slot h i /\ public_epoch t i = public_epoch h i /\
  (public_active h i ==> public_value t i = public_value h i);

theorem pool_dir: !q. spec_directory q = 2 + spec_owner q
proof intro; unfold [spec_directory_def, spec_owner_def]; arith qed

theorem pool_ep: !q. spec_epoch q = 513 + spec_owner q
proof intro; unfold [spec_epoch_def, spec_owner_def]; arith qed

theorem pool_valid: !q h. spec_valid q h <=> public_handle h (spec_owner q) (sq_at q 2)
proof intro; simp [spec_valid_def, public_handle_def, public_active_def, public_slot_def, public_epoch_def, pool_dir, pool_ep] qed

theorem pool_zero: !n h. (!i. i < n ==> ~public_active h i) ==> pool_count n h = 0
proof
  apply num_induct
  { intro; simp [pool_count_rule] }
  { intro
    have a "~public_active h n" { apply h2; rewrite [sq_suc_plus]; arith }
    have b "pool_count n h = 0" { apply h1; intro1; intro1; apply h2; rewrite [sq_suc_plus]; arith }
    simp [pool_count_rule, a, b] }
qed

theorem pool_stable: !n h t. (!i. i < n ==> (public_active h i <=> public_active t i)) ==>
  pool_count n t = pool_count n h
proof
  apply num_induct
  { intro; simp [pool_count_rule] }
  { intro
    have a "public_active h n <=> public_active t n" { apply h2; rewrite [sq_suc_plus]; arith }
    have b "pool_count n t = pool_count n h" { apply h1; intro1; intro1; apply h2; rewrite [sq_suc_plus]; arith }
    simp [pool_count_rule, a, b] }
qed

theorem pool_count_up: !n h t k.
  k < n /\ ~public_active h k /\ public_active t k /\
  (!i. i < n /\ ~(i = k) ==> (public_active h i <=> public_active t i)) ==>
  pool_count n t = pool_count n h + 1
proof
  apply num_induct
  { intro; arith }
  { intro
    have lt "k < SUC n" { assumption }; unfold_at lt [sq_suc_plus]
    have a "~public_active h k" { assumption }
    have b "public_active t k" { assumption }
    have c "!i. i < SUC n /\ ~(i = k) ==> (public_active h i <=> public_active t i)" { assumption }
    cases "n = k"
    { have d "n = k" { assumption }
      have e "pool_count n t = pool_count n h" { apply pool_stable; intro; apply c >> { { rewrite [sq_suc_plus]; arith } | arith } }
      rewrite [pool_count_rule]; rewrite [e]; rewrite [d]; simp [a, b] }
    { have d "public_active h n <=> public_active t n" { apply c >> { { rewrite [sq_suc_plus]; arith } | arith } }
      have e "pool_count n t = pool_count n h + 1" { apply h1 "h" "t" "k" >> { assumption | arith | { intro; apply c >> { { rewrite [sq_suc_plus]; arith } | arith } } } }
      rewrite [pool_count_rule]; rewrite [d, e]; arith } }
qed

define public_request q n =
  sq_len q = n /\ sq_at q 0 < 256 /\ sq_at q 1 <= 1 /\ spec_owner q < 511;

theorem pool_ready: !h. public_pool h ==> spec_room h
proof unfold [public_pool_def, public_capacity_def, spec_room_def]; intro; conjs >> assumption qed

theorem pool_bounds: !h i. public_pool h /\ i < 511 ==>
  1279 + public_slot h i <= sq_len h /\ public_epoch h i <= 255 /\
  (public_active h i ==> 0 < public_epoch h i)
proof
  unfold [public_pool_def, public_owners_def]; intro
  apply h3; assumption
qed

theorem pool_request: !q h n. public_pool h /\ public_request q n ==>
  sq_len q = n /\ sq_at q 1 <= 1 /\ spec_owner q < 511 /\
  spec_room h /\ 1279 + sq_at h (spec_directory q) <= sq_len h
proof
  unfold [public_request_def]; intro
  have a "1279 + public_slot h (spec_owner q) <= sq_len h /\ public_epoch h (spec_owner q) <= 255 /\ (public_active h (spec_owner q) ==> 0 < public_epoch h (spec_owner q))" { apply pool_bounds >> assumption }
  unfold_at a [public_slot_def]; rewrite [pool_dir]
  conjs >> { assumption | { apply pool_ready; assumption } }
qed

theorem pool_distinct: !h i j. public_pool h /\ i < 511 /\ j < 511 /\
  public_active h i /\ ~(i = j) ==> ~(public_slot h i = public_slot h j)
proof
  unfold [public_pool_def, public_owners_def]; intro
  have same "i = j" { apply h4 >> assumption }
  arith
qed

theorem pool_slot: !h i. public_pool h /\ i < 511 ==> 1279 + public_slot h i <= sq_len h
proof
  intro; use pool_bounds "h" "i"; assumption
qed

theorem pool_old: !s j v i. ~(i = j) ==> sq_at (sq_put s j v) i = sq_at s i
proof intro; rewrite [sq_at_put_if]; simp [h1] qed

theorem pool_new: !s j v. j < sq_len s ==> sq_at (sq_put s j v) j = v
proof intro; rewrite [sq_at_put_if]; simp [h1] qed

theorem pool_data: !h k x. public_pool h /\ k < 511 /\ public_active h k ==>
  1279 <= 1278 + public_slot h k /\ 1278 + public_slot h k < sq_len h /\
  public_value (sq_put h (1278 + public_slot h k) x) k = x
proof
  intro
  have a "1279 + public_slot h k <= sq_len h" { apply pool_slot >> assumption }
  unfold_at h3 [public_active_def]
  have e "public_slot (sq_put h (1278 + public_slot h k) x) k = public_slot h k"
    { unfold [public_slot_def]; apply pool_old; arith }
  conjs >> { arith | { unfold [public_value_def]; rewrite [e]; apply pool_new; arith } }
qed

theorem pool_write: !h k t x.
  public_pool h /\ k < 511 /\ public_active h k /\
  t = sq_put h (1278 + public_slot h k) x ==>
  public_pool t /\ public_value t k = x /\ public_preserved h t k /\
  (!i. i < 511 ==> public_slot t i = public_slot h i /\ public_epoch t i = public_epoch h i)
proof
  intro
  use pool_data "h" "k" "x"
  have lo "1279 <= 1278 + public_slot h k" { assumption }
  have len "sq_len t = sq_len h" { simp [h4, sq_len_put] }
  have low "!i. i < 1279 ==> sq_at t i = sq_at h i"
    { intro; rewrite [h4]; apply pool_old; arith }
  have u "sq_at t 0 = sq_at h 0" { apply low; arith }
  have v "sq_at t 1 = sq_at h 1" { apply low; arith }
  have a "!i. i < 511 ==> public_slot t i = public_slot h i"
    { intro; unfold [public_slot_def]; apply low; arith }
  have b "!i. i < 511 ==> public_epoch t i = public_epoch h i"
    { intro; unfold [public_epoch_def]; apply low; arith }
  have c "!i. i < 511 ==> (public_active t i <=> public_active h i)"
    { intro; have e "public_slot t i = public_slot h i" { apply a; assumption }; unfold [public_active_def]; rewrite [e] }
  have n "pool_count 511 t = pool_count 511 h"
    { apply pool_stable; intro; have e "public_active t i <=> public_active h i" { apply c; assumption }; rewrite [e] }
  have info "public_pool h" { assumption }
  unfold_at info [public_pool_def, public_owners_def, public_unused_def, public_vector_def]
  have cap "public_capacity h" { assumption }
  have d "!j. public_open t j <=> public_open h j" { intro; unfold [public_open_def]; rewrite [u,len] }
  have f "!j. public_open t j ==> public_free t j = public_free h j"
    { intro; have o "public_open t j" { assumption }
      unfold_at o [public_open_def]; unfold_at cap [public_capacity_def]
      have e "sq_at t (1024 + j) = sq_at h (1024 + j)" { apply low; arith }
      unfold [public_free_def]; rewrite [e] }
  conjs
  { unfold [public_pool_def, public_owners_def, public_unused_def, public_vector_def]; conjs
    { unfold [public_capacity_def]; rewrite [len,u,v]; unfold_at cap [public_capacity_def]; conjs >> assumption }
    { rewrite [n, u]; assumption }
    { intro; have e "public_slot t i = public_slot h i" { apply a; assumption }
      have g "public_epoch t i = public_epoch h i" { apply b; assumption }
      have p "public_active t i <=> public_active h i" { apply c; assumption }
      rewrite [e, g, p, len]; apply pool_bounds >> assumption }
    { intro; have e "public_slot t i = public_slot h i" { apply a; assumption }
      have g "public_slot t k' = public_slot h k'" { apply a; assumption }
      have p "public_active t i <=> public_active h i" { apply c; assumption }
      have eq "public_slot t i = public_slot t k'" { assumption }; unfold_at eq [e,g]
      have live "public_active t i" { assumption }; unfold_at live [p]
      apply h11 >> assumption }
    { intro; have e "public_free t j = public_free h j" { apply f; assumption }
      have o "public_open t j" { assumption }; unfold_at o [d]
      rewrite [e, len]; apply h12; assumption }
    { intro; have e "public_free t j = public_free h j" { apply f; assumption }
      have g "public_free t k' = public_free h k'" { apply f; assumption }
      have eq "public_free t j = public_free t k'" { assumption }; unfold_at eq [e,g]
      have o "public_open t j" { assumption }; unfold_at o [d]
      have l "public_open t k'" { assumption }; unfold_at l [d]
      apply h13 >> assumption }
    { intro; have e "public_slot t i = public_slot h i" { apply a; assumption }
      have g "public_free t j = public_free h j" { apply f; assumption }
      have eq "public_slot t i = public_free t j" { assumption }; unfold_at eq [e,g]
      have o "public_open t j" { assumption }; unfold_at o [d]; apply h14 "i" "j" >> assumption }
    { intro; have p "public_active t (256 + j) <=> public_active h (256 + j)" { apply c; arith }
      rewrite [p,v]; apply h15; assumption } }
  { rewrite [h4]; assumption }
  { unfold [public_preserved_def]; intro; conjs
    { apply a; assumption }
    { apply b; assumption }
    { intro; have e "public_slot t i = public_slot h i" { apply a; assumption }
      have apart "~(public_slot h i = public_slot h k)" { apply pool_distinct >> assumption }
      unfold [public_value_def]; rewrite [e]; rewrite [h4]; apply pool_old; arith } }
  { intro; split { apply a; assumption } { apply b; assumption } }
qed

define public_pair h t k d =
  k < 511 /\ d <= 1 /\
  (d = 0 ==> k < 256) /\ (d = 1 ==> k = 256 + sq_at h 1) /\
  sq_len t = sq_len h /\ sq_at t 0 = sq_at h 0 + 1 /\ sq_at t 1 = sq_at h 1 + d /\
  public_slot h k = 0 /\ public_slot t k = public_free h (sq_at h 0) /\
  (!i. i < 511 /\ ~(i = k) ==> public_slot t i = public_slot h i) /\
  (!i. i < 511 ==> public_epoch t i = public_epoch h i \/ (i = k /\ public_epoch t i = public_epoch h i + 1)) /\
  (!j. public_open t j ==> public_free t j = public_free h j);

theorem pool_count_add: !h t k d. public_pair h t k d ==>
  pool_count 511 t = pool_count 511 h + 1
proof
  unfold [public_pair_def]; intro
  apply pool_count_up "511" "h" "t" "k"
  { assumption }
  { unfold [public_active_def]; simp [h8] }
  { unfold [public_active_def]; rewrite [h9]; unfold [public_free_def]; arith }
  { intro; have e "public_slot t i = public_slot h i" { apply h10 >> assumption }
    unfold [public_active_def]; rewrite [e] }
qed

theorem pool_vector_up: !h t k d. public_pair h t k d /\ public_vector h ==> public_vector t
proof
  unfold [public_pair_def, public_vector_def, public_active_def]; intro
  cases "256 + j = k"
  { have e "256 + j = k" { assumption }; rewrite [e]; rewrite [h9]; unfold [public_free_def]
    have one "d = 1" { cases "d = 0" { use h3; arith } { arith } }
    use h4; split >> { intro; arith } }
  { have e "public_slot t (256 + j) = public_slot h (256 + j)" { apply h10 >> arith }
    have a "~(public_slot h (256 + j) = 0) <=> j < sq_at h 1" { apply h13; assumption }
    rewrite [e]; rewrite [a]
    cases "d = 1" { use h4; split >> { intro; arith } } { split >> { intro; arith } } }
qed

theorem pool_vector_down: !h t k d. public_pair h t k d /\ public_vector t ==> public_vector h
proof
  unfold [public_pair_def, public_vector_def, public_active_def]; intro
  cases "256 + j = k"
  { have e "256 + j = k" { assumption }; rewrite [e]; rewrite [h8]
    have one "d = 1" { cases "d = 0" { use h3; arith } { arith } }
    use h4; split >> { intro; arith } }
  { have e "public_slot t (256 + j) = public_slot h (256 + j)" { apply h10 >> arith }
    have a "~(public_slot t (256 + j) = 0) <=> j < sq_at t 1" { apply h13; assumption }
    unfold_at a [e]; rewrite [h16]
    cases "d = 1" { use h4; split >> { intro; arith } } { split >> { intro; arith } } }
qed

theorem pool_up: !h t k d. public_pair h t k d /\ public_pool h /\
  1279 + sq_at h 0 < sq_len h /\ 0 < public_epoch t k /\ public_epoch t k <= 255 ==>
  public_pool t
proof
  intro
  have count "pool_count 511 t = pool_count 511 h + 1" { apply pool_count_add "h" "t" "k" "d"; assumption }
  have vec "public_vector t" { apply pool_vector_up "h" "t" "k" "d" { assumption } { unfold_at h2 [public_pool_def]; assumption } }
  unfold_at h1 [public_pair_def]
  unfold_at h2 [public_pool_def, public_owners_def, public_unused_def]
  have current "public_open h (sq_at h 0)" { unfold [public_open_def]; split >> arith }
  have keep "!j. public_open t j ==> public_open h j"
    { unfold [public_open_def]; intro; split >> arith }
  have used "1279 + public_free h (sq_at h 0) <= sq_len h" { apply h20; assumption }
  have no "!i. i < 511 ==> ~(public_slot h i = public_free h (sq_at h 0))" { intro1; intro1; apply h22 >> assumption }
  unfold [public_pool_def, public_owners_def, public_unused_def]; conjs
  { unfold_at h2 [public_capacity_def]; unfold [public_capacity_def]; conjs >> arith }
  { arith }
  { intro; cases "i = k"
    { have e "i = k" { assumption }
      rewrite [e]; rewrite [h13]; conjs >> { arith | { intro; assumption } } }
    { have e "public_slot t i = public_slot h i" { apply h14 >> assumption }
      have g "public_epoch t i = public_epoch h i" { use h15 "i"; cases h26 >> { assumption | arith } }
      have act "public_active t i <=> public_active h i" { unfold [public_active_def]; rewrite [e] }
      rewrite [e,g,act,h9]; apply h18; assumption } }
  { intro; cases "i = k"
    { cases "k' = k" { arith }
      { have a "public_slot t k' = public_slot h k'" { apply h14 >> assumption }
        have e "i = k" { assumption }
        have b "public_slot t i = public_free h (sq_at h 0)" { rewrite [e]; assumption }
        have n "~(public_slot h k' = public_free h (sq_at h 0))" { apply no; assumption }
        arith } }
    { have a "public_slot t i = public_slot h i" { apply h14 >> assumption }
      cases "k' = k"
      { have e "k' = k" { assumption }
        have b "public_slot t k' = public_free h (sq_at h 0)" { rewrite [e]; assumption }
        have n "~(public_slot h i = public_free h (sq_at h 0))" { apply no; assumption }; arith }
      { have b "public_slot t k' = public_slot h k'" { apply h14 >> assumption }
        apply h19 >> { assumption | arith | { unfold [public_active_def]; have l "public_active t i" { assumption }; unfold_at l [public_active_def]; arith } } } } }
  { intro; have e "public_free t j = public_free h j" { apply h16; assumption }
    rewrite [e,h9]; apply h20; apply keep; assumption }
  { intro; have a "public_free t j = public_free h j" { apply h16; assumption }
    have b "public_free t k' = public_free h k'" { apply h16; assumption }
    apply h21 >> { { apply keep; assumption } | arith } }
  { intro; have a "public_free t j = public_free h j" { apply h16; assumption }
    have b "public_open h j" { apply keep; assumption }
    cases "i = k"
    { have e "i = k" { assumption }
      have c "public_slot t i = public_free h (sq_at h 0)" { rewrite [e]; assumption }
      have eq "sq_at h 0 = j" { apply h21 >> { assumption | arith } }
      have l "public_open t j" { assumption }; unfold_at l [public_open_def]; arith }
    { have e "public_slot t i = public_slot h i" { apply h14 >> assumption }
      apply h22 "i" "j" >> { assumption | arith } } }
  { assumption }
qed

theorem pool_vector_size: !n h. public_vector h /\ n <= 255 /\ n <= sq_at h 1 ==>
  n <= pool_count (256 + n) h
proof
  apply num_induct
  { intro; arith }
  { intro
    have a "SUC n <= 255" { assumption }; unfold_at a [sq_suc_plus]
    have b "SUC n <= sq_at h 1" { assumption }; unfold_at b [sq_suc_plus]
    have c "n <= pool_count (256 + n) h" { apply h1 >> { assumption | arith } }
    unfold_at h2 [public_vector_def]
    have e "public_active h (256 + n) <=> n < sq_at h 1" { apply h2; arith }
    have eq "256 + SUC n = SUC (256 + n)" { rewrite [sq_suc_plus]; arith }
    have live "public_active h (256 + n)" { rewrite [e]; arith }
    rewrite [eq]; rewrite [pool_count_rule]; rewrite [live]; simp [sq_suc_plus]; arith }
qed

theorem pool_more: !n k h. k <= n ==> pool_count k h <= pool_count n h
proof
  apply num_induct
  { intro; have a "k = 0" { arith }; rewrite [a]; arith }
  { intro; cases "k = SUC n"
    { have a "k = SUC n" { assumption }; rewrite [a]; arith }
    { have a "k <= SUC n" { assumption }; unfold_at a [sq_suc_plus]
      have b "~(k = SUC n)" { assumption }; unfold_at b [sq_suc_plus]
      have c "pool_count k h <= pool_count n h" { apply h1; arith }
      rewrite [pool_count_rule]; arith } }
qed

theorem pool_size: !h. public_vector h /\ sq_at h 1 <= 255 /\ pool_count 511 h = sq_at h 0 ==>
  sq_at h 1 <= sq_at h 0
proof
  intro
  have a "sq_at h 1 <= pool_count (256 + sq_at h 1) h" { apply pool_vector_size >> { assumption | arith } }
  have b "pool_count (256 + sq_at h 1) h <= pool_count 511 h" { apply pool_more; arith }
  arith
qed

theorem pool_down: !h t k d. public_pair h t k d /\ public_pool t ==> public_pool h
proof
  intro
  have count "pool_count 511 t = pool_count 511 h + 1" { apply pool_count_add "h" "t" "k" "d"; assumption }
  have vec "public_vector h" { apply pool_vector_down "h" "t" "k" "d" { assumption } { unfold_at h2 [public_pool_def]; assumption } }
  unfold_at h1 [public_pair_def]
  unfold_at h2 [public_pool_def, public_owners_def, public_unused_def]
  have cap "public_capacity t" { assumption }; unfold_at cap [public_capacity_def]
  have balance "pool_count 511 h = sq_at h 0" { arith }
  have len "sq_at h 1 <= sq_at h 0" { apply pool_size >> { assumption | arith } }
  have other "!i. i < 511 /\ ~(i = k) ==> public_epoch t i = public_epoch h i"
    { intro; use h12 "i"; cases h27 >> { assumption | arith } }
  have rest "!j. public_open h j /\ ~(j = sq_at h 0) ==> public_open t j"
    { unfold [public_open_def]; intro; split >> arith }
  have pair "!j. public_open t j ==> ~(public_free t j = public_slot t k)"
    { intro; apply h19 "k" "j" >> { assumption | arith } }
  have first "1279 + public_slot t k <= sq_len t" { use h15 "k"; assumption }
  have one "public_active t k" { unfold [public_active_def]; rewrite [h10]; unfold [public_free_def]; arith }
  unfold [public_pool_def, public_owners_def, public_unused_def]; conjs
  { unfold [public_capacity_def]; conjs >> arith }
  { assumption }
  { intro; cases "i = k"
    { have e "i = k" { assumption }; rewrite [e]
      have limit "public_epoch t k <= 255" { use h15 "k"; assumption }
      have gen "public_epoch h k <= 255" { use h12 "k"; cases h27 >> arith }
      unfold [public_active_def]; rewrite [h9]; conjs >> { arith | { intro; arith } } }
    { have e "public_slot t i = public_slot h i" { apply h11 >> assumption }
      have g "public_epoch t i = public_epoch h i" { apply other >> assumption }
      have ok "1279 + public_slot t i <= sq_len t /\ public_epoch t i <= 255 /\ (public_active t i ==> 0 < public_epoch t i)" { apply h15; assumption }
      unfold [public_active_def]; unfold_at ok [public_active_def, e, g, h6]; conjs >> assumption } }
  { intro; have hi "public_active h i" { assumption }; unfold_at hi [public_active_def]
    have neq "~(i = k)" { intro; have e "i = k" { assumption }; have z "public_slot h i = 0" { rewrite [e]; assumption }; arith }
    have no "~(k' = k)" { intro; have e "k' = k" { assumption }; have z "public_slot h k' = 0" { rewrite [e]; assumption }; arith }
    have a "public_slot t i = public_slot h i" { apply h11 >> assumption }
    have b "public_slot t k' = public_slot h k'" { apply h11 >> assumption }
    apply h16 >> { assumption | arith | { unfold [public_active_def]; arith } } }
  { intro; cases "j = sq_at h 0"
    { have e "j = sq_at h 0" { assumption }; rewrite [e]; arith }
    { have b "public_open t j" { apply rest >> assumption }
      have a "public_free t j = public_free h j" { apply h13; assumption }
      have c "1279 + public_free t j <= sq_len t" { apply h17; assumption }; arith } }
  { intro; cases "j = sq_at h 0"
    { cases "k' = sq_at h 0" { arith }
      { have b "public_open t k'" { apply rest >> assumption }
        have a "public_free t k' = public_free h k'" { apply h13; assumption }
        have e "j = sq_at h 0" { assumption }; have c "public_free h j = public_slot t k" { rewrite [e]; arith }
        have n "~(public_free t k' = public_slot t k)" { apply pair; assumption }; arith } }
    { have b "public_open t j" { apply rest >> assumption }
      have a "public_free t j = public_free h j" { apply h13; assumption }
      cases "k' = sq_at h 0"
      { have e "k' = sq_at h 0" { assumption }; have c "public_free h k' = public_slot t k" { rewrite [e]; arith }
        have n "~(public_free t j = public_slot t k)" { apply pair; assumption }; arith }
      { have c "public_open t k'" { apply rest >> assumption }
        have g "public_free t k' = public_free h k'" { apply h13; assumption }
        apply h18 >> { assumption | arith } } } }
  { intro
    have nonzero "0 < public_free h j" { unfold [public_free_def]; arith }
    have no "~(i = k)" { intro; have e "i = k" { assumption }; have z "public_slot h i = 0" { rewrite [e]; assumption }; arith }
    have a "public_slot t i = public_slot h i" { apply h11 >> assumption }
    cases "j = sq_at h 0"
    { have e "j = sq_at h 0" { assumption }; have b "public_free h j = public_slot t k" { rewrite [e]; arith }
      have same "k = i" { apply h16 >> { assumption | arith } }; arith }
    { have b "public_open t j" { apply rest >> assumption }
      have c "public_free t j = public_free h j" { apply h13; assumption }
      apply h19 "i" "j" >> { assumption | arith } } }
  { assumption }
qed
