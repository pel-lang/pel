define veil (H:num -> bool) (g:num -> num) (m:num -> num) = \x. if H x then g x else m x;

define clear (H:num -> bool) a n = !x. a <= x ==> x < a + n ==> ~H x;

define usable (H:num -> bool) (R:num -> bool) (W:num -> bool) a n =
  !x. a <= x ==> x < a + n ==> H x /\ R x /\ W x;

define roomy H R W s n = MOD s 16 = 0 /\ s < WORD /\ n <= s /\ usable H R W (DIFF s n) n;

define tame (H:num -> bool) (g:num -> num) = !x. H x ==> g x < 256;

define still H s (g:num -> num) (k:num -> num) = (!x. s <= x ==> g x = k x) /\ tame H g;

define placed (a:num) (b:num) = a = b;

define minus (H:num -> bool) (A:num -> bool) = \x. H x /\ ~A x;

theorem veil_self: !H h. veil H h h = h
proof intro; ext; rewrite [veil_def]; cases "H x" >> simp qed

theorem veil_out: !H g m x. ~H x ==> veil H g m x = m x
proof intro; rewrite [veil_def]; simp qed

theorem veil_in: !H g m x. H x ==> veil H g m x = g x
proof intro; rewrite [veil_def]; simp qed

theorem clear_at: !H a n i. clear H a n ==> i < n ==> ~H (a + i)
proof intro1; intro1; intro1; intro1; take "h1"; take "h2"; unfold_at h1 [clear_def]; apply h1 >> arith qed

theorem clear_part: !H a n i k. clear H a n ==> i + k <= n ==> clear H (a + i) k
proof intro; unfold_at h1 [clear_def]; unfold [clear_def]; intro_as "x"; take "p1"; take "p2"; apply h1 >> arith qed

theorem clear_head: !H a n k. clear H a n ==> k <= n ==> clear H a k
proof intro; unfold_at h1 [clear_def]; unfold [clear_def]; intro_as "x"; take "p1"; take "p2"; apply h1 >> arith qed

theorem veil_load: !n H g m a. clear H a n ==> load n (veil H g m) a = load n m a
proof
  intro; apply load_match; intro; apply veil_out; apply clear_at "H" "a" "n" >> assumption
qed

theorem veil_cell: !n H g m a. (!x. a <= x ==> x < a + n ==> H x) ==> load n (veil H g m) a = load n g a
proof
  intro; apply load_match; intro; apply veil_in; apply h1 >> arith
qed

theorem veil_point: !H g m a v. ~H a ==> UPDATE (veil H g m) a v = veil H g (UPDATE m a v)
proof
  intro; ext; rewrite [veil_def, UPDATE_def]; cases "x = a"
  { rewrite [h2]; simp }
  { simp }
qed

theorem veil_put: !H g m a v. ~H a ==> put (veil H g m) a v = veil H g (put m a v)
proof intro; rewrite [put_def]; apply veil_point; assumption qed

theorem veil_dot: !H g m a v. H a ==> UPDATE (veil H g m) a v = veil H (UPDATE g a v) m
proof
  intro; ext; rewrite [veil_def, UPDATE_def]; cases "x = a"
  { rewrite [h2]; simp }
  { simp }
qed

theorem veil_store: !n H g m a v. clear H a n ==> store n (veil H g m) a v = veil H g (store n m a v)
proof
  apply num_induct
  { intro; rewrite [store_def] }
  { intro; rewrite [store_def]
    have first "~H a" { unfold_at h2 [clear_def]; apply h2 >> arith }
    have rest "clear H (a + 1) n" { apply clear_part "H" "a" "SUC n" { assumption } { arith } }
    have same "UPDATE (veil H g m) a (MOD v 256) = veil H g (UPDATE m a (MOD v 256))" { apply veil_point; assumption }
    rewrite [same]; apply h1; assumption }
qed

theorem veil_push: !n H g m a v. (!x. a <= x ==> x < a + n ==> H x) ==> store n (veil H g m) a v = veil H (store n g a v) m
proof
  apply num_induct
  { intro; rewrite [store_def] }
  { intro; rewrite [store_def]
    have first "H a" { apply h2 >> arith }
    have rest "!x. a + 1 <= x ==> x < a + 1 + n ==> H x" { intro; apply h2 >> arith }
    have same "UPDATE (veil H g m) a (MOD v 256) = veil H (UPDATE g a (MOD v 256)) m" { apply veil_dot; assumption }
    rewrite [same]; apply h1; assumption }
qed

theorem cell_stays: !(g:num -> num) (k:num -> num) a c.
  (!x. x < a \/ a + 8 <= x ==> k x = g x) ==> c + 8 <= a \/ a + 8 <= c ==> load 8 k c = load 8 g c
proof
  intro; apply load_match; intro; apply h1; cases h2 { left; arith } { right; arith }
qed

theorem store_tame: !n (g:num -> num) a v x. g x < 256 ==> store n g a v x < 256
proof
  apply num_induct
  { intro; rewrite [store_def]; assumption }
  { intro; rewrite [store_def]; apply h1; rewrite [UPDATE_def]; cases "x = a" { have some "(if x = a then MOD v 256 else g x) = MOD v 256" { apply take_yes >> { assumption | simp } }; rewrite [some]; arith } { have some "(if x = a then MOD v 256 else g x) = g x" { apply take_no >> { assumption | simp } }; rewrite [some]; assumption } }
qed

theorem push_cell: !t i b n v q f R W H (g:num -> num) (m:num -> num) (r:num -> num) z c p nf vf P.
  f p = Strx t i ==> r 31 = b ==> r t = v ==> v < WORD ==> MOD b 16 = 0 ==> b + n < WORD ==>
  i + 8 <= n ==> usable H R W b n ==> WADD p 4 = q ==>
  (!k. load 8 k (b + i) = v ==> (!x. x < b + i \/ b + i + 8 <= x ==> k x = g x) ==> (!x. g x < 256 ==> k x < 256) ==>
    returns f R W (Mach r z c q (veil H k m) nf vf) P) ==>
  returns f R W (Mach r z c p (veil H g m) nf vf) P
proof
  intro; unfold_at h8 [usable_def]
  have at "r 31 = b" { assumption }
  have value "r t = v" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have aligned "MOD b 16 = 0" { assumption }
  have edge "b + i + 8 < WORD" { arith }
  have open "!j. j < 8 ==> W (b + i + j)" { intro; have each "H (b + i + j) /\ R (b + i + j) /\ W (b + i + j)" { apply h8 >> arith }; cases each; assumption }
  have all "(MOD b 16 = 0 /\ b + i + 8 < WORD /\ (!j. j < 8 ==> W (b + i + j))) = T" { simp }
  apply enter "Strx t i" { assumption }
  have same "store 8 (veil H g m) (b + i) v = veil H (store 8 g (b + i) v) m"
  { apply veil_push; intro; have each "H x /\ R x /\ W x" { apply h8 >> arith }; cases each; assumption }
  rewrite [go_def, at, value, all, select_yes, pc, same]
  apply h10
  { apply packed_roundtrip; rewrite [octet_limit_word]; assumption }
  { intro; apply store_outside; assumption }
  { intro; apply store_tame; assumption }
qed

theorem pull_cell: !t i b n v q f R W H (g:num -> num) (m:num -> num) (r:num -> num) z c p nf vf P.
  f p = Ldrx t i ==> r 31 = b ==> load 8 g (b + i) = v ==> MOD b 16 = 0 ==> b + n < WORD ==>
  i + 8 <= n ==> usable H R W b n ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r t v) z c q (veil H g m) nf vf) P ==>
  returns f R W (Mach r z c p (veil H g m) nf vf) P
proof
  intro; unfold_at h7 [usable_def]
  have at "r 31 = b" { assumption }
  have value "load 8 g (b + i) = v" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have edge "b + i + 8 < WORD" { arith }
  have open "!j. j < 8 ==> R (b + i + j)" { intro; have each "H (b + i + j) /\ R (b + i + j) /\ W (b + i + j)" { apply h7 >> arith }; cases each; assumption }
  have all "(MOD b 16 = 0 /\ b + i + 8 < WORD /\ (!j. j < 8 ==> R (b + i + j))) = T" { simp }
  apply enter "Ldrx t i" { assumption }
  have same "load 8 (veil H g m) (b + i) = load 8 g (b + i)"
  { apply veil_cell; intro; have each "H x /\ R x /\ W x" { apply h7 >> arith }; cases each; assumption }
  rewrite [go_def, at, all, select_yes, pc, same, value]; assumption
qed

theorem roomy_part: !H R W s n f k.
  roomy H R W s n ==> f + k <= n ==> MOD f 16 = 0 ==>
  roomy H R W (DIFF s f) k /\ usable H R W (DIFF s f) f /\ DIFF s f + f = s
proof
  intro; unfold_at h1 [roomy_def, usable_def]
  have whole "s = f + DIFF s f" { apply diff_spec; arith }
  have inner "DIFF s f = k + DIFF (DIFF s f) k" { apply diff_spec; arith }
  have outer "s = n + DIFF s n" { apply diff_spec; arith }
  split
  { unfold [roomy_def, usable_def]; split { arith } { split { arith } { split { arith } { intro1; intro1; intro1; apply h6 >> arith } } } }
  split
  { unfold [usable_def]; intro1; intro1; intro1; apply h6 >> arith }
  { arith }
qed

theorem below_clear: !a n s k. separate a n (DIFF s k) k ==> clear (byte_in (DIFF s k) k) a n
proof
  intro; unfold_at h1 [separate_def]; unfold [clear_def, byte_in_def]; intro
  cases h1 >> arith
qed

theorem below_usable: !R W s k. permits R (DIFF s k) k ==> permits W (DIFF s k) k ==>
  usable (byte_in (DIFF s k) k) R W (DIFF s k) k
proof
  intro; unfold_at h1 [permits_def]; unfold_at h2 [permits_def]; unfold [usable_def, byte_in_def]; intro
  have at "x = DIFF s k + DIFF x (DIFF s k)" { apply diff_spec; assumption }
  have small "DIFF x (DIFF s k) < k" { arith }
  split { split >> assumption }
  have back "DIFF s k + DIFF x (DIFF s k) = x" { arith }
  split
  { have got "R (DIFF s k + DIFF x (DIFF s k))" { apply h1; assumption }; unfold_at got [back]; assumption }
  { have got "W (DIFF s k + DIFF x (DIFF s k))" { apply h2; assumption }; unfold_at got [back]; assumption }
qed

theorem roomy_less: !H R W s n k. roomy H R W s n ==> k <= n ==> roomy H R W s k
proof
  intro; unfold_at h1 [roomy_def, usable_def]; unfold [roomy_def, usable_def]
  have inner "s = k + DIFF s k" { apply diff_spec; arith }
  have outer "s = n + DIFF s n" { apply diff_spec; arith }
  split { arith } { split { arith } { split { arith } { intro1; intro1; intro1; apply h5 >> arith } } }
qed

theorem cell_still: !(g:num -> num) (k:num -> num) H s c.
  still H s g k ==> s <= c ==> load 8 g c = load 8 k c
proof
  intro; unfold_at h1 [still_def]; apply load_match; intro; apply h1; arith
qed

theorem still_same: !H s g. tame H g ==> still H s g g
proof intro; unfold [still_def]; split { intro; rewrite [reflexive] } { assumption } qed

theorem still_over: !(g:num -> num) (k:num -> num) (m:num -> num) H s t.
  still H s g k ==> still H t k m ==> s <= t ==> still H t g m
proof
  intro; unfold_at h1 [still_def]; unfold_at h2 [still_def]; unfold [still_def]
  split
  { intro
    have a "g x = k x" { apply h1; arith }
    have b "k x = m x" { apply h2; arith }
    arith }
  { assumption }
qed

theorem still_push: !(g:num -> num) (k:num -> num) (m:num -> num) H s a.
  (!x. x < a \/ a + 8 <= x ==> k x = g x) ==> (!x. g x < 256 ==> k x < 256) ==>
  a + 8 <= s ==> still H s g m ==> still H s k m
proof
  intro; unfold_at h4 [still_def, tame_def]; unfold [still_def, tame_def]
  split
  { intro
    have a "k x = g x" { apply h1; right; arith }
    have b "g x = m x" { apply h4; arith }
    arith }
  { intro; apply h2; apply h5; assumption }
qed

theorem below_tame: !s k (h:num -> num). ordinary (DIFF s k) k h ==> tame (byte_in (DIFF s k) k) h
proof
  intro; unfold_at h1 [ordinary_def]; unfold [tame_def, byte_in_def]; intro
  have back "DIFF s k + DIFF x (DIFF s k) = x" { note d diff_spec "x" "DIFF s k"; arith }
  have small "DIFF x (DIFF s k) < k" { note d diff_spec "x" "DIFF s k"; arith }
  have got "h (DIFF s k + DIFF x (DIFF s k)) < 256" { apply h2; assumption }
  unfold_at got [back]; assumption
qed

theorem veil_split: !H A g h. (!x. A x ==> H x) ==> veil (minus H A) g (veil A g h) = veil H g h
proof
  intro; ext; rewrite [veil_def, minus_def]; cases "A x"
  { have in "H x" { apply h1; assumption }; simp }
  { cases "H x" >> simp }
qed

theorem veil_join: !H A g h m. (!x. A x ==> H x) ==> veil H (veil A m g) (veil A h m) = veil (minus H A) g m
proof
  intro; ext; rewrite [veil_def, minus_def]; cases "A x"
  { have in "H x" { apply h1; assumption }; simp }
  { cases "H x" >> simp }
qed

theorem veil_same: !A g (h:num -> num) x. ~A x ==> veil A g h x = h x
proof intro; apply veil_out; assumption qed

theorem veil_ordinary: !H A g h a n.
  ordinary a n h ==> clear H a n ==> (!x. A x ==> H x) ==> ordinary a n (veil A g h)
proof
  intro; unfold_at h1 [ordinary_def]; unfold [ordinary_def]; split { assumption }
  intro
  have out "~A (a + i)" { intro; have in "H (a + i)" { apply h3; assumption }; have off "~H (a + i)" { apply clear_at "H" "a" "n" >> assumption }; absurd }
  have same "veil A g h (a + i) = h (a + i)" { apply veil_out; assumption }
  rewrite [same]; apply h4; assumption
qed

theorem usable_ordinary: !H R W A (g:num -> num) h a n.
  usable H R W a n ==> tame H g ==> a + n < WORD ==> (!x. a <= x ==> x < a + n ==> A x) ==>
  ordinary a n (veil A g h)
proof
  intro; unfold_at h1 [usable_def]; unfold_at h2 [tame_def]; unfold [ordinary_def]; split { assumption }
  intro
  have in "A (a + i)" { apply h4 >> arith }
  have same "veil A g h (a + i) = g (a + i)" { apply veil_in; assumption }
  have each "H (a + i) /\ R (a + i) /\ W (a + i)" { apply h1 >> arith }; cases each; rewrite [same]; apply h2; assumption
qed

theorem usable_part: !H R W a n i k. usable H R W a n ==> i + k <= n ==> usable H R W (a + i) k
proof
  intro; unfold_at h1 [usable_def]; unfold [usable_def]; intro_as "x"; take "p1"; take "p2"; apply h1 >> arith
qed

theorem usable_head: !H R W a n k. usable H R W a n ==> k <= n ==> usable H R W a k
proof
  intro; unfold_at h1 [usable_def]; unfold [usable_def]; intro_as "x"; take "p1"; take "p2"; apply h1 >> arith
qed

theorem usable_permits: !H R W a n. usable H R W a n ==> permits R a n /\ permits W a n
proof
  intro; unfold_at h1 [usable_def]; unfold [permits_def]
  split
  { intro; have each "H (a + i) /\ R (a + i) /\ W (a + i)" { apply h1 >> arith }; cases each; assumption }
  { intro; have each "H (a + i) /\ R (a + i) /\ W (a + i)" { apply h1 >> arith }; cases each; assumption }
qed

theorem usable_minus: !H R W A a n. usable H R W a n ==> (!x. a <= x ==> x < a + n ==> ~A x) ==> usable (minus H A) R W a n
proof
  intro; unfold_at h1 [usable_def]; unfold [usable_def, minus_def]; intro
  have each "H x /\ R x /\ W x" { apply h1 >> assumption }; cases each
  have out "~A x" { apply h2 >> assumption }
  conjs >> assumption
qed

theorem usable_separate: !H R W a n b k. clear H a n ==> usable H R W b k ==> separate a n b k
proof
  intro; unfold_at h1 [clear_def]; unfold_at h2 [usable_def]; unfold [separate_def]
  cases "n = 0" { left; assumption }
  cases "k = 0" { right; left; assumption }
  cases "a + n <= b" { right; right; left; assumption }
  cases "b + k <= a" { right; right; right; assumption }
  cases "a <= b"
  { have off "~H b" { apply h1 >> arith }; have each "H b /\ R b /\ W b" { apply h2 >> arith }; cases each; absurd }
  { have off "~H a" { apply h1 >> arith }; have each "H a /\ R a /\ W a" { apply h2 >> arith }; cases each; absurd }
qed

theorem clear_minus: !H A a n. clear H a n ==> clear (minus H A) a n
proof
  intro; unfold_at h1 [clear_def]; unfold [clear_def, minus_def]; intro_as "x"; take "p1"; take "p2"
  have off "~H x" { apply h1 >> assumption }; intro; absurd
qed

theorem clear_array: !H A a n. (!x. a <= x ==> x < a + n ==> A x) ==> clear (minus H A) a n
proof
  intro; unfold [clear_def, minus_def]; intro_as "x"; take "p1"; take "p2"
  have on "A x" { apply h1 >> assumption }; intro; absurd
qed

theorem roomy_minus: !H R W A s n. roomy H R W s n ==> (!x. x < s ==> ~A x) ==> roomy (minus H A) R W s n
proof
  intro; unfold_at h1 [roomy_def]; unfold [roomy_def]
  have whole "s = n + DIFF s n" { apply diff_spec; assumption }
  split { assumption } { split { assumption } { split { assumption } { apply usable_minus { assumption } { intro_as "x"; take "p1"; take "p2"; apply h2; arith } } } }
qed

theorem tame_minus: !H A g. tame H g ==> tame (minus H A) g
proof intro; unfold_at h1 [tame_def]; unfold [tame_def, minus_def]; intro; apply h1; assumption qed

theorem still_join: !H A s g k m.
  still (minus H A) s g k ==> (!x. A x ==> x < s) ==> (!x. A x ==> m x < 256) ==> still H s (veil A m g) k
proof
  intro; unfold_at h1 [still_def, tame_def, minus_def]; unfold [still_def, tame_def]
  split
  { intro
    have out "~A x" { intro; have low "x < s" { apply h2; assumption }; arith }
    have same "veil A m g x = g x" { apply veil_out; assumption }
    rewrite [same]; apply h1; assumption }
  { intro; cases "A x"
    { have same "veil A m g x = m x" { apply veil_in; assumption }; rewrite [same]; apply h3; assumption }
    { have same "veil A m g x = g x" { apply veil_out; assumption }; rewrite [same]; apply h4 >> assumption } }
qed

theorem live_tame: !Q A (g:num -> num) h m. live Q (veil A g h) m ==> (!x. A x ==> g x < 256) ==> (!x. A x ==> m x < 256)
proof
  intro; unfold_at h1 [live_def]
  have same "veil A g h x = g x" { apply veil_in; assumption }
  have small "g x < 256" { apply h2; assumption }
  have both "m x = veil A g h x \/ m x < 256" { apply h4 }
  cases both { arith } { assumption }
qed

theorem live_strip: !P Q A g h m.
  live Q (veil A g h) m ==> (!x. Q x ==> P x \/ A x) ==> live P h (veil A h m)
proof
  intro; unfold_at h1 [live_def, framed_def]; unfold [live_def, framed_def]
  split
  { intro; cases "A x"
    { apply veil_in; assumption }
    { have out "~Q x" { intro; have both "P x \/ A x" { apply h2; assumption }; cases both >> absurd }
      have a "veil A h m x = m x" { apply veil_out; assumption }
      have b "m x = veil A g h x" { apply h1; assumption }
      have c "veil A g h x = h x" { apply veil_out; assumption }
      rewrite [a, b, c] } }
  { intro; cases "A x"
    { left; apply veil_in; assumption }
    { have a "veil A h m x = m x" { apply veil_out; assumption }
      have c "veil A g h x = h x" { apply veil_out; assumption }
      have both "m x = veil A g h x \/ m x < 256" { apply h3 }
      cases both { left; rewrite [a]; arith } { right; rewrite [a]; assumption } } }
qed

theorem live_gone: !Q A (g:num -> num) h m. live Q (veil A g h) m ==> (!x. Q x ==> A x) ==> veil A h m = h
proof
  intro; unfold_at h1 [live_def, framed_def]; ext; cases "A x"
  { apply veil_in; assumption }
  { have out "~Q x" { intro; have on "A x" { apply h2; assumption }; absurd }
    have a "veil A h m x = m x" { apply veil_out; assumption }
    have b "m x = veil A g h x" { apply h1; assumption }
    have c "veil A g h x = h x" { apply veil_out; assumption }
    rewrite [a, b, c] }
qed
