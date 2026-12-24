theorem cell_same: !a b q. MOD a 8 = 0 ==> MOD b 8 = 0 ==> cell 8 a q ==> cell 8 b q ==> a = b
proof
  intro; unfold_at h3 [cell_def]; unfold_at h4 [cell_def]
  note x div_mod "a" "8"; note y div_mod "b" "8"
  have x1 "a = 8 * DIV a 8 + MOD a 8 /\ MOD a 8 < 8" { apply x; arith }
  have y1 "b = 8 * DIV b 8 + MOD b 8 /\ MOD b 8 < 8" { apply y; arith }
  cases x1; cases y1; note d diff_spec "q" "a"; note e diff_spec "q" "b"
  have same "DIV a 8 = DIV b 8 /\ DIFF q a = DIFF q b" { apply div_unique "8" { arith } { arith } { arith } }
  cases same; arith
qed

theorem cell_mod: !w a. cell_ok w a ==> MOD a w = 0
proof intro; unfold_at h1 [cell_ok_def]; assumption qed

theorem cell_first: !a. cell 8 a a
proof intro; unfold [cell_def]; split >> arith qed

theorem load_cell: !g h x. (!q. cell 8 x q ==> g q = h q) ==> load 8 g x = load 8 h x
proof intro; apply load_same; intro; apply h1; unfold [cell_def]; split >> assumption qed

theorem one_note: !M x at. whole M 8 x at ==> (!q. cell 8 x q ==> at q = 0 \/ !p. cell 8 x p ==> spans (M (at q)) p) ==>
  !p. cell 8 x p ==> at p = at x
proof
  intro; unfold_at h1 [whole_def]; note f cell_first "x"
  have u "at p = 0 \/ !r. cell 8 x r ==> spans (M (at p)) r" { apply h2; assumption }
  have w "at x = 0 \/ !r. cell 8 x r ==> spans (M (at x)) r" { apply h2; assumption }
  have a1 "~(at p = 0) ==> at p <= at x"
  { intro; have s "spans (M (at p)) x" { cases u { absurd } { apply h5; assumption } }; apply h1 "p" "x"; conjs >> assumption }
  have a2 "~(at x = 0) ==> at x <= at p"
  { intro; have s "spans (M (at x)) p" { cases w { absurd } { apply h5; assumption } }; apply h1 "x" "p"; conjs >> assumption }
  by_cases "at p = 0"
  { by_cases "at x = 0" { arith } { have k "at x <= at p" { apply a2; assumption }; arith } }
  { have k "at p <= at x" { apply a1; assumption }; have nz "~(at x = 0)" { arith }; have k2 "at x <= at p" { apply a2; assumption }; arith }
qed

define start_note B M j t =
  (writer (M t) = 0 /\ spans (M t) = cell 8 (start_at B j) /\ load 8 (carries ((M:num -> note) t)) (start_at B j) = number B j);

define done_note B M j t =
  (writer (M t) = j /\ spans (M t) = cell 8 (done_at B j) /\ load 8 (carries ((M:num -> note) t)) (done_at B j) = number B j);

define fresh B M (e:num) h =
  !j. child B j ==> unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j);

define tidy B M e n i a =
  !t q. e < t ==> t <= n ==> word_byte B q ==> spans (M t) q ==>
    (?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = (i:num) /\ owed a t;

define word_of B x = ?j. child B j /\ (x = start_at B j \/ x = done_at B j);

theorem word_mod: !B x. word_ok B ==> word_of B x ==> MOD x 8 = 0
proof
  intro; unfold_at h1 [word_ok_def]; unfold_at h2 [word_of_def]; note w h1 "j"
  have k "cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD" { apply w; assumption }
  cases k; cases h5
  { rewrite [h5]; apply cell_mod; assumption }
  { rewrite [h5]; apply cell_mod; assumption }
qed

theorem word_in: !B x q. word_of B x ==> cell 8 x q ==> word_byte B q
proof
  intro; unfold_at h1 [word_of_def]; unfold [word_byte_def]; exists "j"; split { assumption }
  cases h3 { left; have e "x = start_at B j" { assumption }; unfold_at h2 [e]; assumption } { right; have e "x = done_at B j" { assumption }; unfold_at h2 [e]; assumption }
qed

theorem word_whole: !B M e n h i a x t q. word_ok B ==> fresh B M e h ==> tidy B M e n i a ==> word_of B x ==>
  cell 8 x q ==> t <= n ==> spans (M t) q ==> ~owed a t ==> !p. cell 8 x p ==> spans (M t) p
proof
  intro; have md "MOD x 8 = 0" { apply word_mod "B" >> assumption }
  have wb "word_byte B q" { apply word_in "B" "x" >> assumption }
  have wo "word_of B x" { assumption }
  by_cases "t <= e"
  { unfold_at h2 [fresh_def]; unfold_at h4 [word_of_def]
    note w h2 "j"; have k "unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j)" { apply w; assumption }
    cases k; unfold_at h12 [unused_def]; unfold_at h13 [unused_def]
    cases h11
    { have g "!t. t <= e ==> (?q. cell 8 (start_at B j) q /\ spans (M t) q) ==> (!q. cell 8 (start_at B j) q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) (start_at B j)) WORD = number B j)" { assumption }
      have ex "x = start_at B j" { assumption }
      have r "(!q. cell 8 (start_at B j) q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) (start_at B j)) WORD = number B j)" { apply g { assumption } { exists "q"; split { unfold_at h5 [ex]; assumption } { assumption } } }
      cases r; unfold_at h9 [ex]; have a "!q. cell 8 (start_at B j) q ==> spans (M t) q" { assumption }; apply a; assumption }
    { have g "!t. t <= e ==> (?q. cell 8 (done_at B j) q /\ spans (M t) q) ==> (!q. cell 8 (done_at B j) q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) (done_at B j)) WORD = number B j)" { assumption }
      have ex "x = done_at B j" { assumption }
      have r "(!q. cell 8 (done_at B j) q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) (done_at B j)) WORD = number B j)" { apply g { assumption } { exists "q"; split { unfold_at h5 [ex]; assumption } { assumption } } }
      cases r; unfold_at h9 [ex]; have a "!q. cell 8 (done_at B j) q ==> spans (M t) q" { assumption }; apply a; assumption } }
  { unfold_at h3 [tidy_def]
    have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = i /\ owed a t" { apply h3 "t" "q" >> { assumption | arith } }
    cases r
    { cases h12
      { unfold_at h12 [start_note_def]
        have s "spans (M t) = cell 8 (start_at B j)" { assumption }
        have c "cell 8 (start_at B j) q" { unfold_at h7 [s]; assumption }
        have m2 "MOD (start_at B j) 8 = 0" { apply word_mod "B" { assumption } { unfold [word_of_def]; exists "j"; split { assumption } { left; simp } } }
        have ee "x = start_at B j" { apply cell_same "x" "start_at B j" "q" >> assumption }
        rewrite [s]; unfold_at h9 [ee]; assumption }
      { unfold_at h12 [done_note_def]
        have s "spans (M t) = cell 8 (done_at B j)" { assumption }
        have c "cell 8 (done_at B j) q" { unfold_at h7 [s]; assumption }
        have m2 "MOD (done_at B j) 8 = 0" { apply word_mod "B" { assumption } { unfold [word_of_def]; exists "j"; split { assumption } { right; simp } } }
        have ee "x = done_at B j" { apply cell_same "x" "done_at B j" "q" >> assumption }
        rewrite [s]; unfold_at h9 [ee]; assumption } }
    { absurd } }
qed

theorem word_const: !B M e n h i a x at. word_ok B ==> fresh B M e h ==> tidy B M e n i a ==> word_of B x ==>
  whole M 8 x at ==> (!q. cell 8 x q ==> at q = 0 \/ at q <= n /\ spans (M (at q)) q) ==> (!q. cell 8 x q ==> ~(at q = 0) ==> ~owed a (at q)) ==>
  !p. cell 8 x p ==> at p = at x
proof
  intro; apply one_note "M" { assumption }
  { intro; have r "at q = 0 \/ at q <= n /\ spans (M (at q)) q" { apply h6; assumption }
    by_cases "at q = 0" { left; assumption }
    { right; have r2 "at q <= n /\ spans (M (at q)) q" { cases r { absurd } { split >> assumption } }; cases r2
      have no "~owed a (at q)" { apply h7 >> assumption }; apply word_whole "B" "M" "e" "n" "h" "i" "a" "x" "at q" "q" >> assumption } }
  { assumption }
qed

theorem number_small: !B j. word_ok B ==> child B j ==> number B j < WORD
proof
  intro; unfold_at h1 [word_ok_def]; have y "cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD" { apply h1; assumption }; cases y; assumption
qed

theorem word_same: !v. v < WORD ==> MOD v WORD = v
proof intro; unfold_at h1 [WORD_def]; unfold [WORD_def]; arith qed

theorem word_low: !v. MOD v WORD < WORD
proof intro; unfold [WORD_def]; arith qed

theorem gain_word: !s t v. gain s t (MOD v WORD) = gain s t v
proof
  intro; have m "MOD (MOD v WORD) WORD = MOD v WORD" { apply word_same; apply word_low }
  have g "!s. gain s t (MOD v WORD) = gain s t v" { apply mach_induct; intro; rewrite [gain_def]; unfold [aput_def, alim_def]; simp [m] }
  apply g
qed

theorem word_number: !B M e n h i a x t j. word_ok B ==> fresh B M e h ==> tidy B M e n i a ==> child B j ==>
  (x = start_at B j \/ x = done_at B j) ==> t <= n ==> spans (M t) x ==> ~owed a t ==>
  MOD (load 8 (carries (M t)) x) WORD = number B j ==>
  e < t /\ (x = start_at B j ==> start_note B M j t) /\ (x = done_at B j ==> done_note B M j t)
proof
  intro; have wo "word_of B x" { unfold [word_of_def]; exists "j"; split >> assumption }
  note cf cell_first "x"
  have wb "word_byte B x" { apply word_in "B" "x" >> assumption }
  have md "MOD x 8 = 0" { apply word_mod "B" >> assumption }
  have late_one "e < t"
  { by_cases "e < t" { assumption }
    { have old "t <= e" { arith }
      unfold_at h2 [fresh_def]; note w h2 "j"
      have k "unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j)" { apply w; assumption }
      cases k; have u1 "unused M e h (start_at B j) (number B j)" { assumption }; have u2 "unused M e h (done_at B j) (number B j)" { assumption }
      have u "unused M e h x (number B j)" { cases h5 { rewrite [h5]; assumption } { rewrite [h5]; assumption } }
      unfold_at u [unused_def]
      have g "!t. t <= e ==> (?q. cell 8 x q /\ spans (M t) q) ==> (!q. cell 8 x q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) x) WORD = number B j)" { assumption }
      have r "(!q. cell 8 x q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) x) WORD = number B j)" { apply g { assumption } { exists "x"; split >> assumption } }
      cases r; absurd } }
  split { assumption }
  unfold_at h3 [tidy_def]
  have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = i /\ owed a t" { apply h3 "t" "x" >> assumption }
  cases r
  { have w1 "word_ok B" { assumption }; unfold_at w1 [word_ok_def]
    have tie "!i j. child B i ==> child B j ==> number B i = number B j ==> (start_at B i = start_at B j ==> i = j) /\ (done_at B i = done_at B j ==> i = j) /\ ~(start_at B i = done_at B j)" { assumption }
    cases h11
    { have sn "start_note B M j' t" { assumption }; have sn2 "start_note B M j' t" { assumption }; unfold_at sn [start_note_def]
      have s "spans (M t) = cell 8 (start_at B j')" { assumption }
      have c "cell 8 (start_at B j') x" { unfold_at h7 [s]; assumption }
      have m2 "MOD (start_at B j') 8 = 0" { apply word_mod "B" { assumption } { unfold [word_of_def]; exists "j'"; split { assumption } { left; simp } } }
      have ee "x = start_at B j'" { apply cell_same "x" "start_at B j'" "x" >> assumption }
      have l "load 8 (carries (M t)) x = number B j'" { rewrite [ee]; assumption }
      have nn "number B j' = number B j" { have z "MOD (load 8 (carries (M t)) x) WORD = number B j" { assumption }; unfold_at z [l]; have sm "number B j' < WORD" { apply number_small "B" "j'" >> assumption }; have e2 "MOD (number B j') WORD = number B j'" { apply word_same; assumption }; have z2 "MOD (number B j') WORD = number B j" { assumption }; unfold_at z2 [e2]; assumption }
      have t1 "(start_at B j' = start_at B j ==> j' = j) /\ (done_at B j' = done_at B j ==> j' = j) /\ ~(start_at B j' = done_at B j)" { apply tie >> assumption }
      cases t1; split
      { intro; have se "start_at B j' = start_at B j" { unfold_at ee [h21]; rewrite [h22] }; have je "j' = j" { apply h18; assumption }; unfold_at sn2 [je]; assumption }
      { intro; have se "start_at B j' = done_at B j" { unfold_at ee [h21]; rewrite [h22] }; absurd } }
    { have sn "done_note B M j' t" { assumption }; have sn2 "done_note B M j' t" { assumption }; unfold_at sn [done_note_def]
      have s "spans (M t) = cell 8 (done_at B j')" { assumption }
      have c "cell 8 (done_at B j') x" { unfold_at h7 [s]; assumption }
      have m2 "MOD (done_at B j') 8 = 0" { apply word_mod "B" { assumption } { unfold [word_of_def]; exists "j'"; split { assumption } { right; simp } } }
      have ee "x = done_at B j'" { apply cell_same "x" "done_at B j'" "x" >> assumption }
      have l "load 8 (carries (M t)) x = number B j'" { rewrite [ee]; assumption }
      have nn "number B j' = number B j" { have z "MOD (load 8 (carries (M t)) x) WORD = number B j" { assumption }; unfold_at z [l]; have sm "number B j' < WORD" { apply number_small "B" "j'" >> assumption }; have e2 "MOD (number B j') WORD = number B j'" { apply word_same; assumption }; have z2 "MOD (number B j') WORD = number B j" { assumption }; unfold_at z2 [e2]; assumption }
      have t1 "(start_at B j = start_at B j' ==> j = j') /\ (done_at B j = done_at B j' ==> j = j') /\ ~(start_at B j = done_at B j')" { apply tie { assumption } { assumption } { rewrite [nn] } }
      cases t1; split
      { intro; have se "start_at B j = done_at B j'" { unfold_at ee [h21]; rewrite [h22] }; absurd }
      { intro; have se "done_at B j = done_at B j'" { unfold_at ee [h21]; rewrite [h22] }; have je "j = j'" { apply h19; assumption }; rewrite [je]; assumption } } }
  { absurd }
qed

define found B M e n i b x v =
  !j. child B j ==> v = number B j ==>
    (x = start_at B j ==> ?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M i s ==> s <= rfloor b /\ s <= wfloor b)) /\
    (x = done_at B j ==> ?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M i s ==> s <= rfloor b /\ s <= wfloor b));

theorem sees_at: !w p a b at q. sees w p a b at ==> cell w p q ==> at q <= seen b q
proof
  intro; unfold_at h1 [sees_def]; note k h1 "q"; cases k
  have e "seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { apply h3; assumption }; cases e; assumption
qed

theorem looks_at: !w g d h i M n a b p at q. looks w g d h i M n a b p at ==> cell w p q ==> at q = 0 \/ at q <= n /\ spans (M (at q)) q
proof
  intro; unfold_at h1 [looks_def]
  have l "may_read M n (rfloor a) (seen a) at q /\ (g ==> may_read M n (strong a) (seen a) at q) /\ (foreign M i (at q) /\ d ==> at q <= rpast b)" { apply h4; assumption }
  cases l; have m "may_read M n (rfloor a) (seen a) at q" { assumption }; unfold_at m [may_read_def]; assumption
qed

theorem fresh_start: !B M e h j. fresh B M e h ==> child B j ==> ~(MOD (load 8 h (start_at B j)) WORD = number B j)
proof
  intro; unfold_at h1 [fresh_def]; note w h1 "j"
  have k "unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j)" { apply w; assumption }
  cases k; have u "unused M e h (start_at B j) (number B j)" { assumption }; unfold_at u [unused_def]; absurd
qed

theorem fresh_done: !B M e h j. fresh B M e h ==> child B j ==> ~(MOD (load 8 h (done_at B j)) WORD = number B j)
proof
  intro; unfold_at h1 [fresh_def]; note w h1 "j"
  have k "unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j)" { apply w; assumption }
  cases k; have u "unused M e h (done_at B j) (number B j)" { assumption }; unfold_at u [unused_def]; absurd
qed

theorem word_read: !B M e n h i a b d t x. word_ok B ==> fresh B M e h ==> tidy B M e n i a ==> word_of B (bank (core a) x) ==>
  load_first 8 d t x h i M n a b ==> ~(d = 0) ==> (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==>
  ?v. v < WORD /\ core b = gain (core a) t v /\ (!q. ~word_byte B q ==> seen b q = seen a q) /\ rises a b /\ owed b = owed a /\
    found B M e n i b (bank (core a) x) v
proof
  intro; unfold_at h5 [load_first_def, bars_def]
  have lk "looks 8 (d = 2) T h i M n a b (bank (core a) x) at" { assumption }
  have wh "whole M 8 (bank (core a) x) at" { unfold_at h5 [looks_def]; assumption }
  have oo "owed b = owed a" { assumption }
  have se "sees 8 (bank (core a) x) a b at" { assumption }
  have bar "!q. cell 8 (bank (core a) x) q /\ foreign M i (at q) ==> at q <= rfloor b /\ at q <= wfloor b" { apply h8; assumption }
  have look "!q. cell 8 (bank (core a) x) q ==> at q = 0 \/ at q <= n /\ spans (M (at q)) q" { intro; apply looks_at "8" "d = 2" "T" "h" "i" "M" "n" "a" "b" "bank (core a) x" "at" >> assumption }
  have clean "!q. cell 8 (bank (core a) x) q ==> ~(at q = 0) ==> ~owed a (at q)"
  { intro; have r "at q = 0 \/ at q <= n /\ spans (M (at q)) q" { apply look; assumption }
    cases r { absurd }
    have up "at q <= seen b q" { apply sees_at "8" "bank (core a) x" "a" >> assumption }
    have ob "owed b (at q)" { rewrite [oo]; assumption }
    have less "seen b q < at q" { apply h7 >> assumption }; arith }
  have const "!p. cell 8 (bank (core a) x) p ==> at p = at (bank (core a) x)" { apply word_const "B" "M" "e" "n" "h" "i" "a" >> assumption }
  note cf cell_first "bank (core a) x"
  exists "MOD (load 8 (sight M h at) (bank (core a) x)) WORD"; conjs
  { apply word_low } { rewrite [gain_word]; assumption }
  { intro; apply sees_off "8" "bank (core a) x" "a" "b" "at" { assumption }
    { intro; have no "word_byte B q" { apply word_in "B" "bank (core a) x" >> assumption }; absurd } }
  { assumption } { assumption }
  { unfold [found_def]; intro
    by_cases "at (bank (core a) x) = 0"
    { have same "load 8 (sight M h at) (bank (core a) x) = load 8 h (bank (core a) x)"
      { apply load_cell; intro; have e0 "at q = at (bank (core a) x)" { apply const; assumption }; unfold [sight_def]; simp [e0, h16] }
      have eq "MOD (load 8 h (bank (core a) x)) WORD = number B j" { unfold_at h15 [same]; assumption }
      split
      { intro; have no "~(MOD (load 8 h (start_at B j)) WORD = number B j)" { apply fresh_start "B" "M" "e" >> assumption }; unfold_at eq [h17]; absurd }
      { intro; have no "~(MOD (load 8 h (done_at B j)) WORD = number B j)" { apply fresh_done "B" "M" "e" >> assumption }; unfold_at eq [h17]; absurd } }
    { have same "load 8 (sight M h at) (bank (core a) x) = load 8 (carries (M (at (bank (core a) x)))) (bank (core a) x)"
      { apply load_cell; intro; have e0 "at q = at (bank (core a) x)" { apply const; assumption }; unfold [sight_def]; simp [e0, h16] }
      have eq "MOD (load 8 (carries (M (at (bank (core a) x)))) (bank (core a) x)) WORD = number B j" { unfold_at h15 [same]; assumption }
      have r "at (bank (core a) x) = 0 \/ at (bank (core a) x) <= n /\ spans (M (at (bank (core a) x))) (bank (core a) x)" { apply look; assumption }
      have r2 "at (bank (core a) x) <= n /\ spans (M (at (bank (core a) x))) (bank (core a) x)" { cases r { absurd } { split >> assumption } }
      cases r2
      have no "~owed a (at (bank (core a) x))" { apply clean >> assumption }
      have fl "foreign M i (at (bank (core a) x)) ==> at (bank (core a) x) <= rfloor b /\ at (bank (core a) x) <= wfloor b" { intro; apply bar >> assumption }
      split
      { intro; have num "e < at (bank (core a) x) /\ (bank (core a) x = start_at B j ==> start_note B M j (at (bank (core a) x))) /\ (bank (core a) x = done_at B j ==> done_note B M j (at (bank (core a) x)))"
        { apply word_number "B" "M" "e" "n" "h" "i" "a" { assumption } { assumption } { assumption } { assumption } { left; assumption } { assumption } { assumption } { assumption } { assumption } }
        cases num; exists "at (bank (core a) x)"; conjs { assumption } { assumption } { apply h21; assumption } { assumption } }
      { intro; have num "e < at (bank (core a) x) /\ (bank (core a) x = start_at B j ==> start_note B M j (at (bank (core a) x))) /\ (bank (core a) x = done_at B j ==> done_note B M j (at (bank (core a) x)))"
        { apply word_number "B" "M" "e" "n" "h" "i" "a" { assumption } { assumption } { assumption } { assumption } { right; assumption } { assumption } { assumption } { assumption } { assumption } }
        cases num; exists "at (bank (core a) x)"; conjs { assumption } { assumption } { apply h22; assumption } { assumption } } } }
qed
