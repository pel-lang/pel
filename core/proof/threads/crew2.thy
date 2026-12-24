define busy f act B P Q M e n h v out gave j a g =
  ((waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a) /\
   (gave j ==> out j /\ !q. part_owns B j q ==> g q = memory v q) /\
   (!t. e < t ==> t <= n ==> ~done_note B M j t));

define crew f act B P Q M e n h v out gave j a g =
  (ground B M e n h j a /\ (!q. seen a q <= n) /\ (busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))));

theorem busy_off: !f act B P Q M e n h v out gave j a g s q. busy f act B P Q M e n h v out gave j a g ==>
  e < s ==> s <= n ==> start_note B M j s ==> ground B M e n h j a ==> part_owns B j q ==> ~word_byte B q
proof
  intro; unfold_at h1 [busy_def]; cases h1
  { have r "set_out f act B Q M h j g s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { apply waiting_is "f" "act" "B" "P" "Q" "M" "e" "n" "h" >> assumption }
    cases r; have no "~word_byte B q" { apply set_out_off "f" "act" "B" "Q" "M" "h" "j" "g" "s" >> assumption }; absurd }
  { unfold_at h1 [working_def]; have no "~word_byte B q" { apply set_out_off "f" "act" "B" "Q" "M" "h" "j" "g" "s'" >> assumption }; absurd }
qed

theorem ground_grow: !B M L e n h j a. ground B M e n h j a ==> (!t. t <= n ==> L t = M t) ==>
  (!q. spans (L (n + 1)) q ==> word_byte B q ==> ?i. child B i /\ (start_note B L i (n + 1) \/ done_note B L i (n + 1))) ==>
  (start_note B L j (n + 1) ==> !s. e < s ==> s <= n ==> ~start_note B M j s) ==>
  ground B L e (n + 1) h j a
proof
  intro; have g1 "ground B M e n h j a" { assumption }; unfold_at g1 [ground_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  unfold [ground_def]; conjs { assumption } { apply fresh_grow "B" "M" "L" "e" "n" >> assumption } { arith }
  { apply tidy_grow "B" "M" "L" "e" "n" "j" "a" { assumption } { assumption } { intro; assumption } { intro; left; apply h3 "q" >> assumption } }
  { intro; have g0 "!t. owed a t ==> t <= n /\ writer (M t) = j" { assumption }; have r "t <= n /\ writer (M t) = j" { apply g0; assumption }; cases r
    have sm "L t = M t" { apply same; assumption }; rewrite [sm]; split { arith } { assumption } }
  { intro
    have old "!t. t <= n ==> start_note B L j t ==> start_note B M j t" { intro; have e1 "start_note B L j t = start_note B M j t" { apply start_same; apply same; assumption }; have z "start_note B L j t" { assumption }; unfold_at z [e1]; assumption }
    by_cases "s = n + 1"
    { have sn "s = n + 1" { assumption }; have z "start_note B L j s" { assumption }; unfold_at z [sn]
      by_cases "r = n + 1" { arith }
      { have rl "r <= n" { arith }; have sr "start_note B M j r" { apply old >> assumption }
        have g "!s. e < s ==> s <= n ==> ~start_note B M j s" { apply h4; assumption }; have no "~start_note B M j r" { apply g >> assumption }; absurd } }
    { have sl "s <= n" { arith }; have ss "start_note B M j s" { apply old >> assumption }
      by_cases "r = n + 1"
      { have rn "r = n + 1" { assumption }; have z "start_note B L j r" { assumption }; unfold_at z [rn]
        have g "!s. e < s ==> s <= n ==> ~start_note B M j s" { apply h4; assumption }; have no "~start_note B M j s" { apply g >> assumption }; absurd }
      { have rl "r <= n" { arith }; have sr "start_note B M j r" { apply old >> assumption }; apply ground_one "B" "M" "e" "n" "h" "j" "a" >> assumption } } }
qed

theorem working_grow: !f act B Q M L e n h j m a. working f act B Q M e n h j m a ==> (!t. t <= n ==> L t = M t) ==>
  (!s q. e < s ==> s <= n ==> start_note B M j s ==> part_owns B j q ==> ~spans (L (n + 1)) q) ==>
  working f act B Q L e (n + 1) h j m a
proof
  intro; unfold_at h1 [working_def]
  have e1 "start_note B L j s = start_note B M j s" { apply start_same; apply h2; assumption }
  unfold [working_def]; exists "s"; exists "v"; conjs { assumption } { arith } { rewrite [e1]; assumption }
  { apply set_out_grow "f" "act" "B" "Q" "M" "L" "h" "j" "m" "s" "n" >> assumption }
  { assumption }
  { apply held_wide "part_owns B j" "\q. s" "j" "M" { assumption } { assumption } { intro; intro; have no "~spans (L (n + 1)) q" { apply h3 "s" "q" >> assumption }; absurd } }
  { assumption }
qed

theorem crew_other: !f act B P Q M L e n h v out gave j a g. crew f act B P Q M e n h v out gave j a g ==> child B j ==>
  (!t. t <= n ==> L t = M t) ==> ~(writer (L (n + 1)) = j) ==> ~start_note B L j (n + 1) ==>
  (!q. spans (L (n + 1)) q ==> word_byte B q ==> ?i. child B i /\ (start_note B L i (n + 1) \/ done_note B L i (n + 1))) ==>
  (busy f act B P Q M e n h v out gave j a g ==> !s q. e < s ==> s <= n ==> start_note B M j s ==> part_owns B j q ==> ~word_byte B q ==> ~spans (L (n + 1)) q) ==>
  crew f act B P Q L e (n + 1) h v out gave j a g
proof
  intro; unfold_at h1 [crew_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  have gr "ground B M e n h j a" { assumption }
  unfold [crew_def]; conjs
  { apply ground_grow "B" "M" { assumption } { assumption } { assumption } { intro; absurd } }
  { intro; have g0 "!q. seen a q <= n" { assumption }; note k g0 "q"; arith }
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { left; have bz "busy f act B P Q M e n h v out gave j a g" { assumption }
    have off "!s q. e < s ==> s <= n ==> start_note B M j s ==> part_owns B j q ==> ~spans (L (n + 1)) q"
    { intro; have w1 "~word_byte B q" { apply busy_off "f" "act" "B" "P" "Q" "M" "e" "n" "h" "v" "out" "gave" "j" "a" "g" "s" >> assumption }
      have g0 "!s q. e < s ==> s <= n ==> start_note B M j s ==> part_owns B j q ==> ~word_byte B q ==> ~spans (L (n + 1)) q" { apply h7; assumption }
      have no "~spans (L (n + 1)) q" { apply g0 "s" "q" >> assumption }; absurd }
    unfold_at bz [busy_def]; unfold [busy_def]; conjs
    { have c2 "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }; cases c2
      { left; apply waiting_grow "f" "act" "B" "P" "Q" "M" "L" "e" "n" "h" "j" "g" "a" { assumption } { assumption } { assumption } { simp } { simp } { intro; assumption } { intro; have no "~spans (L (n + 1)) q" { apply off "s" "q" >> assumption }; absurd } }
      { right; apply working_grow "f" "act" "B" "Q" "M" >> assumption } }
    { assumption }
    { intro; by_cases "t = n + 1"
      { have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [tn]
        have x "writer (L (n + 1)) = j /\ spans (L (n + 1)) = cell 8 (done_at B j) /\ load 8 (carries (L (n + 1))) (done_at B j) = number B j" { apply done_is; assumption }; cases x; absurd }
      { have tl "t <= n" { arith }; have e1 "done_note B L j t = done_note B M j t" { apply done_same; apply same; assumption }; have z "done_note B L j t" { assumption }; unfold_at z [e1]
        have g0 "!t. e < t ==> t <= n ==> ~done_note B M j t" { assumption }; have no "~done_note B M j t" { apply g0 >> assumption }; absurd } } }
  { right; assumption }
qed
