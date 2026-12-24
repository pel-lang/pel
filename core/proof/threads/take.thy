theorem reach_more: !B out j q. reach_set B (UPDATE out j F) q ==> ~part_owns B j q ==> reach_set B out q
proof
  intro; unfold_at h1 [reach_set_def, own_def]; unfold [reach_set_def, own_def]; cases h1
  { left; unfold_at h1 [may_see_def]; unfold [may_see_def]; split { assumption }
    { intro; have no "~part_writes B j' q"
      { by_cases "j' = j" { have jj "j' = j" { assumption }; rewrite [jj]; intro; have yes "part_owns B j q" { unfold [part_owns_def]; apply own_right; assumption }; absurd }
        { have g "!j'. UPDATE out j F j' ==> ~part_writes B j' q" { assumption }; apply g; rewrite [set_false]; split >> assumption } }
      absurd } }
  { right; unfold_at h1 [may_set_def]; unfold [may_set_def]; split { assumption }
    { intro; have no "~part_owns B j' q"
      { by_cases "j' = j" { have jj "j' = j" { assumption }; rewrite [jj]; assumption }
        { have g "!j'. UPDATE out j F j' ==> ~part_owns B j' q" { assumption }; apply g; rewrite [set_false]; split >> assumption } }
      absurd } }
qed

define back_to B j (u:mach) (v:mach) = \q. if part_writes B j q then memory u q else memory v q;

theorem back_part: !f act B j u v q. part_run f act B j (memory v) u ==> back_to B j u v q = memory u q \/ ~part_owns B j q
proof
  intro; left; unfold [back_to_def]; by_cases "part_writes B j q" { simp [h2] }
  { have nw "~part_writes B j q" { assumption }; simp [nw]; unfold_at h1 [part_run_def]
    have o "memory u q = memory (placed_on (part_entry B j) (memory v)) q" { apply reaches_outside "f" "part_reads B j" "part_writes B j" >> assumption }
    rewrite [o, placed_memory] }
qed

theorem held_take: !f act B M e n h a v out gave b z d j t u y. lead f act B M e n h a v out gave ==> held (reach_set B out) z 0 M n h a v ==>
  out j ==> d <= n ==> d <= rfloor b ==> d <= wfloor b ==> rises a b ==> owed b = owed a ==> (!q. seen b q <= n) ==>
  (!q. ~word_byte B q ==> seen b q = seen a q) ==> core b = gain (core a) t y ==>
  (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==>
  part_run f act B j (memory v) u ==> (!q. part_owns B j q ==> memory u q = newest M h d q) ==>
  (!t q. part_owns B j q ==> d < t ==> t <= n ==> spans (M t) q ==> writer (M t) = 0 /\ owed a t) ==>
  held (reach_set B (UPDATE out j F)) (\q. if part_owns B j q then d else z q) 0 M n h b (gain (placed_on v (back_to B j u v)) t y)
proof
  intro; have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  cases ps
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have oo "owed b = owed a" { assumption }
  have cb "core b = gain (core a) t y" { assumption }
  have ri "rises a b" { assumption }; unfold_at ri [rises_def]
  have hh "held (reach_set B out) z 0 M n h a v" { assumption }
  have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { assumption }
  have low "!q. seen b q <= n" { assumption }
  have like "!t q. part_owns B j q ==> d < t ==> t <= n ==> spans (M t) q ==> writer (M t) = 0 /\ owed a t" { assumption }
  have mu "!q. part_owns B j q ==> memory u q = newest M h d q" { assumption }
  have pr "part_run f act B j (memory v) u" { assumption }
  have wk "word_ok B" { assumption }
  have offs "!q. ~word_byte B q ==> seen b q = seen a q" { assumption }
  have old "!q. reach_set B (UPDATE out j F) q ==> ~part_owns B j q ==> reach_set B out q /\ seen b q = seen a q"
  { intro; have r "reach_set B out q" { apply reach_more "B" "out" "j" >> assumption }; split { assumption } { apply offs; apply reach_not_word "B" "out" >> assumption } }
  unfold [held_def]; conjs
  { rewrite [cb, shed_gain, shed_gain, placed_shed, sv] }
  { intro; by_cases "part_owns B j q"
    { have po "part_owns B j q" { assumption }; simp [po]
      { rewrite [gain_memory, placed_memory]
        have c "back_to B j u v q = memory u q \/ ~part_owns B j q" { apply back_part "f" "act"; assumption }
        have e1 "back_to B j u v q = memory u q" { cases c { assumption } { absurd } }
        have e2 "memory u q = newest M h d q" { apply mu; assumption }
        have e3 "newest M h (later d (seen b q)) q = newest M h d q"
        { apply newest_same { apply later_left }
          { intro; have tn "t' <= n" { note s1 low "q"; have lm "later d (seen b q) <= n" { apply later_most >> assumption }; arith }
            have k "writer (M t') = 0 /\ owed a t'" { apply like "t'" "q" >> assumption }; cases k
            have ob "owed b t'" { rewrite [oo]; assumption }; have lt "seen b q < t'" { apply K >> assumption }
            have lo "t' <= d \/ t' <= seen b q" { apply later_or; assumption }; cases lo >> arith } }
        rewrite [e1, e2, e3] } }
    { have np "~part_owns B j q" { assumption }; have o "reach_set B out q /\ seen b q = seen a q" { apply old >> assumption }; cases o
      have eb "seen b q = seen a q" { assumption }
      have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "reach_set B out" "z" "0" "M" "n" "h" "a" "v" >> assumption }
      have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "reach_set B out" "z" "0" "M" "n" >> assumption }
      cases fl; simp [np]; conjs { arith } { arith }
      { rewrite [gain_memory, placed_memory]; have nw "~part_writes B j q" { intro; have yes "part_owns B j q" { unfold [part_owns_def]; apply own_right; assumption }; absurd }
        unfold [back_to_def]; simp [nw]; rewrite [mm, eb] } } }
  { rewrite [oo]; assumption }
  { intro; by_cases "part_owns B j q"
    { have po "part_owns B j q" { assumption }; have lt "d < t'" { have x "(if part_owns B j q then d else z q) < t'" { assumption }; simp_at x [po]; assumption }
      have k "writer (M t') = 0 /\ owed a t'" { apply like "t'" "q" >> assumption }; cases k; split { assumption } { left; rewrite [oo]; assumption } }
    { have np "~part_owns B j q" { assumption }; have lt "z q < t'" { have x "(if part_owns B j q then d else z q) < t'" { assumption }; simp_at x [np]; assumption }
      have o "reach_set B out q /\ seen b q = seen a q" { apply old >> assumption }; cases o; have eb "seen b q = seen a q" { assumption }
      rewrite [oo, eb]; apply held_notes "reach_set B out" "z" "0" "M" "n" "h" "a" "v" >> assumption } }
qed

theorem lead_word: !f act B M e n h a v out gave b L l o j t x. lead f act B M e n h a v out gave ==>
  moves o f act h 0 M n a b L l ==> (!t q. owed b t ==> spans (L t) q ==> seen b q < t) ==>
  child B j ==> out j ==> asks_word act v x t ==> bank v x = done_at B j ==>
  L = M /\ l = n /\ owed b = owed a /\
  ((?w. lead f act B M e n h b w out gave /\ turn f act B v out gave w out gave /\ (!q. memory w q = memory v q)) \/
   (?d w. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b /\ lead f act B M e n h b w (UPDATE out j F) gave /\
     turn f act B v out gave w (UPDATE out j F) gave /\ (!i q. out i ==> ~(i = j) ==> part_owns B i q ==> memory w q = memory v q)))
proof
  intro; have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have aw "asks_word act v x t" { assumption }; unfold_at aw [asks_word_def, pc]
  have m1 "load_first 8 d t x h 0 M n a b /\ L = M /\ l = n" { apply moves_first "o" "f" "act" >> assumption }
  have bx "bank (core a) x = done_at B j" { have z "bank v x = done_at B j" { assumption }; unfold_at z [bk]; assumption }
  cases m1; cases ps; have lm "L = M" { assumption }
  have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { have z "!t q. owed b t ==> spans (L t) q ==> seen b q < t" { assumption }; unfold_at z [lm]; assumption }
  have wo "word_of B (bank (core a) x)" { unfold [word_of_def]; exists "j"; split { assumption } { right; assumption } }
  obtain "?y. y < WORD /\ core b = gain (core a) t y /\ (!q. ~word_byte B q ==> seen b q = seen a q) /\ rises a b /\ owed b = owed a /\ found B M e n 0 b (bank (core a) x) y" { apply word_read "B" "M" "e" "n" "h" "0" "a" "b" "d" "t" "x" >> assumption }
  have cb "core b = gain (core a) t y" { assumption }
  have oo "owed b = owed a" { assumption }
  have wk "word_ok B" { assumption }
  have offs "!q. ~word_byte B q ==> seen b q = seen a q" { assumption }
  have low "!q. seen b q <= n" { apply first_low "8" "d" "t" "x" "h" "0" "M" "n" "a" "b" >> assumption }
  have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have hh "held (reach_set B out) z 0 M n h a v" { assumption }
  conjs { assumption } { assumption } { assumption }
  by_cases "y = number B j"
  { right; have yn "y = number B j" { assumption }
    have fo "found B M e n 0 b (bank (core a) x) y" { assumption }; unfold_at fo [found_def]
    have fo2 "!j. child B j ==> y = number B j ==> (bank (core a) x = start_at B j ==> ?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b)) /\ (bank (core a) x = done_at B j ==> ?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b))" { assumption }
    have r "(bank (core a) x = start_at B j ==> ?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b)) /\ (bank (core a) x = done_at B j ==> ?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b))" { apply fo2 >> assumption }
    obtain "?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b)" { cases r; have g "bank (core a) x = done_at B j ==> ?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b)" { assumption }; apply g; assumption }
    have dn "done_note B M j s" { assumption }
    have di "writer (M s) = j /\ spans (M s) = cell 8 (done_at B j) /\ load 8 (carries (M s)) (done_at B j) = number B j" { apply done_is; assumption }
    have nz "~(j = 0)" { apply child_not "B"; assumption }
    have fr "foreign M 0 s" { cases di; have wj "writer (M s) = j" { assumption }; unfold [foreign_def]; rewrite [wj]; split { arith } { assumption } }
    have fl "s <= rfloor b /\ s <= wfloor b" { have g "foreign M 0 s ==> s <= rfloor b /\ s <= wfloor b" { assumption }; apply g; assumption }
    cases fl
    have g2 "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
    have cm "came f act B M n h j (memory v) a s" { apply g2 >> assumption }; unfold_at cm [came_def]
    have bt "back_to B j u v = (\q. if part_writes B j q then memory u q else memory v q)" { ext; unfold [back_to_def]; simp }
    have hn "held (reach_set B (UPDATE out j F)) (\q. if part_owns B j q then s else z q) 0 M n h b (gain (placed_on v (back_to B j u v)) t y)"
    { apply held_take "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "z" "s" "j" "t" "u" "y" >> assumption }
    exists "s"; exists "gain (placed_on v (back_to B j u v)) t y"; conjs { assumption } { assumption } { assumption } { assumption }
    { unfold [lead_def]; conjs { assumption } { assumption } { assumption }
      { have td "tidy B M e n 0 a" { assumption }; unfold_at td [tidy_def]; unfold [tidy_def]; rewrite [oo]; assumption }
      { rewrite [oo]; assumption }
      { assumption }
      { exists "\q. if part_owns B j q then s else z q"; assumption }
      { intro; have o1 "UPDATE out j F j'" { assumption }; unfold_at o1 [set_false]; have g "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }; apply g; assumption }
      { rewrite [oo]; assumption }
      { assumption }
      { intro; have o1 "UPDATE out j F j'" { assumption }; unfold_at o1 [set_false]
        have c "came f act B M n h j' (memory v) a t'" { apply g2 >> assumption }
        have ap "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
        apply came_over "f" "act" "B" "M" "n" "h" "j'" "memory v" "memory (gain (placed_on v (back_to B j u v)) t y)" "a" "b" "t'" { assumption }
        { intro; rewrite [gain_memory, placed_memory]; have nw "~part_writes B j q" { intro; have ne "~(j = j')" { intro; have e1 "j' = j" { have z "j = j'" { assumption }; rewrite [z] }; absurd }; have no "~part_owns B j' q" { apply ap "j" "j'" >> assumption }; absurd }
          unfold [back_to_def]; simp [nw] }
        { rewrite [oo]; intro; absurd } }
      { intro; have o1 "UPDATE out j F i" { assumption }; have o2 "UPDATE out j F j'" { assumption }; unfold_at o1 [set_false]; unfold_at o2 [set_false]
        have ap "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
        have no "~part_owns B j' q" { apply ap "i" "j'" >> assumption }; absurd } }
    { rewrite [yn, bt]; unfold [turn_def]; right; right; right; right; exists "j"; exists "t"; exists "x"; exists "u"; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { simp } { simp } { simp } }
    { intro; rewrite [gain_memory, placed_memory]
      have ap "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
      have nw "~part_writes B j q" { intro; have ne "~(j = i)" { intro; have e1 "i = j" { have z "j = i" { assumption }; rewrite [z] }; absurd }; have no "~part_owns B i q" { apply ap "j" "i" >> assumption }; absurd }
      unfold [back_to_def]; simp [nw] } }
  { left; exists "gain v t y"; conjs
    { apply lead_same "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "gain v t y" "z" { assumption }
      { apply held_shift "reach_set B out" "z" "0" "M" "n" "h" "a" "v" { assumption } { assumption } { intro; apply offs; apply reach_not_word "B" "out" >> assumption } { assumption } { rewrite [cb, shed_gain, shed_gain, sv] } { intro; rewrite [gain_memory] } }
      { assumption } { intro; rewrite [gain_memory] } { rewrite [oo]; intro; assumption } { rewrite [oo]; intro; absurd } }
    { unfold [turn_def]; right; right; right; left; exists "j"; exists "t"; exists "x"; exists "y"; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { simp } { simp } { simp } }
    { intro; rewrite [gain_memory] } }
qed
