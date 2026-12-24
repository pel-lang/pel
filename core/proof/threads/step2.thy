theorem gives_out: !f act B P Q M e n h X v out gave m j s. gang f act B P Q M e n h X v out gave m ==> child B j ==>
  busy f act B (P j) (Q j) M e n h v out gave j (X j) (m j) ==> e < s ==> s <= n ==> start_note B M j s ==>
  gave j /\ out j /\ !q. part_owns B j q ==> m j q = memory v q
proof
  intro; unfold_at h1 [gang_def]
  have gj "gave j" { apply start_gave "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave" "j" "s" >> assumption }
  have bz "busy f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }; unfold_at bz [busy_def]
  have g "gave j ==> out j /\ !q. part_owns B j q ==> m j q = memory v q" { assumption }
  have r "out j /\ !q. part_owns B j q ==> m j q = memory v q" { apply g; assumption }; cases r; conjs >> assumption
qed

theorem busy_step: !f act B P Q M e n h v out gave j a b g. busy f act B P Q M e n h v out gave j a g ==>
  waiting f act B P Q M e n h j g b \/ working f act B Q M e n h j g b ==> busy f act B P Q M e n h v out gave j b g
proof intro; unfold_at h1 [busy_def]; unfold [busy_def]; conjs >> assumption qed

theorem gang_still: !f act B P Q M e n h X v out gave m i b. gang f act B P Q M e n h X v out gave m ==> child B i ==>
  crew f act B (P i) (Q i) M e n h v out gave i b (m i) ==> gang f act B P Q M e n h (UPDATE X i b) v out gave m
proof
  intro; unfold_at h1 [gang_def]; have nz "~(i = 0)" { apply child_not "B"; assumption }
  have z "UPDATE X i b 0 = X 0" { apply update_off; arith }
  unfold [gang_def]; rewrite [z]; conjs { assumption } { assumption }
  { intro; by_cases "j = i" { have ji "j = i" { assumption }; rewrite [ji, update_at]; assumption }
    { have e1 "UPDATE X i b j = X j" { apply update_off; assumption }; rewrite [e1]
      have g "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }; apply g; assumption } }
qed

theorem fit_grow: !B M L e n (a:self) out. (!t. owed a t ==> t <= n) ==> (!t. t <= n ==> L t = M t) ==>
  (!t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d) ==>
  !t q. owed a t ==> spans (L t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B L j d
proof
  intro; have tn "t <= n" { apply h1; assumption }; have sm "L t = M t" { apply h2; assumption }
  have sp "spans (M t) q" { have z "spans (L t) q" { assumption }; unfold_at z [sm]; assumption }
  have r "all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { apply h3 >> assumption }
  cases r; split { assumption }
  { intro; have g "!j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }
    obtain "?d. e < d /\ d < t /\ done_note B M j d" { apply g >> assumption }
    have e1 "done_note B L j d = done_note B M j d" { apply done_same; apply h2; arith }
    exists "d"; rewrite [e1]; conjs >> assumption }
qed

theorem gang_done: !f act B P Q M L e n h X v out gave m i b s u. gang f act B P Q M e n h X v out gave m ==> child B i ==>
  busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i) ==>
  (!t. t <= n ==> L t = M t) ==> done_note B L i (n + 1) ==>
  e < s ==> s <= n ==> start_note B M i s ==> held (part_owns B i) (\q. s) i M n h (X i) u ==> part_run f act B i (m i) u ==>
  owed b = owed (X i) ==> (!t. ~owed b t) ==> Q i (shed (core b)) ==> (!q. seen b q <= n + 1) ==>
  gang f act B P Q L e (n + 1) h (UPDATE X i b) v out gave m
proof
  intro; have gg "gang f act B P Q M e n h X v out gave m" { assumption }; unfold_at gg [gang_def]
  have ld "lead f act B M e n h (X 0) v out gave" { assumption }
  have fit "!t q. owed (X 0) t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }
  have kids "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
  have same "!t. t <= n ==> L t = M t" { assumption }
  have dn "done_note B L i (n + 1)" { assumption }
  have sn "start_note B M i s" { assumption }
  have oo "owed b = owed (X i)" { assumption }
  have free "!t. ~owed b t" { assumption }
  have nz "~(i = 0)" { apply child_not "B"; assumption }
  have di "writer (L (n + 1)) = i /\ spans (L (n + 1)) = cell 8 (done_at B i) /\ load 8 (carries (L (n + 1))) (done_at B i) = number B i" { apply done_is; assumption }
  cases di; have wr "writer (L (n + 1)) = i" { assumption }; have sp "spans (L (n + 1)) = cell 8 (done_at B i)" { assumption }
  have word "!q. spans (L (n + 1)) q ==> word_byte B q" { intro; have z "spans (L (n + 1)) q" { assumption }; unfold_at z [sp]; unfold [word_byte_def]; exists "i"; split { assumption } { right; assumption } }
  have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 (X 0) /\ (!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen (X 0) q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave"; assumption }
  cases ps; have wk "word_ok B" { assumption }
  have ld1 "lead f act B M e n h (X 0) v out gave" { assumption }; unfold_at ld1 [lead_def]
  have apart "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }
  have go "gave i /\ out i /\ !q. part_owns B i q ==> m i q = memory v q" { apply gives_out "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "i" "s" >> assumption }
  cases go; have mi "!q. part_owns B i q ==> m i q = memory v q" { assumption }
  have ai "child B i /\ gave i /\ !q. part_owns B i q ==> ~word_byte B q" { apply apart; assumption }; cases ai
  have noword "!q. part_owns B i q ==> ~word_byte B q" { assumption }
  have cm "came f act B L (n + 1) h i (memory v) (X 0) (n + 1)"
  { obtain "?w. part_run f act B i (memory v) w /\ (!q. part_owns B i q ==> memory w q = memory u q)" { apply run_over "f" "act" "B" "i" "m i" "memory v" "u" { assumption } { intro; have e1 "m i q = memory v q" { apply mi; assumption }; rewrite [e1] } }
    unfold [came_def]; exists "w"; conjs { assumption }
    { intro; have e1 "memory w q = memory u q" { have g "!q. part_owns B i q ==> memory w q = memory u q" { assumption }; apply g; assumption }
      have hu "held (part_owns B i) (\q. s) i M n h (X i) u" { assumption }
      have e2 "memory u q = newest M h (later s (seen (X i) q)) q" { apply held_memory "part_owns B i" "\q. s" "i" "M" "n" >> assumption }
      have sx "seen (X i) q <= n" { apply held_seen "part_owns B i" "\q. s" "i" "M" "n" "h" "X i" "u" >> assumption }
      have e3 "newest M h n q = newest M h (later s (seen (X i) q)) q"
      { apply newest_same { apply later_most >> assumption }
        { intro; intro; note l1 later_left "s" "seen (X i) q"; note l2 later_right "s" "seen (X i) q"
          have k "writer (M t) = i /\ (owed (X i) t \/ t <= seen (X i) q)" { apply held_notes "part_owns B i" "\q. s" "i" "M" "n" "h" "X i" "u" >> { assumption | arith } }
          cases k; have o "owed (X i) t \/ t <= seen (X i) q" { assumption }; cases o { have yes "owed b t" { rewrite [oo]; assumption }; have no "~owed b t" { apply free }; absurd } { arith } } }
      have e4 "newest L h n q = newest M h n q" { apply newest_before; assumption }
      have e5 "newest L h (n + 1) q = newest L h n q" { apply newest_same { arith } { intro; intro; have tn "t = n + 1" { arith }; have z "spans (L t) q" { assumption }; unfold_at z [tn]; have yes "word_byte B q" { apply word; assumption }; have no "~word_byte B q" { apply noword; assumption }; absurd } }
      rewrite [e1, e2, e5, e4, e3] }
    { intro; arith } }
  have nz0 "UPDATE X i b 0 = X 0" { apply update_off; arith }
  unfold [gang_def]; rewrite [nz0]; conjs
  { apply lead_grow "f" "act" "B" "M" "L" "e" "n" "h" "X 0" "v" "out" "gave" "i" { assumption } { assumption } { assumption } { assumption }
    { intro; intro; have yes "word_byte B q" { apply word; assumption }; have no "~word_byte B q" { apply reach_not_word "B" "out" >> assumption }; absurd }
    { intro; assumption }
    { intro; split { assumption } { intro; assumption } }
    { intro; intro; have yes "word_byte B q" { apply word; assumption }; have aj "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply apart; assumption }; cases aj
      have g "!q. part_owns B j q ==> ~word_byte B q" { assumption }; have no "~word_byte B q" { apply g; assumption }; absurd } }
  { apply fit_grow "B" "M" "L" "e" "n" { intro; have g "!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0" { assumption }; have r "t <= n /\ writer (M t) = 0" { apply g; assumption }; cases r; assumption } { assumption } { assumption } }
  { intro; by_cases "j = i"
    { have ji "j = i" { assumption }; rewrite [ji, update_at]
      have ci "crew f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { apply kids; assumption }; unfold_at ci [crew_def]
      unfold [crew_def]; conjs
      { apply ground_after "B" "L" "e" "n + 1" "h" "i" "X i"
        { apply ground_grow "B" "M" { assumption } { assumption } { intro; exists "i"; split { assumption } { right; assumption } }
          { intro; have no "~done_note B L i (n + 1)" { apply start_or_done "B" "L" "i" "i" >> assumption }; absurd } }
        { assumption } }
      { assumption }
      { right; assumption } }
    { have e1 "UPDATE X i b j = X j" { apply update_off; assumption }; rewrite [e1]
      apply crew_other "f" "act" "B" "P j" "Q j" "M" { apply kids; assumption } { assumption } { assumption } { rewrite [wr]; arith }
      { intro; have no "~done_note B L i (n + 1)" { apply start_or_done "B" "L" "j" "i" >> assumption }; absurd }
      { intro; exists "i"; split { assumption } { right; assumption } }
      { intro; intro; have yes "word_byte B q" { apply word; assumption }; absurd } } }
qed

theorem gang_child: !f act B P Q M e n h X v out gave m i b L l. gang f act B P Q M e n h X v out gave m ==>
  (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==> child B i ==>
  moves F f act h i M n (X i) b L l ==> honest f act h i b L l ==>
  gang f act B P Q L e l h (UPDATE X i b) v out gave m
proof
  intro; have gg "gang f act B P Q M e n h X v out gave m" { assumption }; unfold_at gg [gang_def]
  have kids "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
  have wl "waits f act B i (P i) /\ leaves_alone f act (Q i)" { apply h2; assumption }; cases wl
  have ci "crew f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { apply kids; assumption }; unfold_at ci [crew_def]
  have gr "ground B M e n h i (X i)" { assumption }
  have low "!t. owed (X i) t ==> t <= n" { intro; have r "t <= n /\ writer (M t) = i" { apply ground_owed "B" "M" "e" "n" "h" "i" "X i" >> assumption }; cases r; assumption }
  have sl "!q. seen b q <= l" { apply moves_low "F" "f" "act" "h" "i" "M" "n" "X i" "b" "L" "l" >> assumption }
  have K "!t q. owed b t ==> spans (L t) q ==> seen b q < t" { apply honest_ahead "F" "f" "act" "h" "i" "M" "n" "X i" "b" "L" "l" >> assumption }
  have c "busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i) \/ Q i (shed (core (X i)))" { assumption }
  cases c
  { have bz "busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { assumption }; unfold_at bz [busy_def]
    have two "waiting f act B (P i) (Q i) M e n h i (m i) (X i) \/ working f act B (Q i) M e n h i (m i) (X i)" { assumption }
    cases two
    { have r "L = M /\ l = n /\ owed b = owed (X i) /\ (waiting f act B (P i) (Q i) M e n h i (m i) b \/ working f act B (Q i) M e n h i (m i) b)" { apply waiting_moves "f" "act" "B" "P i" "Q i" "M" "e" "n" "h" "i" "m i" "X i" "F" >> assumption }
      cases r; have lm "L = M" { assumption }; have ln "l = n" { assumption }; have oo "owed b = owed (X i)" { assumption }; unfold_at sl [ln]
      rewrite [lm, ln]; apply gang_still { assumption } { assumption }
      { unfold [crew_def]; conjs { apply ground_after "B" "M" "e" "n" "h" "i" "X i" >> assumption } { assumption } { left; apply busy_step "f" "act" "B" "P i" "Q i" "M" "e" "n" "h" "v" "out" "gave" "i" "X i" >> assumption } } }
    { have r "(L = M /\ l = n /\ working f act B (Q i) M e n h i (m i) b /\ (!t. owed b t ==> owed (X i) t) /\ (!t q. owed (X i) t ==> ~owed b t ==> spans (M t) q ==> part_writes B i q)) \/ (Q i (shed (core b)) /\ owed b = owed (X i) /\ l = n + 1 /\ (?g. L = UPDATE M (n + 1) (Note i (cell 8 (done_at B i)) g)) /\ done_note B L i (n + 1) /\ ?s v. e < s /\ s <= n /\ start_note B M i s /\ held (part_owns B i) (\q. s) i M n h (X i) v /\ part_run f act B i (m i) v)" { apply working_moves "f" "act" "B" "Q i" "M" "e" "n" "h" "i" "m i" "X i" "F" >> assumption }
      cases r
      { have lm "L = M" { assumption }; have ln "l = n" { assumption }; unfold_at sl [ln]
        have wo "working f act B (Q i) M e n h i (m i) (X i)" { assumption }; unfold_at wo [working_def]
        rewrite [lm, ln]; apply gang_still { assumption } { assumption }
        { unfold [crew_def]; conjs
          { apply ground_less "B" "M" "e" "n" "h" "i" "X i" { assumption } { assumption }
            { intro; have pw "part_writes B i q" { have g "!t q. owed (X i) t ==> ~owed b t ==> spans (M t) q ==> part_writes B i q" { assumption }; apply g "t" "q" >> assumption }
              have po "part_owns B i q" { unfold [part_owns_def]; apply own_right; assumption }
              have no "~word_byte B q" { apply set_out_off "f" "act" "B" "Q i" "M" "h" "i" "m i" "s" >> assumption }; absurd } }
          { assumption }
          { left; apply busy_step "f" "act" "B" "P i" "Q i" "M" "e" "n" "h" "v" "out" "gave" "i" "X i" { assumption } { right; assumption } } } }
      { have ln "l = n + 1" { assumption }; have lu "L = UPDATE M (n + 1) (Note i (cell 8 (done_at B i)) g)" { assumption }; unfold_at sl [ln]
        have ho "honest f act h i b L l" { assumption }
        have free "!t. ~owed b t" { apply finished_fit "f" "act" "Q i" "L" "l" "h" "i" >> assumption }
        rewrite [ln]; apply gang_done "f" "act" "B" "P" "Q" "M" "L" "e" "n" "h" "X" "v" "out" "gave" "m" "i" "b" "s" "v'" { assumption } { assumption } { assumption } { intro; rewrite [lu]; apply update_off; arith } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } } } }
  { have r "Q i (shed (core b)) /\ owed b = owed (X i) /\ L = M /\ l = n /\ rises (X i) b" { apply finished_moves "f" "act" "Q i" "F" "h" "i" "M" "n" >> assumption }
    cases r; have lm "L = M" { assumption }; have ln "l = n" { assumption }; unfold_at sl [ln]
    rewrite [lm, ln]; apply gang_still { assumption } { assumption }
    { unfold [crew_def]; conjs { apply ground_after "B" "M" "e" "n" "h" "i" "X i" >> assumption } { assumption } { right; assumption } } }
qed
