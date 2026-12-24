theorem gang_parent_promise: !f act B P Q Stop M e n h X v out gave m b L. gang f act B P Q M e n h X v out gave m ==>
  decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> intends 0 (X 0) M n b L ==> honest f act h 0 b L (n + 1) ==>
  gang f act B P Q L e (n + 1) h (UPDATE X 0 b) v out gave m
proof
  intro; have gg "gang f act B P Q M e n h X v out gave m" { assumption }; unfold_at gg [gang_def]
  have ld "lead f act B M e n h (X 0) v out gave" { assumption }
  have kids "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
  have l2 "lead f act B L e (n + 1) h b v out gave" { apply lead_promise "f" "act" "B" "M" "e" "n" "h" "X 0" >> assumption }
  have fit2 "!t q. owed b t ==> spans (L t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B L j d" { apply parent_fit "f" "act" "B" "Q" "Stop" "L" "e" "n + 1" "h" "b" "v" "out" "gave" >> assumption }
  have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = 0 /\ (!t. owed b t <=> owed (X 0) t \/ t = n + 1) /\ core b = core (X 0) /\ seen b = seen (X 0) /\ rfloor b = rfloor (X 0) /\ wfloor b = wfloor (X 0) /\ wpast b = wpast (X 0)" { apply intends_is; assumption }
  cases i1
  have same "!t. t <= n ==> L t = M t" { assumption }
  have wr "writer (L (n + 1)) = 0" { assumption }
  have ow "owed b (n + 1)" { have g "!t. owed b t <=> owed (X 0) t \/ t = n + 1" { assumption }; rewrite [g]; right; simp }
  have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 (X 0) /\ (!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen (X 0) q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave"; assumption }
  cases ps; have wk "word_ok B" { assumption }
  have noword "!q. spans (L (n + 1)) q ==> ~word_byte B q" { intro; have r "all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < n + 1 /\ done_note B L j d" { apply fit2 "n + 1" "q" >> assumption }; cases r; have no "~word_byte B q" { apply write_not_word >> assumption }; absurd }
  unfold [gang_def]; rewrite [update_at]; conjs { assumption } { assumption }
  { intro; have nz "~(j = 0)" { apply child_not "B"; assumption }
    have e1 "UPDATE X 0 b j = X j" { apply update_off; assumption }; rewrite [e1]
    apply crew_other "f" "act" "B" "P j" "Q j" "M" { apply kids; assumption } { assumption } { assumption } { rewrite [wr]; arith }
    { intro; have si "writer (L (n + 1)) = 0 /\ spans (L (n + 1)) = cell 8 (start_at B j) /\ load 8 (carries (L (n + 1))) (start_at B j) = number B j" { apply start_is; assumption }
      cases si; have sp "spans (L (n + 1)) = cell 8 (start_at B j)" { assumption }
      have x "spans (L (n + 1)) (start_at B j)" { rewrite [sp]; apply cell_first }
      have no "~word_byte B (start_at B j)" { apply noword; assumption }
      have yes "word_byte B (start_at B j)" { apply start_cell "B" "j" { assumption } { apply cell_first } }; absurd }
    { intro; have no "~word_byte B q" { apply noword; assumption }; absurd }
    { intro; intro
      have go "gave j /\ out j /\ !q. part_owns B j q ==> m j q = memory v q" { apply gives_out "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "j" "s" >> assumption }
      cases go
      have r "all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < n + 1 /\ done_note B L j d" { apply fit2 "n + 1" "q" >> assumption }
      cases r; have g "!j. out j ==> part_owns B j q ==> ?d. e < d /\ d < n + 1 /\ done_note B L j d" { assumption }
      obtain "?d. e < d /\ d < n + 1 /\ done_note B L j d" { apply g >> assumption }
      have dl "d <= n" { arith }
      have ed "done_note B L j d = done_note B M j d" { apply done_same; apply same; assumption }; have z "done_note B L j d" { assumption }; unfold_at z [ed]
      have bz "busy f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }; unfold_at bz [busy_def]
      have g0 "!t. e < t ==> t <= n ==> ~done_note B M j t" { assumption }; have no "~done_note B M j d" { apply g0 >> assumption }; absurd } }
qed

theorem gang_child_promise: !f act B P Q M e n h X v out gave m i b L. gang f act B P Q M e n h X v out gave m ==>
  (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==> child B i ==>
  intends i (X i) M n b L ==> honest f act h i b L (n + 1) ==>
  gang f act B P Q L e (n + 1) h (UPDATE X i b) v out gave m
proof
  intro; have gg "gang f act B P Q M e n h X v out gave m" { assumption }; unfold_at gg [gang_def]
  have ld "lead f act B M e n h (X 0) v out gave" { assumption }
  have fit "!t q. owed (X 0) t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }
  have kids "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
  have wl "waits f act B i (P i) /\ leaves_alone f act (Q i)" { apply h2; assumption }; cases wl
  have nz "~(i = 0)" { apply child_not "B"; assumption }
  have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = i /\ (!t. owed b t <=> owed (X i) t \/ t = n + 1) /\ core b = core (X i) /\ seen b = seen (X i) /\ rfloor b = rfloor (X i) /\ wfloor b = wfloor (X i) /\ wpast b = wpast (X i)" { apply intends_is; assumption }
  cases i1
  have same "!t. t <= n ==> L t = M t" { assumption }
  have wr "writer (L (n + 1)) = i" { assumption }
  have cc "core b = core (X i)" { assumption }
  have ss "seen b = seen (X i)" { assumption }
  have owe "!t. owed b t <=> owed (X i) t \/ t = n + 1" { assumption }
  have ow "owed b (n + 1)" { rewrite [owe]; right; simp }
  have ci "crew f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { apply kids; assumption }; unfold_at ci [crew_def]
  have gr "ground B M e n h i (X i)" { assumption }
  have g2 "ground B L e (n + 1) h i b" { apply ground_promise "B" "M" "e" "n" "h" "i" "X i" >> assumption }
  have c "busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i) \/ Q i (shed (core (X i)))" { assumption }
  have nos "!j. ~start_note B L j (n + 1)" { intro; intro; have si "writer (L (n + 1)) = 0 /\ spans (L (n + 1)) = cell 8 (start_at B j) /\ load 8 (carries (L (n + 1))) (start_at B j) = number B j" { apply start_is; assumption }; cases si; arith }
  cases c
  { have bz0 "busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { assumption }
    have bz "busy f act B (P i) (Q i) M e n h v out gave i (X i) (m i)" { assumption }; unfold_at bz [busy_def]
    have nodone "!t. e < t ==> t <= n ==> ~done_note B M i t" { assumption }
    have two "waiting f act B (P i) (Q i) M e n h i (m i) (X i) \/ working f act B (Q i) M e n h i (m i) (X i)" { assumption }
    have two2 "waiting f act B (P i) (Q i) L e (n + 1) h i (m i) b \/ working f act B (Q i) L e (n + 1) h i (m i) b"
    { cases two
      { left; apply waiting_grow "f" "act" "B" "P i" "Q i" "M" "L" "e" "n" "h" "i" "m i" "X i" { assumption } { assumption } { apply nos } { assumption } { assumption } { intro; rewrite [owe]; left; assumption } { intro; split >> assumption } }
      { right; apply working_promise "f" "act" "B" "Q i" "M" "e" "n" "h" "i" "m i" "X i" >> assumption } }
    have cf "!t q. owed b t ==> spans (L t) q ==> part_writes B i q /\ ?s. e < s /\ s < t /\ start_note B L i s" { apply child_fit "f" "act" "B" "P i" "Q i" "L" "e" "n + 1" "h" "i" "m i" "b" >> assumption }
    have mine "!q. spans (L (n + 1)) q ==> part_writes B i q /\ out i /\ ~word_byte B q"
    { intro; have r "part_writes B i q /\ ?s. e < s /\ s < n + 1 /\ start_note B L i s" { apply cf "n + 1" "q" >> assumption }
      cases r; have sl "s <= n" { arith }; have es "start_note B L i s = start_note B M i s" { apply start_same; apply same; assumption }; have z "start_note B L i s" { assumption }; unfold_at z [es]
      have go "gave i /\ out i /\ !q. part_owns B i q ==> m i q = memory v q" { apply gives_out "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "i" "s" >> assumption }
      cases go; have po "part_owns B i q" { unfold [part_owns_def]; apply own_right; assumption }
      have nw "~word_byte B q" { apply busy_off "f" "act" "B" "P i" "Q i" "M" "e" "n" "h" "v" "out" "gave" "i" "X i" "m i" "s" >> assumption }
      conjs >> assumption }
    have nod "~done_note B L i (n + 1)"
    { intro; have di "writer (L (n + 1)) = i /\ spans (L (n + 1)) = cell 8 (done_at B i) /\ load 8 (carries (L (n + 1))) (done_at B i) = number B i" { apply done_is; assumption }
      cases di; have sp "spans (L (n + 1)) = cell 8 (done_at B i)" { assumption }
      have x "spans (L (n + 1)) (done_at B i)" { rewrite [sp]; apply cell_first }
      have r "part_writes B i (done_at B i) /\ out i /\ ~word_byte B (done_at B i)" { apply mine; assumption }; cases r
      have yes "word_byte B (done_at B i)" { unfold [word_byte_def]; exists "i"; split { assumption } { right; apply cell_first } }; absurd }
    have ld1 "lead f act B M e n h (X 0) v out gave" { assumption }; unfold_at ld1 [lead_def]
    have ap "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
    have away "!j q. ~(j = i) ==> out j ==> spans (L (n + 1)) q ==> ~part_owns B j q"
    { intro; have r "part_writes B i q /\ out i /\ ~word_byte B q" { apply mine; assumption }; cases r; have ne "~(i = j)" { intro; have e1 "j = i" { have z "i = j" { assumption }; rewrite [z] }; absurd }
      have no "~part_owns B j q" { apply ap "i" "j" >> assumption }; absurd }
    have nz0 "UPDATE X i b 0 = X 0" { apply update_off; arith }
    unfold [gang_def]; rewrite [nz0]; conjs
    { apply lead_grow "f" "act" "B" "M" "L" "e" "n" "h" "X 0" "v" "out" "gave" "i" { assumption } { assumption } { assumption } { assumption }
      { intro; intro; have r "part_writes B i q /\ out i /\ ~word_byte B q" { apply mine; assumption }; cases r
        have ro "reach_set B out q" { assumption }; unfold_at ro [reach_set_def, own_def]; have ro2 "may_see B out q \/ may_set B out q" { assumption }; cases ro2
        { have ms "may_see B out q" { assumption }; unfold_at ms [may_see_def]; have y "!j. out j ==> ~part_writes B j q" { assumption }; have no "~part_writes B i q" { apply y; assumption }; absurd }
        { have no "~part_owns B i q" { apply set_not_part "B" "out" >> assumption }; have yes "part_owns B i q" { unfold [part_owns_def]; apply own_right; assumption }; absurd } }
      { intro; have r "part_writes B i q /\ out i /\ ~word_byte B q" { apply mine; assumption }; cases r; absurd }
      { intro; absurd }
      { intro; intro; by_cases "j = i"
        { have ji "j = i" { assumption }; have z "done_note B M j d" { assumption }; unfold_at z [ji]; have no "~done_note B M i d" { apply nodone >> assumption }; absurd }
        { have no "~part_owns B j q" { apply away "j" "q" >> assumption }; absurd } } }
    { apply fit_grow "B" "M" "L" "e" "n" { intro; have g "!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0" { assumption }; have r "t <= n /\ writer (M t) = 0" { apply g; assumption }; cases r; assumption } { assumption } { assumption } }
    { intro; by_cases "j = i"
      { have ji "j = i" { assumption }; rewrite [ji, update_at]; unfold [crew_def]; conjs { assumption }
        { intro; rewrite [ss]; have g "!q. seen (X i) q <= n" { assumption }; note k g "q"; arith }
        { left; unfold [busy_def]; conjs { assumption } { assumption }
          { intro; by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; have z "done_note B L i t" { assumption }; unfold_at z [tn]; absurd }
            { have tl "t <= n" { arith }; have ed "done_note B L i t = done_note B M i t" { apply done_same; apply same; assumption }; have z "done_note B L i t" { assumption }; unfold_at z [ed]
              have no "~done_note B M i t" { apply nodone >> assumption }; absurd } } } }
      { have ne "~(j = i)" { assumption }; have e1 "UPDATE X i b j = X j" { apply update_off; assumption }; rewrite [e1]
        apply crew_other "f" "act" "B" "P j" "Q j" "M" { apply kids; assumption } { assumption } { assumption } { rewrite [wr]; arith } { apply nos }
        { intro; have r "part_writes B i q /\ out i /\ ~word_byte B q" { apply mine; assumption }; cases r; absurd }
        { intro; intro
          have go "gave j /\ out j /\ !q. part_owns B j q ==> m j q = memory v q" { apply gives_out "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "j" "s" >> assumption }
          cases go; have no "~part_owns B j q" { apply away "j" "q" >> assumption }; absurd } } } }
  { have qb "Q i (shed (core b))" { rewrite [cc]; assumption }
    have free "!t. ~owed b t" { apply finished_fit "f" "act" "Q i" "L" "n + 1" "h" "i" >> assumption }
    have no "~owed b (n + 1)" { apply free }; absurd }
qed

theorem gang_late: !f act h c X M n Y N k. late f act h c X M n Y N k ==>
  !B P Q Stop e v out gave m. c = parts B ==> (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==>
    decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> gang f act B P Q M e n h X v out gave m ==>
    ?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2
proof
  apply late_induct
  { intro; exists "v"; exists "out"; exists "gave"; exists "m"; exists "B"; conjs { apply kin_same } { assumption } { assumption } }
  { intro
    have cp "c = parts B" { assumption }
    have kid "!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)" { assumption }
    have ih "!B P Q Stop e v out gave m. c = parts B ==> (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> gang f act B P Q L e l h (UPDATE X i b) v out gave m ==> ?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { assumption }
    have il "i < c" { assumption }
    by_cases "i = 0"
    { have i0 "i = 0" { assumption }
      have mv "moves F f act h i M n (X i) b L l" { assumption }; unfold_at mv [i0]
      have ho "honest f act h i b L l" { assumption }; unfold_at ho [i0]
      have ih0 "!B P Q Stop e v out gave m. c = parts B ==> (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> gang f act B P Q L e l h (UPDATE X 0 b) v out gave m ==> ?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { unfold_at ih [i0]; assumption }
      obtain "?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q L e l h (UPDATE X 0 b) w o2 g2 m2" { apply gang_parent "f" "act" "B" "P" "Q" "Stop" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "b" "L" "l" >> assumption }
      have cp2 "c = parts C" { have k1 "kin blank B C" { assumption }; unfold_at k1 [kin_def]; have k2 "parts C = parts B" { assumption }; rewrite [k2]; assumption }
      have kid2 "!j. child C j ==> waits f act C j (P j) /\ leaves_alone f act (Q j)"
      { intro; have ce "child C = child B" { apply kin_child "blank"; assumption }; have cj "child C j" { assumption }; unfold_at cj [ce]
        have r "waits f act B j (P j) /\ leaves_alone f act (Q j)" { apply kid; assumption }; cases r; split { apply kin_waits "f" "act" "blank" "B" >> assumption } { assumption } }
      obtain "?u o3 g3 m3 D. kin blank C D /\ soon f D (Stop D) u o3 g3 /\ gang f act D P Q N e k h Y u o3 g3 m3" { apply ih0 "C" "P" "Q" "Stop" "e" "w" "o2" "g2" "m2" >> assumption }
      exists "u"; exists "o3"; exists "g3"; exists "m3"; exists "D"; conjs { apply kin_trans "B" "C" >> assumption } { assumption } { assumption } }
    { have ci "child B i" { unfold [child_def]; split >> arith }
      have g2 "gang f act B P Q L e l h (UPDATE X i b) v out gave m" { apply gang_child "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "i" "b" "L" "l" >> assumption }
      apply ih "B" "P" "Q" "Stop" "e" "v" "out" "gave" "m" >> assumption } }
  { intro
    have cp "c = parts B" { assumption }
    have kid "!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)" { assumption }
    have ih "!B P Q Stop e v out gave m. c = parts B ==> (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> gang f act B P Q L e (n + 1) h (UPDATE X i b) v out gave m ==> ?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { assumption }
    have il "i < c" { assumption }
    have g2 "gang f act B P Q L e (n + 1) h (UPDATE X i b) v out gave m"
    { by_cases "i = 0"
      { have i0 "i = 0" { assumption }
        have it "intends i (X i) M n b L" { assumption }; unfold_at it [i0]
        have ho "honest f act h i b L (n + 1)" { assumption }; unfold_at ho [i0]
        rewrite [i0]; apply gang_parent_promise "f" "act" "B" "P" "Q" "Stop" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "b" "L" >> assumption }
      { have ci "child B i" { unfold [child_def]; split >> arith }
        apply gang_child_promise "f" "act" "B" "P" "Q" "M" "e" "n" "h" "X" "v" "out" "gave" "m" "i" "b" "L" >> assumption } }
    apply ih "B" "P" "Q" "Stop" "e" "v" "out" "gave" "m" >> assumption }
qed

theorem rest_owes: !f act h i a M n. honest f act h i a M n ==> act (counter (core a)) = Rest ==> !t. ~owed a t
proof
  intro; intro
  have la "leaves_alone f act (\s. act (counter s) = Rest)" { unfold [leaves_alone_def]; intro; left; assumption }
  have r0 "act (counter (shed (core a))) = Rest" { rewrite [shed_count]; assumption }
  have g "!t. ~owed a t" { apply finished_fit "f" "act" "\s. act (counter s) = Rest" "M" "n" "h" "i" >> assumption }
  have no "~owed a t" { apply g }; absurd
qed

theorem late_rest: !f act h c X M n Y N k. late f act h c X M n Y N k ==>
  (act (counter (core (X 0))) = Rest ==> !t. ~owed (X 0) t) ==> act (counter (core (Y 0))) = Rest ==> !t. ~owed (Y 0) t
proof
  apply late_induct
  { intro; have g "!t. ~owed (X 0) t" { apply h1; assumption }; have no "~owed (X 0) t" { apply g }; absurd }
  { intro; have pre "act (counter (core (X 0))) = Rest ==> !t. ~owed (X 0) t" { assumption }
    have g "!t. ~owed (Y 0) t"
    { apply h4
      { intro; have z "act (counter (core (UPDATE X i b 0))) = Rest" { assumption }; have w "owed (UPDATE X i b 0) t'" { assumption }
        by_cases "i = 0"
        { have i0 "i = 0" { assumption }; unfold_at z [i0, update_at]; unfold_at w [i0, update_at]
          have ho "honest f act h i b L l" { assumption }; unfold_at ho [i0]
          have g "!t. ~owed b t" { apply rest_owes "f" "act" "h" "0" "b" "L" "l" >> assumption }; have no "~owed b t'" { apply g }; absurd }
        { have e "UPDATE X i b 0 = X 0" { apply update_off; arith }; unfold_at z [e]; unfold_at w [e]
          have g "!t. ~owed (X 0) t" { apply pre; assumption }; have no "~owed (X 0) t'" { apply g }; absurd } }
      { assumption } }
    have no "~owed (Y 0) t" { apply g }; absurd }
  { intro; have pre "act (counter (core (X 0))) = Rest ==> !t. ~owed (X 0) t" { assumption }
    have g "!t. ~owed (Y 0) t"
    { apply h4
      { intro; have z "act (counter (core (UPDATE X i b 0))) = Rest" { assumption }; have w "owed (UPDATE X i b 0) t'" { assumption }
        by_cases "i = 0"
        { have i0 "i = 0" { assumption }; unfold_at z [i0, update_at]; unfold_at w [i0, update_at]
          have ho "honest f act h i b L (n + 1)" { assumption }; unfold_at ho [i0]
          have g "!t. ~owed b t" { apply rest_owes "f" "act" "h" "0" "b" "L" "n + 1" >> assumption }; have no "~owed b t'" { apply g }; absurd }
        { have e "UPDATE X i b 0 = X 0" { apply update_off; arith }; unfold_at z [e]; unfold_at w [e]
          have g "!t. ~owed (X 0) t" { apply pre; assumption }; have no "~owed (X 0) t'" { apply g }; absurd } }
      { assumption } }
    have no "~owed (Y 0) t" { apply g }; absurd }
qed

theorem reach_blank: !B q. reach_set B blank q <=> own (all_reads B) (all_writes B) q
proof
  intro; have f "!j. ~blank j" { apply blank_is }
  split
  { intro; unfold_at h1 [reach_set_def, own_def, may_see_def, may_set_def]; unfold [own_def]; cases h1 { left; assumption } { right; assumption } }
  { intro; unfold_at h1 [own_def]; unfold [reach_set_def, own_def, may_see_def, may_set_def]; cases h1
    { left; split { assumption } { intro; have no "~blank j" { apply f }; absurd } }
    { right; split { assumption } { intro; have no "~blank j" { apply f }; absurd } } }
qed

theorem gang_start: !f act B P Q Stop M n h X z s. word_ok B ==> 0 < parts B ==> opening act B P h M n z X s ==>
  honest f act h 0 (X 0) M n ==> decent f act ==> stops f act Q Stop ==> soon f B (Stop B) s blank blank ==>
  gang f act B P Q M n n h X s blank blank (\j. memory s)
proof
  intro; unfold_at h3 [opening_def, settled_at_def]
  have no "!j. ~blank j" { apply blank_is }
  have wk "word_ok B" { assumption }
  have se "!i q. i < parts B ==> seen (X i) q <= n" { assumption }
  have kid "!j. child B j ==> (!t. ~owed (X j) t) /\ P j (shed (core (X j))) /\ unused M n h (start_at B j) (number B j) /\ unused M n h (done_at B j) (number B j)" { assumption }
  have fr "fresh B M n h" { unfold [fresh_def]; intro; have r "(!t. ~owed (X j) t) /\ P j (shed (core (X j))) /\ unused M n h (start_at B j) (number B j) /\ unused M n h (done_at B j) (number B j)" { apply kid; assumption }; cases r; split >> assumption }
  have ti "!i a. tidy B M n n i a" { intro; unfold [tidy_def]; intro; arith }
  have own1 "!t. owed (X 0) t ==> z < t /\ t <= n" { assumption }
  have own2 "!t. z < t ==> t <= n ==> writer (M t) = 0 /\ owed (X 0) t" { assumption }
  have own3 "!t. owed (X 0) t ==> t <= n /\ writer (M t) = 0" { intro; have r "z < t /\ t <= n" { apply own1; assumption }; cases r; have r2 "writer (M t) = 0 /\ owed (X 0) t" { apply own2 >> assumption }; cases r2; split >> assumption }
  have ld "lead f act B M n n h (X 0) s blank blank"
  { unfold [lead_def]; conjs { assumption } { assumption } { arith } { apply ti } { assumption } { intro; apply se; assumption }
    { exists "\q. z"; apply held_start { assumption } { assumption } { assumption } { assumption }
      { intro; have x "reach_set B blank q" { assumption }; unfold_at x [reach_blank]; have g "!q. own (all_reads B) (all_writes B) q ==> seen (X 0) q <= z" { assumption }; apply g; assumption }
      { intro; have e "memory s = newest M h z" { assumption }; rewrite [e] }
      { assumption }
      { intro; apply own2 >> assumption } }
    { intro; have f "~blank j" { apply no }; absurd } { intro; arith } { intro; arith } { intro; arith } { intro; have f "~blank i" { apply no }; absurd } }
  unfold [gang_def]; conjs { assumption }
  { apply parent_fit "f" "act" "B" "Q" "Stop" "M" "n" "n" "h" "X 0" "s" "blank" "blank" >> assumption }
  { intro; have r "(!t. ~owed (X j) t) /\ P j (shed (core (X j))) /\ unused M n h (start_at B j) (number B j) /\ unused M n h (done_at B j) (number B j)" { apply kid; assumption }
    cases r; have free "!t. ~owed (X j) t" { assumption }
    unfold [crew_def]; conjs
    { unfold [ground_def]; conjs { assumption } { assumption } { arith } { apply ti } { intro; have f "~owed (X j) t" { apply free }; absurd } { intro; arith } }
    { intro; apply se; have c "child B j" { assumption }; unfold_at c [child_def]; assumption }
    { left; unfold [busy_def]; conjs { left; unfold [waiting_def]; split { assumption } { intro; arith } } { intro; have f "~blank j" { apply no }; absurd } { intro; arith } } }
qed

primrec resting:
  (resting Rest <=> T) /\
  (resting Quiet <=> F) /\
  (!keeps back w. resting (Call keeps back w) <=> F) /\
  (!w d t x. resting (First w d t x) <=> F) /\
  (!w l t x. resting (Last w l t x) <=> F) /\
  (!d. resting (Fence d) <=> F) /\
  (!w d g l s t x. resting (Swap w d g l s t x) <=> F);

define together_claim =
  !f act h B P Q Stop X M n z Y N k s.
    word_ok B ==> 0 < parts B ==> decent f act ==>
    (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==>
    stops f act Q Stop ==> soon f B (Stop B) s blank blank ==>
    opening act B P h M n z X s ==>
    honest f act h 0 (X 0) M n ==>
    late f act h (parts B) X M n Y N k ==>
    ?C v out gave. kin blank B C /\ soon f C (Stop C) v out gave /\ shed v = shed (core (Y 0)) /\
      (act (counter v) = Rest ==>
        Stop C v out gave /\ (!j. ~out j) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q);

theorem together_runs: together_claim
proof
  unfold [together_claim_def]; intro
  have g0 "gang f act B P Q M n n h X s blank blank (\j. memory s)" { apply gang_start "f" "act" "B" "P" "Q" "Stop" "M" "n" "h" "X" "z" >> assumption }
  have lt "late f act h (parts B) X M n Y N k" { assumption }
  have g1 "!B' P Q Stop e v out gave m. parts B = parts B' ==> (!j. child B' j ==> waits f act B' j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B' (Stop B') v out gave ==> gang f act B' P Q M e n h X v out gave m ==> ?w o2 g2 m2 C. kin blank B' C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { apply gang_late; assumption }
  have same "parts B = parts B" { simp }
  obtain "?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N n k h Y w o2 g2 m2" { apply g1 "B" "P" "Q" "Stop" "n" "s" "blank" "blank" "\j. memory s" >> assumption }
  have gg "gang f act C P Q N n k h Y w o2 g2 m2" { assumption }; unfold_at gg [gang_def]
  have ld "lead f act C N n k h (Y 0) w o2 g2" { assumption }
  have sv "shed w = shed (core (Y 0))" { apply lead_shed "f" "act" "C" "N" "n" "k" "h" "Y 0" "w" "o2" "g2"; assumption }
  exists "C"; exists "w"; exists "o2"; exists "g2"; conjs { assumption } { assumption } { assumption }
  { intro; have pc "counter w = counter (core (Y 0))" { apply shed_counter; assumption }
    have rs "act (counter w) = Rest" { assumption }
    have sp "Stop C w o2 g2" { apply soon_stuck "f" "C" { assumption } { apply rest_stuck "f" "act" >> assumption } }
    have none "!j. ~o2 j"
    { have so "stops f act Q Stop" { assumption }; unfold_at so [stops_def]
      obtain "?D. kin g2 C D /\ stops_at f act D Q (Stop D) w o2 g2" { have y "!B u out gave. Stop B u out gave ==> ?C. kin gave B C /\ stops_at f act C Q (Stop C) u out gave" { assumption }; apply y; assumption }
      have nw "now f act D Q Stop w o2 g2" { unfold [now_def]; left; assumption }
      have k "sort (act (counter w)) = 0 /\ rest_stop act w o2 \/ sort (act (counter w)) = 2 /\ call_stop f act D (Stop D) w o2 g2 \/ sort (act (counter w)) = 4 /\ give_stop f act D Q (Stop D) w o2 g2 \/ sort (act (counter w)) = 3 /\ take_stop f act D (Stop D) w o2 g2 \/ sort (act (counter w)) = 1 /\ soon f D (Stop D) (step w f (may_see D o2) (may_set D o2)) o2 g2" { apply sort_now >> assumption }
      have q "sort (act (counter w)) = 0" { rewrite [rs, sort_def] }
      cases k { have z "rest_stop act w o2" { assumption }; unfold_at z [rest_stop_def]; assumption } { arith } { arith } { arith } { arith } }
    have ry "act (counter (core (Y 0))) = Rest" { have z "act (counter w) = Rest" { assumption }; unfold_at z [pc]; assumption }
    have free "!t. ~owed (Y 0) t" { apply late_rest "f" "act" "h" "parts B" "X" "M" "n" "Y" "N" "k" { assumption } { intro; have g9 "!t. ~owed (X 0) t" { apply rest_owes "f" "act" "h" "0" "X 0" "M" "n" >> assumption }; have no "~owed (X 0) t" { apply g9 }; absurd } { assumption } }
    have ar "all_reads C = all_reads B" { have z "kin blank B C" { assumption }; unfold_at z [kin_def]; assumption }
    have aw "all_writes C = all_writes B" { have z "kin blank B C" { assumption }; unfold_at z [kin_def]; assumption }
    conjs { assumption } { assumption }
    { intro; have ro "reach_set C o2 q" { have oq "own (all_reads B) (all_writes B) q" { assumption }; unfold_at oq [own_def]; unfold [reach_set_def, own_def, may_see_def, may_set_def]; rewrite [ar, aw]
        have two "all_reads B q \/ all_writes B q" { assumption }; cases two
        { left; split { assumption } { intro; have f "~o2 j" { apply none }; absurd } }
        { right; split { assumption } { intro; have f "~o2 j" { apply none }; absurd } } }
      have e "memory w q = newest N h k q" { apply lead_now "f" "act" "C" "N" "n" "k" "h" "Y 0" "w" "o2" "g2" { assumption } { assumption } { intro; have f "~owed (Y 0) t" { apply free }; absurd } }
      rewrite [e] } }
qed
