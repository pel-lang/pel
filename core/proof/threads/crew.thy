theorem tidy_grow: !B M L e n i a b. tidy B M e n i a ==> (!t. t <= n ==> L t = M t) ==> (!t. owed a t ==> owed b t) ==>
  (!q. spans (L (n + 1)) q ==> word_byte B q ==> (?j. child B j /\ (start_note B L j (n + 1) \/ done_note B L j (n + 1))) \/ writer (L (n + 1)) = i /\ owed b (n + 1)) ==>
  tidy B L e (n + 1) i b
proof
  intro; unfold_at h1 [tidy_def]; unfold [tidy_def]; intro
  by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; rewrite [tn]; have z "spans (L t) q" { assumption }; unfold_at z [tn]; apply h4 "q" >> assumption }
  { have tl "t <= n" { arith }; have sm "L t = M t" { apply h2; assumption }
    have sp "spans (M t) q" { have z "spans (L t) q" { assumption }; unfold_at z [sm]; assumption }
    have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = i /\ owed a t" { apply h1 "t" "q" >> assumption }
    cases r { have e1 "start_note B L j t = start_note B M j t" { apply start_same; assumption }; have e2 "done_note B L j t = done_note B M j t" { apply done_same; assumption }
      left; exists "j"; rewrite [e1, e2]; split >> assumption }
    { right; rewrite [sm]; split { assumption } { apply h3; assumption } } }
qed

theorem held_wide: !O z i M L n h a v. held O z i M n h a v ==> (!t. t <= n ==> L t = M t) ==> (!q. O q ==> ~spans (L (n + 1)) q) ==>
  held O z i L (n + 1) h a v
proof
  intro; have t0 "held O z i M n h a v" { assumption }
  unfold [held_def]; conjs
  { unfold_at h1 [held_def]; assumption }
  { intro; have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have sn "seen a q <= n" { apply held_seen "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "O" "z" "i" "M" "n" >> assumption }
    cases fl; have g "later (z q) (seen a q) <= n" { apply later_most >> assumption }
    have nw "newest L h (later (z q) (seen a q)) q = newest M h (later (z q) (seen a q)) q" { apply newest_before; intro; apply h2; arith }
    rewrite [nw]; conjs >> { assumption | arith } }
  { intro; have k "t <= n /\ writer (M t) = i" { apply held_owed "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    cases k; have sm "L t = M t" { apply h2; assumption }; rewrite [sm]; split { arith } { assumption } }
  { intro; by_cases "t = n + 1"
    { have tn "t = n + 1" { assumption }; have z "spans (L t) q" { assumption }; unfold_at z [tn]; have no "~spans (L (n + 1)) q" { apply h3; assumption }; absurd }
    { have tl "t <= n" { arith }; have sm "L t = M t" { apply h2; assumption }; have z "spans (L t) q" { assumption }; unfold_at z [sm]
      rewrite [sm]; apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> assumption } }
qed

theorem lead_grow: !f act B M L e n h a v out gave i. lead f act B M e n h a v out gave ==> child B i ==>
  (!t. t <= n ==> L t = M t) ==> writer (L (n + 1)) = i ==>
  (!q. spans (L (n + 1)) q ==> ~reach_set B out q) ==>
  (!q. spans (L (n + 1)) q ==> word_byte B q ==> done_note B L i (n + 1)) ==>
  (done_note B L i (n + 1) ==> gave i /\ (out i ==> came f act B L (n + 1) h i (memory v) a (n + 1))) ==>
  (!j q d. out j ==> spans (L (n + 1)) q ==> part_owns B j q ==> e < d ==> d <= n ==> ~done_note B M j d) ==>
  lead f act B L e (n + 1) h a v out gave
proof
  intro; have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  have wr "writer (L (n + 1)) = i" { assumption }
  have nz "~(i = 0)" { apply child_not "B"; assumption }
  have only "!j t. t <= n + 1 ==> done_note B L j t ==> t = n + 1 /\ j = i \/ t <= n /\ done_note B M j t"
  { intro; by_cases "t = n + 1"
    { left; have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [tn]
      have x "writer (L (n + 1)) = j /\ spans (L (n + 1)) = cell 8 (done_at B j) /\ load 8 (carries (L (n + 1))) (done_at B j) = number B j" { apply done_is; assumption }
      cases x; split { assumption } { arith } }
    { right; have tl "t <= n" { arith }; have e1 "done_note B L j t = done_note B M j t" { apply done_same; apply same; assumption }; have z "done_note B L j t" { assumption }; unfold_at z [e1]; split >> assumption } }
  unfold [lead_def]; conjs { assumption } { apply fresh_grow "B" "M" "L" "e" "n" >> assumption } { arith }
  { apply tidy_grow "B" "M" "L" "e" "n" "0" "a" { assumption } { assumption } { intro; assumption }
    { intro; left; exists "i"; split { assumption } { right; apply h6 "q" >> assumption } } }
  { intro; have g0 "!t. owed a t ==> t <= n /\ writer (M t) = 0" { assumption }; have r "t <= n /\ writer (M t) = 0" { apply g0; assumption }; cases r
    have sm "L t = M t" { apply same; assumption }; rewrite [sm]; split { arith } { assumption } }
  { intro; have g0 "!q. seen a q <= n" { assumption }; note k g0 "q"; arith }
  { exists "z"; apply held_wide "reach_set B out" "z" "0" "M" { assumption } { assumption } { intro; intro; have no "~reach_set B out q" { apply h5; assumption }; absurd } }
  { assumption }
  { intro; by_cases "t = n + 1"
    { have tn "t = n + 1" { assumption }; have z "start_note B L j t" { assumption }; unfold_at z [tn]
      have x "writer (L (n + 1)) = 0 /\ spans (L (n + 1)) = cell 8 (start_at B j) /\ load 8 (carries (L (n + 1))) (start_at B j) = number B j" { apply start_is; assumption }; cases x; arith }
    { have tl "t <= n" { arith }; have e1 "start_note B L j t = start_note B M j t" { apply start_same; apply same; assumption }; have z "start_note B L j t" { assumption }; unfold_at z [e1]
      have g0 "!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j" { assumption }; apply g0 "j" "t" >> assumption } }
  { intro; have r "t = n + 1 /\ j = i \/ t <= n /\ done_note B M j t" { apply only >> assumption }; cases r
    { have ji "j = i" { assumption }; have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [ji, tn]
      have y "gave i /\ (out i ==> came f act B L (n + 1) h i (memory v) a (n + 1))" { apply h7; assumption }; cases y; rewrite [ji]; assumption }
    { have g0 "!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j" { assumption }; apply g0 "j" "t" >> assumption } }
  { intro; have r "t = n + 1 /\ j = i \/ t <= n /\ done_note B M j t" { apply only >> assumption }; cases r
    { have ji "j = i" { assumption }; have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [ji, tn]
      have oj "out i" { have w "out j" { assumption }; unfold_at w [ji]; assumption }
      have y "gave i /\ (out i ==> came f act B L (n + 1) h i (memory v) a (n + 1))" { apply h7; assumption }; cases y; rewrite [ji, tn]
      have y2 "out i ==> came f act B L (n + 1) h i (memory v) a (n + 1)" { assumption }; apply y2; assumption }
    { have g2 "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
      have c "came f act B M n h j (memory v) a t" { apply g2 >> assumption }
      apply came_grow "f" "act" "B" "M" "L" "n" "h" "j" "memory v" "a" { assumption } { assumption } { assumption } { intro; assumption }
      { intro; have no "~done_note B M j t" { apply h8 "j" "q" "t" >> assumption }; absurd } } }
  { assumption }
qed
