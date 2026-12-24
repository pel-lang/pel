define gang f act B P (Q:num -> mach -> bool) M e n h (X:num -> self) v out gave (m:num -> num -> num) =
  (lead f act B M e n h (X 0) v out gave /\
   (!t q. owed (X 0) t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d) /\
   (!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)));

theorem write_not_word: !B q. word_ok B ==> all_writes B q ==> ~word_byte B q
proof
  intro; unfold_at h1 [word_ok_def]; have k "~all_reads B q /\ ~all_writes B q" { apply h5; assumption }; cases k; absurd
qed

theorem start_gave: !f act B M e n h a v out gave j s. lead f act B M e n h a v out gave ==>
  (!t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d) ==>
  child B j ==> e < s ==> s <= n ==> start_note B M j s ==> gave j
proof
  intro; have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have wk "word_ok B" { assumption }
  have no "~owed a s"
  { intro; obtain "?q. spans (M s) q /\ word_byte B q" { apply start_word "B" "M" "j" "s" >> assumption }
    have r "all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < s /\ done_note B M j d" { apply h2 "s" "q" >> assumption }
    cases r; have nw "~word_byte B q" { apply write_not_word >> assumption }; absurd }
  have g0 "!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j" { assumption }; apply g0 "j" "s" >> assumption
qed

theorem lead_now: !f act B M e n h a v out gave q. lead f act B M e n h a v out gave ==> reach_set B out q ==>
  (!t. owed a t ==> ~spans (M t) q) ==> memory v q = newest M h n q
proof
  intro; have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have hh "held (reach_set B out) z 0 M n h a v" { assumption }
  have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "reach_set B out" "z" "0" "M" "n" "h" "a" "v" >> assumption }
  have sn "seen a q <= n" { apply held_seen "reach_set B out" "z" "0" "M" "n" "h" "a" "v" >> assumption }
  have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "reach_set B out" "z" "0" "M" "n" >> assumption }
  cases fl
  have e "newest M h n q = newest M h (later (z q) (seen a q)) q"
  { apply newest_same { apply later_most >> assumption }
    { intro; note l1 later_left "z q" "seen a q"; note l2 later_right "z q" "seen a q"
      have k "writer (M t) = 0 /\ (owed a t \/ t <= seen a q)" { apply held_notes "reach_set B out" "z" "0" "M" "n" "h" "a" "v" >> { assumption | arith } }
      cases k; have o "owed a t \/ t <= seen a q" { assumption }; cases o { have no "~spans (M t) q" { apply h3; assumption }; absurd } { arith } } }
  rewrite [mm, e]
qed

theorem crew_turn: !f act B P Q M e n h v out gave j a g w o2 g2. crew f act B P Q M e n h v out gave j a g ==>
  (g2 j ==> gave j) ==> (out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d) ==>
  (!q. out j ==> o2 j ==> part_owns B j q ==> memory w q = memory v q) ==>
  crew f act B P Q M e n h w o2 g2 j a g
proof
  intro; unfold_at h1 [crew_def]; unfold [crew_def]; conjs { assumption } { assumption }
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { left; have bz "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at bz [busy_def]; unfold [busy_def]; conjs { assumption }
    { intro; have gj "gave j" { apply h2; assumption }
      have gg "gave j ==> out j /\ !q. part_owns B j q ==> g q = memory v q" { assumption }
      have r "out j /\ !q. part_owns B j q ==> g q = memory v q" { apply gg; assumption }; cases r
      have o "o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d" { apply h3; assumption }
      cases o
      { split { assumption } { intro; have e1 "memory w q = memory v q" { apply h4 >> assumption }; rewrite [e1]; have y "!q. part_owns B j q ==> g q = memory v q" { assumption }; apply y; assumption } }
      { have g0 "!t. e < t ==> t <= n ==> ~done_note B M j t" { assumption }; have no "~done_note B M j d" { apply g0 >> assumption }; absurd } }
    { assumption } }
  { right; assumption }
qed

theorem crew_given: !f act B P Q M L e n h v out gave j a g w o2 g2. crew f act B P Q M e n h v out gave j a g ==> child B j ==>
  (!t. t <= n ==> L t = M t) ==> start_note B L j (n + 1) ==> (!s. e < s ==> s <= n ==> ~start_note B M j s) ==>
  part_sound f act B j Q g2 ==> part_fits B j ==> (!q. part_owns B j q ==> ~word_byte B q /\ g2 q = newest L h (n + 1) q) ==>
  o2 j ==> (!q. part_owns B j q ==> g2 q = memory w q) ==>
  crew f act B P Q L e (n + 1) h w o2 (UPDATE gave j T) j a g2
proof
  intro; unfold_at h1 [crew_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  have gr "ground B M e n h j a" { assumption }
  have se "!q. seen a q <= n" { assumption }
  have nos "!s. e < s ==> s <= n ==> ~start_note B M j s" { assumption }
  unfold [crew_def]; conjs
  { apply ground_grow "B" "M" { assumption } { assumption } { intro; exists "j"; split { assumption } { left; assumption } } { intro; have no "~start_note B M j s" { apply nos >> assumption }; absurd } }
  { intro; note k se "q"; arith }
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { left; have bz "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at bz [busy_def]; unfold [busy_def]; conjs
    { left; have c2 "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }
      cases c2
      { have wa "waiting f act B P Q M e n h j g a" { assumption }; unfold_at wa [waiting_def]; unfold [waiting_def]; split { assumption }
        { intro; have sn "s = n + 1"
          { by_cases "s = n + 1" { assumption }
            { have sl "s <= n" { arith }; have e1 "start_note B L j s = start_note B M j s" { apply start_same; apply same; assumption }; have z "start_note B L j s" { assumption }; unfold_at z [e1]; have no "~start_note B M j s" { apply nos >> assumption }; absurd } }
          rewrite [sn]; conjs
          { unfold [set_out_def]; conjs >> assumption }
          { intro; note k se "q"; arith }
          { intro; arith } } }
      { have wo "working f act B Q M e n h j g a" { assumption }; unfold_at wo [working_def]; have no "~start_note B M j s" { apply nos >> assumption }; absurd } }
    { intro; split >> assumption }
    { intro; by_cases "t = n + 1"
      { have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [tn]; have no "~done_note B L j (n + 1)" { apply start_or_done "B" "L" "j" "j" >> assumption }; absurd }
      { have tl "t <= n" { arith }; have e1 "done_note B L j t = done_note B M j t" { apply done_same; apply same; assumption }; have z "done_note B L j t" { assumption }; unfold_at z [e1]
        have g0 "!t. e < t ==> t <= n ==> ~done_note B M j t" { assumption }; have no "~done_note B M j t" { apply g0 >> assumption }; absurd } } }
  { right; assumption }
qed
