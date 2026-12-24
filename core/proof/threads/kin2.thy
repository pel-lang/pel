theorem kin_fits: !g B C j. kin g B C ==> g j ==> part_fits C j = part_fits B j
proof intro; unfold_at h1 [kin_def]; have y "part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { have z "!j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { assumption }; apply z; assumption }; cases y; have a "all_reads C = all_reads B" { assumption }; have b "all_writes C = all_writes B" { assumption }; have c "part_reads C j = part_reads B j" { assumption }; have d "part_writes C j = part_writes B j" { assumption }; rewrite [part_fits_def, part_fits_def, a, b, c, d] qed

theorem kin_set_out: !f act g B C Q M h j m s. kin g B C ==> g j ==> set_out f act C Q M h j m s = set_out f act B Q M h j m s
proof
  intro; have w "word_byte C = word_byte B" { apply kin_bytes "g"; assumption }; have o "part_owns C j = part_owns B j" { apply kin_owns "g" >> assumption }
  have p "part_sound f act C j Q m = part_sound f act B j Q m" { apply kin_sound "f" "act" "g" >> assumption }
  have t "part_fits C j = part_fits B j" { apply kin_fits "g" >> assumption }
  rewrite [set_out_def, set_out_def, w, o, p, t]
qed

theorem kin_ground: !g B C M e n h j a. kin g B C ==> ground B M e n h j a ==> ground C M e n h j a
proof
  intro; have s "start_note C M = start_note B M" { apply kin_start "g"; assumption }
  unfold_at h2 [ground_def]; unfold [ground_def]; rewrite [s]; conjs { apply kin_ok "g" "B" >> assumption } { apply kin_fresh "g" "B" >> assumption } { assumption } { apply kin_tidy "g" "B" >> assumption } { assumption } { assumption }
qed

theorem kin_waiting: !f act B C P Q M e n h j m a gave. kin gave B C ==> (!s. e < s ==> s <= n ==> start_note B M j s ==> gave j) ==>
  waiting f act B P Q M e n h j m a ==> waiting f act C P Q M e n h j m a
proof
  intro; have s "start_note C M = start_note B M" { apply kin_start "gave"; assumption }
  unfold_at h3 [waiting_def]; unfold [waiting_def]; rewrite [s]; split { assumption }
  { intro; have g "gave j" { apply h2 "s" >> assumption }
    have o "part_owns C j = part_owns B j" { apply kin_owns "gave" >> assumption }
    have p "set_out f act C Q M h j m s = set_out f act B Q M h j m s" { apply kin_set_out "f" "act" "gave" >> assumption }
    have r "!s. e < s ==> s <= n ==> start_note B M j s ==> set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { assumption }
    rewrite [o, p]; apply r >> assumption }
qed

theorem kin_working: !f act B C Q M e n h j m a gave. kin gave B C ==> (!s. e < s ==> s <= n ==> start_note B M j s ==> gave j) ==>
  working f act B Q M e n h j m a ==> working f act C Q M e n h j m a
proof
  intro; have st "start_note C M = start_note B M" { apply kin_start "gave"; assumption }
  unfold_at h3 [working_def]; have g "gave j" { apply h2 "s" >> assumption }
  have o "part_owns C j = part_owns B j" { apply kin_owns "gave" >> assumption }
  have p "set_out f act C Q M h j m s = set_out f act B Q M h j m s" { apply kin_set_out "f" "act" "gave" >> assumption }
  have r "part_reads C j = part_reads B j" { apply kin_reads "gave" >> assumption }; have w "part_writes C j = part_writes B j" { apply kin_writes "gave" >> assumption }
  have k "part_entry C j = part_entry B j /\ number C j = number B j /\ done_at C j = done_at B j /\ start_at C j = start_at B j" { apply kin_entry "gave"; assumption }; cases k
  have k1 "part_entry C j = part_entry B j" { assumption }
  unfold [working_def]; rewrite [st]; exists "s"; exists "v"; rewrite [o, p, r, w, k1]; conjs >> assumption
qed

theorem kin_crew: !f act B C P Q M e n h v out gave j a g. kin gave B C ==> (!s. e < s ==> s <= n ==> start_note B M j s ==> gave j) ==>
  crew f act B P Q M e n h v out gave j a g ==> crew f act C P Q M e n h v out gave j a g
proof
  intro; have dn "done_note C M = done_note B M" { apply kin_done "gave"; assumption }
  unfold_at h3 [crew_def]; unfold [crew_def]; conjs { apply kin_ground "gave" "B" >> assumption } { assumption }
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }; cases c
  { left; have b "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at b [busy_def]; unfold [busy_def]; rewrite [dn]; conjs
    { have d "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }; cases d
      { left; apply kin_waiting "f" "act" "B" "C" "P" "Q" "M" "e" "n" "h" "j" "g" "a" "gave" >> assumption }
      { right; apply kin_working "f" "act" "B" "C" "Q" "M" "e" "n" "h" "j" "g" "a" "gave" >> assumption } }
    { intro; have o "part_owns C j = part_owns B j" { apply kin_owns "gave" >> assumption }; rewrite [o]; have y "gave j ==> out j /\ !q. part_owns B j q ==> g q = memory v q" { assumption }; apply y; assumption }
    { assumption } }
  { right; assumption }
qed

theorem kin_gang: !f act B C P Q M e n h X v out gave m. kin gave B C ==> gang f act B P Q M e n h X v out gave m ==> gang f act C P Q M e n h X v out gave m
proof
  intro; unfold_at h2 [gang_def]
  have ld "lead f act B M e n h (X 0) v out gave" { assumption }
  have fit "!t q. owed (X 0) t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }
  have og "!j. out j ==> gave j" { have z "lead f act B M e n h (X 0) v out gave" { assumption }; unfold_at z [lead_def]; intro; have y "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }; have x "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply y; assumption }; cases x; assumption }
  have c "child C = child B" { apply kin_child "gave"; assumption }; have d "done_note C M = done_note B M" { apply kin_done "gave"; assumption }
  have w "all_writes C = all_writes B" { have z "kin gave B C" { assumption }; unfold_at z [kin_def]; assumption }
  unfold [gang_def]; rewrite [c, d, w]; conjs { apply kin_lead "f" "act" "B" >> assumption }
  { intro; have r "all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { apply fit >> assumption }; cases r; split { assumption }
    { intro; have o "part_owns C j = part_owns B j" { apply kin_owns "gave" { assumption } { apply og; assumption } }
      have y "part_owns C j q" { assumption }; unfold_at y [o]; have x "!j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d" { assumption }; apply x >> assumption } }
  { intro; have y "!j. child B j ==> crew f act B (P j) (Q j) M e n h v out gave j (X j) (m j)" { assumption }
    apply kin_crew "f" "act" "B" { assumption } { intro; apply start_gave "f" "act" "B" "M" "e" "n" "h" "X 0" "v" "out" "gave" "j" "s" >> assumption } { apply y; assumption } }
qed

theorem kin_none: !g B C. kin g B C ==> kin blank B C
proof intro; unfold_at h1 [kin_def]; unfold [kin_def]; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { intro; have no "~blank j" { apply blank_is }; absurd } qed

theorem kin_trans: !B C D. kin blank B C ==> kin blank C D ==> kin blank B D
proof
  intro; unfold_at h1 [kin_def]; unfold_at h2 [kin_def]; unfold [kin_def]
  have a1 "parts C = parts B" { assumption }; have a2 "start_at C = start_at B" { assumption }; have a3 "done_at C = done_at B" { assumption }; have a4 "number C = number B" { assumption }
  have a5 "part_entry C = part_entry B" { assumption }; have a6 "all_reads C = all_reads B" { assumption }; have a7 "all_writes C = all_writes B" { assumption }
  have b1 "parts D = parts C" { assumption }; have b2 "start_at D = start_at C" { assumption }; have b3 "done_at D = done_at C" { assumption }; have b4 "number D = number C" { assumption }
  have b5 "part_entry D = part_entry C" { assumption }; have b6 "all_reads D = all_reads C" { assumption }; have b7 "all_writes D = all_writes C" { assumption }
  rewrite [b1, b2, b3, b4, b5, b6, b7, a1, a2, a3, a4, a5, a6, a7]; conjs { simp } { simp } { simp } { simp } { simp } { simp } { simp } { intro; have no "~blank j" { apply blank_is }; absurd }
qed

theorem kin_waits: !f act g B C j P. kin g B C ==> waits f act B j P ==> waits f act C j P
proof
  intro; have k "part_entry C j = part_entry B j /\ number C j = number B j /\ done_at C j = done_at B j /\ start_at C j = start_at B j" { apply kin_entry "g"; assumption }; cases k
  have k1 "part_entry C j = part_entry B j" { assumption }; have k2 "number C j = number B j" { assumption }; have k4 "start_at C j = start_at B j" { assumption }
  unfold_at h2 [waits_def]; unfold [waits_def]; rewrite [k1, k2, k4]; assumption
qed
