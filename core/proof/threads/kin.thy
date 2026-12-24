theorem kin_is: !g B C. kin g B C ==> parts C = parts B /\ start_at C = start_at B /\ done_at C = done_at B /\ number C = number B /\ part_entry C = part_entry B /\
  all_reads C = all_reads B /\ all_writes C = all_writes B /\ (!j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j)
proof intro; unfold_at h1 [kin_def]; conjs >> assumption qed

theorem kin_child: !g B C. kin g B C ==> child C = child B
proof intro; have k "parts C = parts B" { unfold_at h1 [kin_def]; assumption }; ext; rewrite [child_def, child_def, k] qed

theorem kin_start: !g B C M. kin g B C ==> start_note C M = start_note B M
proof intro; unfold_at h1 [kin_def]; ext; ext; rewrite [start_note_def, start_note_def]; simp [h2, h4] qed

theorem kin_done: !g B C M. kin g B C ==> done_note C M = done_note B M
proof intro; unfold_at h1 [kin_def]; ext; ext; rewrite [done_note_def, done_note_def]; simp [h3, h4] qed

theorem kin_bytes: !g B C. kin g B C ==> word_byte C = word_byte B
proof intro; have c "child C = child B" { apply kin_child "g"; assumption }; unfold_at h1 [kin_def]; ext; unfold [word_byte_def]; rewrite [c, h2, h3] qed

theorem kin_ok: !g B C. kin g B C ==> word_ok B ==> word_ok C
proof
  intro; have c "child C = child B" { apply kin_child "g"; assumption }; have w "word_byte C = word_byte B" { apply kin_bytes "g"; assumption }
  unfold_at h1 [kin_def]; unfold_at h2 [word_ok_def]; unfold [word_ok_def]
  have e1 "start_at C = start_at B" { assumption }; have e2 "done_at C = done_at B" { assumption }; have e3 "number C = number B" { assumption }
  have e4 "all_reads C = all_reads B" { assumption }; have e5 "all_writes C = all_writes B" { assumption }
  rewrite [c, w, e1, e2, e3, e4, e5]; conjs >> assumption
qed

theorem kin_fresh: !g B C M e h. kin g B C ==> fresh B M e h ==> fresh C M e h
proof
  intro; have c "child C = child B" { apply kin_child "g"; assumption }
  unfold_at h1 [kin_def]; unfold_at h2 [fresh_def]; unfold [fresh_def]
  have e1 "start_at C = start_at B" { assumption }; have e2 "done_at C = done_at B" { assumption }; have e3 "number C = number B" { assumption }
  rewrite [c, e1, e2, e3]; assumption
qed

theorem kin_tidy: !g B C M e n i a. kin g B C ==> tidy B M e n i a ==> tidy C M e n i a
proof
  intro; have c "child C = child B" { apply kin_child "g"; assumption }; have w "word_byte C = word_byte B" { apply kin_bytes "g"; assumption }
  have s "start_note C M = start_note B M" { apply kin_start "g"; assumption }; have d "done_note C M = done_note B M" { apply kin_done "g"; assumption }
  unfold_at h2 [tidy_def]; unfold [tidy_def]; rewrite [c, w, s, d]; assumption
qed

theorem kin_owns: !g B C j. kin g B C ==> g j ==> part_owns C j = part_owns B j
proof
  intro; unfold_at h1 [kin_def]; have k "!j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { assumption }
  have r "part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { apply k; assumption }; cases r
  have r1 "part_reads C j = part_reads B j" { assumption }; have r2 "part_writes C j = part_writes B j" { assumption }
  rewrite [part_owns_def, part_owns_def, r1, r2]
qed

theorem kin_writes: !g B C j. kin g B C ==> g j ==> part_writes C j = part_writes B j
proof
  intro; unfold_at h1 [kin_def]; have k "!j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { assumption }
  have r "part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { apply k; assumption }; cases r; assumption
qed

theorem kin_reads: !g B C j. kin g B C ==> g j ==> part_reads C j = part_reads B j
proof
  intro; unfold_at h1 [kin_def]; have k "!j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { assumption }
  have r "part_reads C j = part_reads B j /\ part_writes C j = part_writes B j" { apply k; assumption }; cases r; assumption
qed

theorem kin_see: !g B C out. kin g B C ==> (!j. out j ==> g j) ==> may_see C out = may_see B out
proof
  intro; have a "all_reads C = all_reads B" { unfold_at h1 [kin_def]; assumption }
  ext; rewrite [may_see_def, may_see_def, a]; split
  { intro; split { assumption } { intro; have w "part_writes C j = part_writes B j" { apply kin_writes "g" { assumption } { apply h2; assumption } }; have z "!j. out j ==> ~part_writes C j x" { assumption }; have y "~part_writes C j x" { apply z; assumption }; unfold_at y [w]; absurd } }
  { intro; split { assumption } { intro; have w "part_writes C j = part_writes B j" { apply kin_writes "g" { assumption } { apply h2; assumption } }; have z "!j. out j ==> ~part_writes B j x" { assumption }; have y "~part_writes B j x" { apply z; assumption }; have k "part_writes C j x" { assumption }; unfold_at k [w]; absurd } }
qed

theorem kin_set: !g B C out. kin g B C ==> (!j. out j ==> g j) ==> may_set C out = may_set B out
proof
  intro; have a "all_writes C = all_writes B" { unfold_at h1 [kin_def]; assumption }
  ext; rewrite [may_set_def, may_set_def, a]; split
  { intro; split { assumption } { intro; have w "part_owns C j = part_owns B j" { apply kin_owns "g" { assumption } { apply h2; assumption } }; have z "!j. out j ==> ~part_owns C j x" { assumption }; have y "~part_owns C j x" { apply z; assumption }; unfold_at y [w]; absurd } }
  { intro; split { assumption } { intro; have w "part_owns C j = part_owns B j" { apply kin_owns "g" { assumption } { apply h2; assumption } }; have z "!j. out j ==> ~part_owns B j x" { assumption }; have y "~part_owns B j x" { apply z; assumption }; have k "part_owns C j x" { assumption }; unfold_at k [w]; absurd } }
qed

theorem kin_entry: !g B C j. kin g B C ==> part_entry C j = part_entry B j /\ number C j = number B j /\ done_at C j = done_at B j /\ start_at C j = start_at B j
proof
  intro; unfold_at h1 [kin_def]
  have e1 "start_at C = start_at B" { assumption }; have e2 "done_at C = done_at B" { assumption }; have e3 "number C = number B" { assumption }; have e4 "part_entry C = part_entry B" { assumption }
  rewrite [e1, e2, e3, e4]; conjs >> simp
qed

theorem kin_run: !f act g B C j m u. kin g B C ==> g j ==> part_run f act C j m u = part_run f act B j m u
proof
  intro; have r "part_reads C j = part_reads B j" { apply kin_reads "g" >> assumption }; have w "part_writes C j = part_writes B j" { apply kin_writes "g" >> assumption }
  have e "part_entry C j = part_entry B j /\ number C j = number B j /\ done_at C j = done_at B j /\ start_at C j = start_at B j" { apply kin_entry "g"; assumption }; cases e
  have e1 "part_entry C j = part_entry B j" { assumption }; have e2 "number C j = number B j" { assumption }; have e3 "done_at C j = done_at B j" { assumption }
  rewrite [part_run_def, part_run_def, r, w, e1, e2, e3]
qed

theorem kin_sound: !f act g B C j Q m. kin g B C ==> g j ==> part_sound f act C j Q m = part_sound f act B j Q m
proof
  intro; have r "part_reads C j = part_reads B j" { apply kin_reads "g" >> assumption }; have w "part_writes C j = part_writes B j" { apply kin_writes "g" >> assumption }
  have e "part_entry C j = part_entry B j /\ number C j = number B j /\ done_at C j = done_at B j /\ start_at C j = start_at B j" { apply kin_entry "g"; assumption }; cases e
  have e1 "part_entry C j = part_entry B j" { assumption }; have e2 "number C j = number B j" { assumption }; have e3 "done_at C j = done_at B j" { assumption }
  rewrite [part_sound_def, part_sound_def, r, w, e1, e2, e3]
qed

theorem kin_came: !f act g B C M n h j m a d. kin g B C ==> g j ==> came f act C M n h j m a d = came f act B M n h j m a d
proof
  intro; have p "!u. part_run f act C j m u = part_run f act B j m u" { intro; apply kin_run "f" "act" "g" >> assumption }
  have o "part_owns C j = part_owns B j" { apply kin_owns "g" >> assumption }
  rewrite [came_def, came_def]; simp [p, o]
qed

theorem kin_lead: !f act B C M e n h a v out gave. kin gave B C ==> lead f act B M e n h a v out gave ==> lead f act C M e n h a v out gave
proof
  intro; unfold_at h2 [lead_def]
  have og "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }
  have o2 "!j. out j ==> gave j" { intro; have r "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply og; assumption }; cases r; assumption }
  have c "child C = child B" { apply kin_child "gave"; assumption }; have w "word_byte C = word_byte B" { apply kin_bytes "gave"; assumption }
  have s "start_note C M = start_note B M" { apply kin_start "gave"; assumption }; have d "done_note C M = done_note B M" { apply kin_done "gave"; assumption }
  have se "may_see C out = may_see B out" { apply kin_see "gave" >> assumption }; have st "may_set C out = may_set B out" { apply kin_set "gave" >> assumption }
  have re "reach_set C out = reach_set B out" { rewrite [reach_set_def, reach_set_def, se, st] }
  unfold [lead_def]; rewrite [c, w, s, d, re]; conjs
  { apply kin_ok "gave" "B" >> assumption } { apply kin_fresh "gave" "B" >> assumption } { assumption } { apply kin_tidy "gave" "B" >> assumption } { assumption } { assumption }
  { exists "z"; assumption }
  { intro; have r "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply og; assumption }; cases r
    have o "part_owns C j = part_owns B j" { apply kin_owns "gave" >> assumption }; rewrite [o]; conjs >> assumption }
  { assumption } { assumption }
  { intro; have g "gave j" { apply o2; assumption }; have k "came f act C M n h j (memory v) a t = came f act B M n h j (memory v) a t" { apply kin_came "f" "act" "gave" >> assumption }
    have y "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
    rewrite [k]; apply y >> assumption }
  { intro; have g "gave i" { apply o2; assumption }; have g2 "gave j" { apply o2; assumption }
    have k1 "part_writes C i = part_writes B i" { apply kin_writes "gave" >> assumption }; have k2 "part_owns C j = part_owns B j" { apply kin_owns "gave" >> assumption }
    have y "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
    have x "part_writes C i q" { assumption }; unfold_at x [k1]; have z "part_owns C j q" { assumption }; unfold_at z [k2]; have no "~part_owns B j q" { apply y "i" "j" >> assumption }; absurd }
qed
