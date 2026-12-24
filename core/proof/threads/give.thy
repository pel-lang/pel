theorem set_true: !(g:num -> bool) j i. UPDATE g j T i <=> i = j \/ g i
proof intro; unfold [UPDATE_def]; by_cases "i = j" >> simp [h1] qed

theorem set_false: !(g:num -> bool) j i. UPDATE g j F i <=> ~(i = j) /\ g i
proof intro; unfold [UPDATE_def]; by_cases "i = j" >> simp [h1] qed

theorem reach_less: !B out j q. reach_set B (UPDATE out j T) q ==> reach_set B out q
proof
  intro; unfold_at h1 [reach_set_def, own_def]; unfold [reach_set_def, own_def]; cases h1
  { left; unfold_at h1 [may_see_def]; unfold [may_see_def]; split { assumption } { intro; have no "~part_writes B j' q" { apply h2; rewrite [set_true]; right; assumption }; absurd } }
  { right; unfold_at h1 [may_set_def]; unfold [may_set_def]; split { assumption } { intro; have no "~part_owns B j' q" { apply h2; rewrite [set_true]; right; assumption }; absurd } }
qed

theorem start_cell: !B j q. child B j ==> cell 8 (start_at B j) q ==> word_byte B q
proof intro; unfold [word_byte_def]; exists "j"; split { assumption } { left; assumption } qed

theorem word_small: !B j. word_ok B ==> child B j ==> number B j < WORD
proof
  intro; unfold_at h1 [word_ok_def]; have y "cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD" { apply h1; assumption }; cases y; assumption
qed

theorem start_is: !B M j t. start_note B M j t ==> writer (M t) = 0 /\ spans (M t) = cell 8 (start_at B j) /\ load 8 (carries (M t)) (start_at B j) = number B j
proof intro; unfold_at h1 [start_note_def]; conjs >> assumption qed

theorem done_is: !B M j t. done_note B M j t ==> writer (M t) = j /\ spans (M t) = cell 8 (done_at B j) /\ load 8 (carries (M t)) (done_at B j) = number B j
proof intro; unfold_at h1 [done_note_def]; conjs >> assumption qed

theorem start_or_done: !B M i j t. child B j ==> start_note B M i t ==> ~done_note B M j t
proof
  intro; have a "writer (M t) = 0 /\ spans (M t) = cell 8 (start_at B i) /\ load 8 (carries (M t)) (start_at B i) = number B i" { apply start_is; assumption }
  have b "writer (M t) = j /\ spans (M t) = cell 8 (done_at B j) /\ load 8 (carries (M t)) (done_at B j) = number B j" { apply done_is; assumption }
  have nz "~(j = 0)" { apply child_not "B"; assumption }
  cases a; cases b; arith
qed

theorem start_mod: !B j. word_ok B ==> child B j ==> MOD (start_at B j) 8 = 0
proof intro; apply word_mod "B" { assumption } { unfold [word_of_def]; exists "j"; split { assumption } { left; simp } } qed

theorem start_unique: !B M i j t. word_ok B ==> child B i ==> child B j ==> start_note B M i t ==> start_note B M j t ==> i = j
proof
  intro; have a "writer (M t) = 0 /\ spans (M t) = cell 8 (start_at B i) /\ load 8 (carries (M t)) (start_at B i) = number B i" { apply start_is; assumption }
  have b "writer (M t) = 0 /\ spans (M t) = cell 8 (start_at B j) /\ load 8 (carries (M t)) (start_at B j) = number B j" { apply start_is; assumption }
  cases a; cases b
  have s1 "spans (M t) = cell 8 (start_at B i)" { assumption }; have s2 "spans (M t) = cell 8 (start_at B j)" { assumption }
  have c "cell 8 (start_at B j) (start_at B i)" { have z "spans (M t) (start_at B i)" { rewrite [s1]; apply cell_first }; unfold_at z [s2]; assumption }
  have ee "start_at B i = start_at B j" { apply cell_same "start_at B i" "start_at B j" "start_at B i" { apply start_mod >> assumption } { apply start_mod >> assumption } { apply cell_first } { assumption } }
  have l1 "load 8 (carries (M t)) (start_at B i) = number B i" { assumption }; have l2 "load 8 (carries (M t)) (start_at B j) = number B j" { assumption }
  unfold_at l1 [ee, l2]; have nn "number B i = number B j" { rewrite [h11] }
  unfold_at h1 [word_ok_def]
  have r "(start_at B i = start_at B j ==> i = j) /\ (done_at B i = done_at B j ==> i = j) /\ ~(start_at B i = done_at B j)" { apply h12 >> assumption }
  cases r; have z "start_at B i = start_at B j ==> i = j" { assumption }; apply z; assumption
qed

theorem lead_give: !f act B M e n h a v out gave b L l o j. lead f act B M e n h a v out gave ==>
  moves o f act h 0 M n a b L l ==> child B j ==> ~gave j ==> tells_word act v (start_at B j) (number B j) ==>
  covers (may_see B out) (part_reads B j) ==> covers (may_set B out) (part_writes B j) ==>
  l = n + 1 /\ (!t. t <= n ==> L t = M t) /\ start_note B L j (n + 1) /\ owed b = owed a /\
  lead f act B L e l h b (pass v) (UPDATE out j T) (UPDATE gave j T) /\
  turn f act B v out gave (pass v) (UPDATE out j T) (UPDATE gave j T)
proof
  intro; have ps "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n 0 a /\ (!t. owed a t ==> t <= n /\ writer (M t) = 0) /\ (!q. seen a q <= n)" { apply lead_parts "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have tw "tells_word act v (start_at B j) (number B j)" { assumption }; unfold_at tw [tells_word_def, pc, bk]
  have ar "act (counter (core a)) = Last 8 T t x" { assumption }
  have bx "bank (core a) x = start_at B j" { assumption }
  have bt "aget 1 (bank (core a)) t = number B j" { assumption }
  have m1 "store_last 8 T t x 0 M n a b L l" { apply moves_last "o" "f" "act" "h" >> assumption }
  cases ps
  have lw "(?g. L = UPDATE M (n + 1) (Note 0 (cell 8 (start_at B j)) g)) /\ l = n + 1 /\ owed b = owed a /\ core b = pass (core a) /\ rises a b /\ writer (L (n + 1)) = 0 /\ spans (L (n + 1)) = cell 8 (start_at B j) /\ load 8 (carries (L (n + 1))) (start_at B j) = number B j /\ (!q. ~cell 8 (start_at B j) q ==> seen b q = seen a q) /\ (!q. cell 8 (start_at B j) q ==> seen b q = n + 1)"
  { apply last_word "t" "x" { assumption } { assumption } { assumption } { apply word_small >> assumption } }
  cases lw
  have le "L = UPDATE M (n + 1) (Note 0 (cell 8 (start_at B j)) g)" { assumption }
  have ln "l = n + 1" { assumption }
  have oo "owed b = owed a" { assumption }
  have same "!u. u <= n ==> L u = M u" { intro; rewrite [le]; apply update_off; arith }
  have sn "start_note B L j (n + 1)" { unfold [start_note_def]; conjs >> assumption }
  have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have offs "!q. ~word_byte B q ==> seen b q = seen a q" { intro; have g0 "!q. ~cell 8 (start_at B j) q ==> seen b q = seen a q" { assumption }; apply g0; intro; have no "word_byte B q" { apply start_cell "B" "j" >> assumption }; absurd }
  have wk "word_ok B" { assumption }
  have hn "held (reach_set B (UPDATE out j T)) z 0 L (n + 1) h b (pass v)"
  { have h0 "held (reach_set B (UPDATE out j T)) z 0 M n h a v" { apply held_less "reach_set B out" { assumption } { intro; apply reach_less "B" "out" "j"; assumption } }
    have h1x "held (reach_set B (UPDATE out j T)) z 0 (UPDATE M (n + 1) (Note 0 (cell 8 (start_at B j)) g)) (n + 1) h a v"
    { apply held_grow { assumption } { intro; have sp "spans (Note 0 (cell 8 (start_at B j)) g) q" { assumption }; unfold_at sp [spans_def]; have w1 "word_byte B q" { apply start_cell "B" "j" >> assumption }; have w2 "~word_byte B q" { apply reach_not_word "B" "UPDATE out j T" >> assumption }; absurd } }
    rewrite [le]; apply held_shift "reach_set B (UPDATE out j T)" "z" "0" "UPDATE M (n + 1) (Note 0 (cell 8 (start_at B j)) g)" "n + 1" "h" "a" "v" { assumption } { assumption }
    { intro; apply offs; apply reach_not_word "B" "UPDATE out j T" >> assumption } { assumption }
    { have cb "core b = pass (core a)" { assumption }; rewrite [cb, shed_pass, shed_pass, sv] } { intro; rewrite [pass_memory] } }
  conjs { assumption } { assumption } { assumption } { assumption }
  { unfold [lead_def]; rewrite [ln]; conjs { assumption } { apply fresh_grow "B" "M" "L" "e" "n" >> assumption } { arith }
    { have td "tidy B M e n 0 a" { assumption }; unfold_at td [tidy_def]; unfold [tidy_def]; intro
      have g0 "!t q. e < t ==> t <= n ==> word_byte B q ==> spans (M t) q ==> (?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = 0 /\ owed a t" { assumption }
      by_cases "t' = n + 1" { have tn "t' = n + 1" { assumption }; left; exists "j"; split { assumption } { left; rewrite [tn]; assumption } }
      { have tl "t' <= n" { arith }; have sm "L t' = M t'" { apply same; assumption }
        have sp "spans (M t') q" { have z "spans (L t') q" { assumption }; unfold_at z [sm]; assumption }
        have r "(?j. child B j /\ (start_note B M j t' \/ done_note B M j t')) \/ writer (M t') = 0 /\ owed a t'" { apply g0 "t'" "q" >> assumption }
        cases r { have e1 "start_note B L j' t' = start_note B M j' t'" { apply start_same; assumption }; have e2 "done_note B L j' t' = done_note B M j' t'" { apply done_same; assumption }
          left; exists "j'"; rewrite [e1, e2]; split >> assumption }
        { right; rewrite [sm, oo]; split >> assumption } } }
    { intro; have ob "owed b t'" { assumption }; unfold_at ob [oo]; have g0 "!t. owed a t ==> t <= n /\ writer (M t) = 0" { assumption }; have r "t' <= n /\ writer (M t') = 0" { apply g0; assumption }
      cases r; have sm "L t' = M t'" { apply same; assumption }; rewrite [sm]; split { arith } { assumption } }
    { intro; by_cases "cell 8 (start_at B j) q" { have g0 "!q. cell 8 (start_at B j) q ==> seen b q = n + 1" { assumption }; have e1 "seen b q = n + 1" { apply g0; assumption }; rewrite [e1]; arith }
      { have g0 "!q. ~cell 8 (start_at B j) q ==> seen b q = seen a q" { assumption }; have e1 "seen b q = seen a q" { apply g0; assumption }; have g2 "!q. seen a q <= n" { assumption }; note k g2 "q"; rewrite [e1]; arith } }
    { exists "z"; assumption }
    { intro; have oj "UPDATE out j T j'" { assumption }; unfold_at oj [set_true]; rewrite [set_true]
      have g0 "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }
      by_cases "j' = j"
      { have jj "j' = j" { assumption }; conjs { rewrite [jj]; assumption } { left; assumption }
        { rewrite [jj]; intro; have mine "reach_set B out q"
          { have po "part_owns B j q" { assumption }; unfold_at po [part_owns_def, own_def]; have c1 "covers (may_see B out) (part_reads B j)" { assumption }; have c2 "covers (may_set B out) (part_writes B j)" { assumption }; unfold_at c1 [covers_def]; unfold_at c2 [covers_def]
            unfold [reach_set_def, own_def]; have z "part_reads B j q \/ part_writes B j q" { assumption }; cases z { left; have y "!q. part_reads B j q ==> may_see B out q" { assumption }; apply y; assumption } { right; have y "!q. part_writes B j q ==> may_set B out q" { assumption }; apply y; assumption } }
          have no "~word_byte B q" { apply reach_not_word "B" "out" >> assumption }; absurd } }
      { have oo2 "out j'" { have z "j' = j \/ out j'" { assumption }; cases z { absurd } { assumption } }; have r "child B j' /\ gave j' /\ !q. part_owns B j' q ==> ~word_byte B q" { apply g0; assumption }; cases r; conjs { assumption } { right; assumption } { assumption } } }
    { intro; rewrite [set_true]; by_cases "j' = j" { left; assumption }
      { right; have g0 "!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j" { assumption }
        by_cases "t' = n + 1"
        { have tn "t' = n + 1" { assumption }; have z "start_note B L j' t'" { assumption }; unfold_at z [tn]
          have jj "j' = j" { apply start_unique "B" "L" "j'" "j" "n + 1" >> assumption }; absurd }
        { have tl "t' <= n" { arith }; have e1 "start_note B L j' t' = start_note B M j' t'" { apply start_same; apply same; assumption }
          have z "start_note B L j' t'" { assumption }; unfold_at z [e1]; have no "~owed a t'" { have zz "~owed b t'" { assumption }; unfold_at zz [oo]; assumption }
          apply g0 "j'" "t'" >> assumption } } }
    { intro; rewrite [set_true]; right; have g0 "!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j" { assumption }
      have tl "t' <= n" { by_cases "t' = n + 1" { have tn "t' = n + 1" { assumption }; have z "done_note B L j' t'" { assumption }; unfold_at z [tn]; have no "~done_note B L j' (n + 1)" { apply start_or_done "B" "L" "j" "j'" >> assumption }; absurd } { arith } }
      have e1 "done_note B L j' t' = done_note B M j' t'" { apply done_same; apply same; assumption }
      have z "done_note B L j' t'" { assumption }; unfold_at z [e1]; apply g0 "j'" "t'" >> assumption }
    { intro
      have g1 "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }
      have g0 "!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j" { assumption }
      have g2 "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
      have oj "UPDATE out j T j'" { assumption }; unfold_at oj [set_true]
      have cj "child B j'" { by_cases "j' = j" { have jj "j' = j" { assumption }; rewrite [jj]; assumption } { have z "j' = j \/ out j'" { assumption }; cases z { absurd } { have r "child B j' /\ gave j' /\ !q. part_owns B j' q ==> ~word_byte B q" { apply g1; assumption }; cases r; assumption } } }
      have tl "t' <= n" { by_cases "t' = n + 1" { have tn "t' = n + 1" { assumption }; have z "done_note B L j' t'" { assumption }; unfold_at z [tn]; have no "~done_note B L j' (n + 1)" { apply start_or_done "B" "L" "j" "j'" >> assumption }; absurd } { arith } }
      have e1 "done_note B L j' t' = done_note B M j' t'" { apply done_same; apply same; assumption }
      have dm "done_note B M j' t'" { have z "done_note B L j' t'" { assumption }; unfold_at z [e1]; assumption }
      by_cases "j' = j"
      { have jj "j' = j" { assumption }; have gj "gave j'" { apply g0 "j'" "t'" >> assumption }; unfold_at gj [jj]; absurd }
      { have oj2 "out j'" { have z "j' = j \/ out j'" { assumption }; cases z { absurd } { assumption } }
        have c "came f act B M n h j' (memory v) a t'" { apply g2 >> assumption }
        have r1 "child B j' /\ gave j' /\ !q. part_owns B j' q ==> ~word_byte B q" { apply g1; assumption }; cases r1
        rewrite [pass_memory]; apply came_grow "f" "act" "B" "M" "L" "n" "h" "j'" "memory v" "a" { assumption } { assumption } { assumption } { rewrite [oo]; intro; assumption }
        { intro; have sw "spans (L (n + 1)) q" { assumption }; have sp "spans (L (n + 1)) = cell 8 (start_at B j)" { assumption }; unfold_at sw [sp]
          have w1 "word_byte B q" { apply start_cell "B" "j" >> assumption }
          have w2 "~word_byte B q" { have y "!q. part_owns B j' q ==> ~word_byte B q" { assumption }; note yq y "q"; intro; have f1 "~word_byte B q" { apply yq; assumption }; absurd }; absurd } } }
    { intro
      have a1 "UPDATE out j T i" { assumption }; have a2 "UPDATE out j T j'" { assumption }; unfold_at a1 [set_true]; unfold_at a2 [set_true]
      have b1 "i = j \/ out i" { assumption }; have b2 "j' = j \/ out j'" { assumption }
      have pw "part_writes B i q" { assumption }; have po "part_owns B j' q" { assumption }
      have g0 "!i j q. out i ==> out j ==> ~(i = j) ==> part_writes B i q ==> ~part_owns B j q" { assumption }
      have c1 "covers (may_see B out) (part_reads B j)" { assumption }; have c2 "covers (may_set B out) (part_writes B j)" { assumption }; unfold_at c1 [covers_def]; unfold_at c2 [covers_def]
      have rd "!q. part_reads B j q ==> may_see B out q" { assumption }; have wr "!q. part_writes B j q ==> may_set B out q" { assumption }
      by_cases "i = j"
      { have ij "i = j" { assumption }; have oj "out j'" { cases b2 { have jj "j' = j" { assumption }; have eq "i = j'" { rewrite [ij, jj] }; absurd } { assumption } }
        unfold_at pw [ij]; have ms "may_set B out q" { apply wr; assumption }; have no "~part_owns B j' q" { apply set_not_part "B" "out" >> assumption }; absurd }
      { have oi "out i" { cases b1 { absurd } { assumption } }
        by_cases "j' = j"
        { have jj "j' = j" { assumption }; unfold_at po [jj]; have po2 "part_owns B j q" { assumption }; unfold_at po2 [part_owns_def, own_def]
          have z "part_reads B j q \/ part_writes B j q" { assumption }; cases z
          { have ms "may_see B out q" { apply rd; assumption }; unfold_at ms [may_see_def]; have no "~part_writes B i q" { have y "!j. out j ==> ~part_writes B j q" { assumption }; apply y; assumption }; absurd }
          { have ms "may_set B out q" { apply wr; assumption }; have no "~part_owns B i q" { apply set_not_part "B" "out" >> assumption }; have yes "part_owns B i q" { unfold [part_owns_def]; apply own_right; assumption }; absurd } }
        { have oj "out j'" { cases b2 { absurd } { assumption } }; have no "~part_owns B j' q" { apply g0 "i" "j'" >> assumption }; absurd } } } }
  { unfold [turn_def]; right; right; left; exists "j"; conjs { assumption } { assumption } { simp } { simp } { simp } }
qed
