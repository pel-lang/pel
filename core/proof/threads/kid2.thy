theorem start_same: !B M L j t. L t = M t ==> start_note B L j t = start_note B M j t
proof intro; unfold [start_note_def]; rewrite [h1] qed

theorem done_same: !B M L j t. L t = M t ==> done_note B L j t = done_note B M j t
proof intro; unfold [done_note_def]; rewrite [h1] qed

theorem fresh_grow: !B M L e n h. (!t. t <= n ==> L t = M t) ==> e <= n ==> fresh B M e h ==> fresh B L e h
proof
  intro; unfold_at h3 [fresh_def]; unfold [fresh_def]; intro
  have k "unused M e h (start_at B j) (number B j) /\ unused M e h (done_at B j) (number B j)" { apply h3; assumption }
  have g "!x v. unused M e h x v ==> unused L e h x v"
  { intro; unfold_at h5 [unused_def]; unfold [unused_def]; split { assumption }
    { intro; have s "L t = M t" { apply h1; arith }
      have r "(!q. cell 8 x q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) x) WORD = v)" { apply h6 { assumption } { exists "q"; split { assumption } { unfold_at h9 [s]; assumption } } }
      rewrite [s]; assumption } }
  cases k; split { apply g; assumption } { apply g; assumption }
qed

theorem set_out_grow: !f act B Q M L h j m s n. (!t. t <= n ==> L t = M t) ==> s <= n ==> set_out f act B Q M h j m s ==> set_out f act B Q L h j m s
proof
  intro; unfold_at h3 [set_out_def]; have y "!q. part_owns B j q ==> ~word_byte B q /\ m q = newest M h s q" { assumption }; unfold [set_out_def]; conjs { assumption } { assumption }
  { intro; have k "~word_byte B q /\ m q = newest M h s q" { apply y; assumption }
    have e "newest L h s q = newest M h s q" { apply newest_before; intro; apply h1; arith }
    rewrite [e]; assumption }
qed

theorem intends_is: !i a M n b L. intends i a M n b L ==>
  (!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = i /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a
proof
  intro; unfold_at h1 [intends_def]
  conjs >> { { intro; rewrite [h1]; apply update_off; arith } | { rewrite [h1, update_at, writer_def] } | { intro; rewrite [h9] } | assumption }
qed

theorem child_not: !B j. child B j ==> ~(j = 0)
proof intro; unfold_at h1 [child_def]; arith qed

theorem ground_promise: !B M e n h j a b L. ground B M e n h j a ==> child B j ==> intends j a M n b L ==> ground B L e (n + 1) h j b
proof
  intro
  have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = j /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a" { apply intends_is; assumption }
  cases i1; have g1 "ground B M e n h j a" { assumption }; unfold_at g1 [ground_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  have ow "!t. owed b t <=> owed a t \/ t = n + 1" { assumption }
  have wr "writer (L (n + 1)) = j" { assumption }
  have td "tidy B M e n j a" { assumption }; unfold_at td [tidy_def]
  have nz "~(j = 0)" { apply child_not "B"; assumption }
  have low "!s. s <= n + 1 ==> start_note B L j s ==> s <= n"
  { intro; by_cases "s = n + 1" { have x "start_note B L j s" { assumption }; unfold_at x [start_note_def]; have w0 "writer (L s) = 0" { assumption }; have w1 "writer (L s) = j" { rewrite [h21]; assumption }; arith } { arith } }
  unfold [ground_def]; conjs { assumption } { apply fresh_grow "B" "M" "L" "e" "n" >> assumption } { arith }
  { unfold [tidy_def]; intro; by_cases "t = n + 1"
    { have tn "t = n + 1" { assumption }; right; split { rewrite [tn]; assumption } { rewrite [ow]; right; assumption } }
    { have le "t <= n" { arith }; have s "L t = M t" { apply same; assumption }
      have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = j /\ owed a t" { have g "!t q. e < t ==> t <= n ==> word_byte B q ==> spans (M t) q ==> (?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = j /\ owed a t" { assumption }; apply g "t" "q" { assumption } { assumption } { assumption } { have z "spans (L t) q" { assumption }; unfold_at z [s]; assumption } }
      cases r
      { have e1 "start_note B L j' t = start_note B M j' t" { apply start_same; assumption }; have e2 "done_note B L j' t = done_note B M j' t" { apply done_same; assumption }
        left; exists "j'"; rewrite [e1, e2]; split >> assumption }
      { right; rewrite [s, ow]; split { assumption } { left; assumption } } } }
  { intro; have o "owed a t \/ t = n + 1" { have z "owed b t" { assumption }; unfold_at z [ow]; assumption }
    by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; split { arith } { rewrite [tn]; assumption } }
    { have oa "owed a t" { cases o { assumption } { absurd } }; have r "t <= n /\ writer (M t) = j" { have g "!t. owed a t ==> t <= n /\ writer (M t) = j" { assumption }; apply g; assumption }
      cases r; have s "L t = M t" { apply same; assumption }; rewrite [s]; split { arith } { assumption } } }
  { intro; have l1 "s <= n" { apply low >> assumption }; have l2 "r <= n" { apply low >> assumption }
    have e1 "start_note B L j s = start_note B M j s" { apply start_same; apply same; assumption }
    have e2 "start_note B L j r = start_note B M j r" { apply start_same; apply same; assumption }
    have s1 "start_note B M j s" { have z "start_note B L j s" { assumption }; unfold_at z [e1]; assumption }
    have s2 "start_note B M j r" { have z "start_note B L j r" { assumption }; unfold_at z [e2]; assumption }
    apply ground_one "B" "M" "e" "n" "h" "j" "a" >> assumption }
qed

theorem waiting_is: !f act B P Q M e n h j m a s. waiting f act B P Q M e n h j m a ==> e < s ==> s <= n ==> start_note B M j s ==>
  set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\
  (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)
proof intro; unfold_at h1 [waiting_def]; apply h5 >> assumption qed

theorem waiting_grow: !f act B P Q M L e n h j m a b. waiting f act B P Q M e n h j m a ==>
  (!t. t <= n ==> L t = M t) ==> ~start_note B L j (n + 1) ==> core b = core a ==> seen b = seen a ==>
  (!t. owed a t ==> owed b t) ==>
  (!s q. e < s ==> s <= n ==> start_note B M j s ==> part_owns B j q ==> spans (L (n + 1)) q ==> writer (L (n + 1)) = j /\ owed b (n + 1)) ==>
  waiting f act B P Q L e (n + 1) h j m b
proof
  intro; unfold [waiting_def]; split { unfold_at h1 [waiting_def]; rewrite [h4]; assumption }
  { intro; have le "s <= n" { by_cases "s = n + 1" { have z "start_note B L j s" { assumption }; have z2 "start_note B L j (n + 1)" { unfold_at z [h11]; assumption }; absurd } { arith } }
    have e1 "start_note B L j s = start_note B M j s" { apply start_same; apply h2; assumption }
    have s1 "start_note B M j s" { have z "start_note B L j s" { assumption }; unfold_at z [e1]; assumption }
    have r "set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { apply waiting_is "f" "act" "B" "P" "Q" "M" "e" "n" "h" >> assumption }
    cases r
    conjs { apply set_out_grow "f" "act" "B" "Q" "M" "L" "h" "j" "m" "s" "n" >> assumption }
    { rewrite [h5]; assumption }
    { intro; by_cases "t = n + 1"
      { have tn "t = n + 1" { assumption }; rewrite [tn]; have sp "spans (L t) q" { assumption }; unfold_at sp [tn]; apply h7 "s" "q" >> assumption }
      { have tl "t <= n" { arith }; have sm "L t = M t" { apply h2; assumption }; have sp "spans (L t) q" { assumption }; unfold_at sp [sm]
        have k "writer (M t) = j /\ owed a t" { have g "!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t" { assumption }; apply g "t" "q" >> assumption }
        cases k; rewrite [sm]; split { assumption } { apply h6; assumption } } } }
qed

theorem working_promise: !f act B Q M e n h j m a b L. working f act B Q M e n h j m a ==> child B j ==> intends j a M n b L ==>
  working f act B Q L e (n + 1) h j m b
proof
  intro; have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = j /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a" { apply intends_is; assumption }
  cases i1; unfold_at h1 [working_def]
  have same "!t. t <= n ==> L t = M t" { assumption }
  have wf "wfloor b = wfloor a" { assumption }
  have e1 "start_note B L j s = start_note B M j s" { apply start_same; apply same; assumption }
  unfold [working_def]; exists "s"; exists "v"; conjs { assumption } { arith } { rewrite [e1]; assumption }
  { apply set_out_grow "f" "act" "B" "Q" "M" "L" "h" "j" "m" "s" "n" >> assumption }
  { rewrite [wf]; assumption }
  { apply held_promise "part_owns B j" "\q. s" "j" "M" "n" "h" "a" >> assumption }
  { assumption }
qed

theorem leaves_less: !w l i p v M n a b to N k. leaves w l i p v M n a b to N k ==> !t. owed b t ==> owed a t
proof
  intro; cases "l:bool"
  { unfold_at h1 [h3]; obtain "?m. puts w p v m /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note i (cell w p) m) /\ k = n + 1 /\ owed b = owed a" { apply leaves_new "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    have oo "owed b = owed a" { assumption }; unfold_at h2 [oo]; assumption }
  { unfold_at h1 [h3]; have all "owed a to /\ spans (M to) = cell w p /\ puts w p v (carries (M to)) /\ N = M /\ k = n /\ owed b = (\t. owed a t /\ ~(t = to))" { apply leaves_old "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    cases all; have oo "owed b = (\t. owed a t /\ ~(t = to))" { assumption }; unfold_at h2 [oo]; assumption }
qed

theorem does_less: !x o f h i M n a b N k. does x o f h i M n a b N k ==> !t. owed b t ==> owed a t
proof
  apply act_induct
  { intro; unfold_at h1 [does_def]; absurd }
  { intro; unfold_at h1 [does_def]; apply plain_owed "f" "h" "i" "M" "n" "a" "b" >> assumption }
  { intro; unfold_at h1 [does_def, call_def]; unfold_at h2 [h7]; assumption }
  { intro; unfold_at h1 [does_def, load_first_def]; have oo "owed b = owed a" { assumption }; unfold_at h2 [oo]; assumption }
  { intro; unfold_at h1 [does_def, store_last_def]; apply leaves_less "x0" "x1" "i" "bank (core a) x3" "aget 1 (bank (core a)) x2" "M" "n" "a" "b" "to" "N" "k" >> assumption }
  { intro; unfold_at h1 [does_def, fence_def]; have oo "owed b = owed a" { assumption }; unfold_at h2 [oo]; assumption }
  { intro; unfold_at h1 [does_def]; cases h1
    { unfold_at h1 [swap_def]; apply leaves_less "x0" "x3" "i" "bank (core a) x6" "change x1 (load x0 (sight M h at) (bank (core a) x6)) x4 (aget 1 (bank (core a)) x4)" "M" "n" "a" "b" "to" "N" "k" >> assumption }
    { have rf "refused o x0 x2 x5 x6 h i M n a b" { assumption }; unfold_at rf [refused_def]; have oo "owed b = owed a" { assumption }; unfold_at h2 [oo]; assumption } }
qed

theorem moves_ahead: !o f act h i M n a b L l c N k. moves o f act h i M n a b L l ==> alone f act h i b L l c N k ==> (!t. ~owed c t) ==>
  (!t. owed a t ==> t <= n) ==> !t. owed b t ==> wfloor b < t /\ (!q. spans (L t) q ==> seen b q < t)
proof
  intro; unfold_at h1 [moves_def]
  have d "drops M n a b L l" { apply drops_does "act (counter (core a))" "o" "f" "h" "i"; assumption }; unfold_at d [drops_def]
  have oa "owed a t" { have g "!t. owed b t ==> owed a t" { apply does_less "act (counter (core a))" "o" "f" "h" "i" "M" "n" "a" "b" "L" "l"; assumption }; apply g; assumption }
  have le "t <= n" { apply h4; assumption }
  apply ahead_ever "f" "act" "h" "i" "b" "L" "l" "c" "N" "k" "t" >> { assumption | arith }
qed

theorem ground_less: !B M e n h j a b. ground B M e n h j a ==> (!t. owed b t ==> owed a t) ==>
  (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> ~word_byte B q) ==> ground B M e n h j b
proof
  intro; unfold_at h1 [ground_def]; unfold [ground_def]; conjs { assumption } { assumption } { assumption }
  { have td "tidy B M e n j a" { assumption }; unfold_at td [tidy_def]; unfold [tidy_def]; intro
    have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = j /\ owed a t" { apply h9 "t" "q" >> assumption }
    cases r { left; exists "j'"; split >> assumption }
    { right; split { assumption } { by_cases "owed b t" { assumption } { have no "~word_byte B q" { apply h3 "t" "q" >> assumption }; absurd } } } }
  { intro; apply h7; apply h2; assumption }
  { assumption }
qed

theorem child_owes: !f act h j a M n c N k. alone f act h j a M n c N k ==> alone f act h j a M n c N k /\ ((!t. ~owed c t) ==>
  !B P Q e m. child B j ==> waits f act B j P ==> leaves_alone f act Q ==> ground B M e n h j a ==>
    (waiting f act B P Q M e n h j m a \/ working f act B Q M e n h j m a) ==>
    !t q. owed a t ==> spans (M t) q ==> part_writes B j q /\ ?s. e < s /\ s < t /\ start_note B M j s)
proof
  apply alone_induct
  { intro; split { apply alone_rule1 } { intro; have no "~owed a t" { apply h1 }; absurd } }
  { intro; cases h2; split { apply alone_rule2 "f" "act" "h" "i" "a" "M" "n" "b" "L" "l" >> assumption }
    { intro
      have g0 "!u. owed a u ==> u <= n /\ writer (M u) = i" { apply ground_owed "B" "M" "e" "n" "h"; assumption }
      have low "!u. owed a u ==> u <= n" { intro; have r "u <= n /\ writer (M u) = i" { apply g0; assumption }; cases r; assumption }
      have up "!u. owed b u ==> wfloor b < u /\ (!q. spans (L u) q ==> seen b q < u)" { apply moves_ahead "T" "f" "act" "h" "i" "M" "n" "a" "b" "L" "l" "c" "N" "k" >> assumption }
      have K "!u p. owed b u ==> spans (L u) p ==> seen b p < u" { intro; have r "wfloor b < u /\ (!q. spans (L u) q ==> seen b q < u)" { apply up; assumption }; cases r; have z "!q. spans (L u) q ==> seen b q < u" { assumption }; apply z; assumption }
      have ih0 "!B P Q e m. child B i ==> waits f act B i P ==> leaves_alone f act Q ==> ground B L e l h i b ==> waiting f act B P Q L e l h i m b \/ working f act B Q L e l h i m b ==> (!t q. owed b t ==> spans (L t) q ==> part_writes B i q /\ (?s. e < s /\ s < t /\ start_note B L i s))" { apply h3; assumption }
      have near "alone f act h i a M n c N k" { apply alone_rule2 "f" "act" "h" "i" "a" "M" "n" "b" "L" "l" >> assumption }
      have la "wfloor a < t" { have le "t <= n" { apply low; assumption }; have r "wfloor a < t /\ (!q. spans (M t) q ==> seen a q < t)" { apply ahead_ever "f" "act" "h" "i" "a" "M" "n" "c" "N" "k" "t" >> assumption }; cases r; assumption }
      cases h9
      { have st "L = M /\ l = n /\ owed b = owed a /\ (waiting f act B P Q M e n h i m b \/ working f act B Q M e n h i m b)" { apply waiting_moves "f" "act" "B" "P" "Q" "M" "e" "n" "h" "i" "m" "a" "T" "b" >> assumption }
        cases st; have lm "L = M" { assumption }; have ln "l = n" { assumption }; have oo "owed b = owed a" { assumption }
        have gb "ground B M e n h i b" { apply ground_after "B" "M" "e" "n" "h" "i" "a" >> assumption }
        have sp "spans (L t) q" { rewrite [lm]; assumption }
        have ob "owed b t" { rewrite [oo]; assumption }
        have r0 "!u p. owed b u ==> spans (L u) p ==> part_writes B i p /\ (?s. e < s /\ s < u /\ start_note B L i s)" { apply ih0 "B" "P" "Q" "e" "m" { assumption } { assumption } { assumption } { rewrite [lm, ln]; assumption } { rewrite [lm, ln]; assumption } }
        have r "part_writes B i q /\ (?s. e < s /\ s < t /\ start_note B L i s)" { apply r0 >> assumption }
        unfold_at r [lm]; split { assumption } { exists "s"; conjs >> assumption } }
      { have st "(L = M /\ l = n /\ working f act B Q M e n h i m b /\ (!t. owed b t ==> owed a t) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> part_writes B i q)) \/ (Q (shed (core b)) /\ owed b = owed a /\ l = n + 1 /\ (?g. L = UPDATE M (n + 1) (Note i (cell 8 (done_at B i)) g)) /\ done_note B L i (n + 1) /\ ?s v. e < s /\ s <= n /\ start_note B M i s /\ held (part_owns B i) (\q. s) i M n h a v /\ part_run f act B i m v)" { apply working_moves "f" "act" "B" "Q" "M" "e" "n" "h" "i" "m" "a" "T" "b" >> assumption }
        cases st
        { have lm "L = M" { assumption }; have ln "l = n" { assumption }
          have wb "working f act B Q M e n h i m b" { assumption }
          have own_w "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> part_writes B i q" { assumption }
          unfold_at h9 [working_def]
          have so "set_out f act B Q M h i m s" { assumption }
          have gb "ground B M e n h i b" { apply ground_less "B" "M" "e" "n" "h" "i" "a" { assumption } { assumption }
            { intro; have pw "part_writes B i q'" { apply own_w "t'" "q'" >> assumption }; have po "part_owns B i q'" { unfold [part_owns_def]; apply own_right; assumption }; have no "~word_byte B q'" { apply set_out_off "f" "act" "B" "Q" "M" "h" "i" "m" "s" >> assumption }; absurd } }
          by_cases "owed b t"
          { have sp "spans (L t) q" { rewrite [lm]; assumption }
            have r0 "!u p. owed b u ==> spans (L u) p ==> part_writes B i p /\ (?s. e < s /\ s < u /\ start_note B L i s)" { apply ih0 "B" "P" "Q" "e" "m" { assumption } { assumption } { assumption } { rewrite [lm, ln]; assumption } { rewrite [lm, ln]; right; assumption } }
        have r "part_writes B i q /\ (?s. e < s /\ s < t /\ start_note B L i s)" { apply r0 >> assumption }
            unfold_at r [lm]; split { assumption } { exists "s'"; conjs >> assumption } }
          { split { apply own_w "t" "q" >> assumption } { exists "s"; conjs { assumption } { arith } { assumption } } } }
        { have oo "owed b = owed a" { assumption }
          have ca "!Q. leaves_alone f act Q ==> Q (shed (core b)) ==> (!t. owed b t ==> owed c t)" { apply finished_owes "f" "act" "h" "i" "b" "L" "l" "c" "N" "k"; assumption }
          have cl "!t. owed b t ==> owed c t" { apply ca "Q" >> assumption }
          have ob "owed b t" { rewrite [oo]; assumption }; have oc "owed c t" { apply cl; assumption }; have no "~owed c t" { apply h4 }; absurd } } } }
  { intro; cases h2; split { apply alone_rule3 "f" "act" "h" "i" "a" "M" "n" "b" "L" >> assumption }
    { intro
      have gp "ground B L e (n + 1) h i b" { apply ground_promise "B" "M" "e" "n" "h" "i" "a" >> assumption }
      have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = i /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a" { apply intends_is; assumption }
      cases i1
      have ow "!t. owed b t <=> owed a t \/ t = n + 1" { assumption }
      have same "!t. t <= n ==> L t = M t" { assumption }
      have wr "writer (L (n + 1)) = i" { assumption }
      have nz "~(i = 0)" { apply child_not "B"; assumption }
      have ns "~start_note B L i (n + 1)" { intro; have z "start_note B L i (n + 1)" { assumption }; unfold_at z [start_note_def]; have w0 "writer (L (n + 1)) = 0" { assumption }; arith }
      have phase "waiting f act B P Q L e (n + 1) h i m b \/ working f act B Q L e (n + 1) h i m b"
      { cases h9
        { left; apply waiting_grow "f" "act" "B" "P" "Q" "M" "L" "e" "n" "h" "i" "m" "a" { assumption } { assumption } { assumption } { assumption } { assumption } { intro; rewrite [ow]; left; assumption } { intro; split { assumption } { rewrite [ow]; right; simp } } }
        { right; apply working_promise "f" "act" "B" "Q" "M" "e" "n" "h" "i" "m" "a" >> assumption } }
      have ih0 "!B P Q e m. child B i ==> waits f act B i P ==> leaves_alone f act Q ==> ground B L e (n + 1) h i b ==> waiting f act B P Q L e (n + 1) h i m b \/ working f act B Q L e (n + 1) h i m b ==> (!t q. owed b t ==> spans (L t) q ==> part_writes B i q /\ (?s. e < s /\ s < t /\ start_note B L i s))" { apply h3; assumption }
      have r0 "!u p. owed b u ==> spans (L u) p ==> part_writes B i p /\ (?s. e < s /\ s < u /\ start_note B L i s)" { apply ih0 "B" "P" "Q" "e" "m" >> assumption }
      have g0 "!u. owed a u ==> u <= n /\ writer (M u) = i" { apply ground_owed "B" "M" "e" "n" "h"; assumption }
      have le "t <= n /\ writer (M t) = i" { apply g0; assumption }; cases le
      have st "L t = M t" { apply same; assumption }
      have ob "owed b t" { rewrite [ow]; left; assumption }
      have sp "spans (L t) q" { rewrite [st]; assumption }
      have r "part_writes B i q /\ (?s. e < s /\ s < t /\ start_note B L i s)" { apply r0 >> assumption }
      cases r; split { assumption }
      { exists "s"; have es "start_note B L i s = start_note B M i s" { apply start_same; apply same; arith }
        have z "start_note B L i s" { assumption }; unfold_at z [es]; conjs >> assumption } } }
qed
