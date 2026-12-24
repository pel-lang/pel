define gives f act B (Q:num -> mach -> bool) M (n:num) v out gave a b L l w o2 (g2:num -> bool) =
  ?j. child B j /\ ~gave j /\ o2 = UPDATE out j T /\ owed b = owed a /\ (!q. memory w q = memory v q) /\ g2 = UPDATE gave j T /\ l = n + 1 /\ start_note B L j (n + 1) /\ part_sound f act B j (Q j) (memory v) /\
    (!q. part_owns B j q ==> reach_set B out q) /\ part_fits B j;

theorem covers_fits: !B out j. covers (may_see B out) (part_reads B j) ==> covers (may_set B out) (part_writes B j) ==> part_fits B j
proof intro; unfold_at h1 [covers_def, may_see_def]; unfold_at h2 [covers_def, may_set_def]; unfold [part_fits_def, covers_def]; split { intro; have y "all_reads B q /\ (!j'. out j' ==> ~part_writes B j' q)" { apply h1; assumption }; cases y; assumption } { intro; have y "all_writes B q /\ (!j'. out j' ==> ~part_owns B j' q)" { apply h2; assumption }; cases y; assumption } qed

theorem covers_part: !B out j q. covers (may_see B out) (part_reads B j) ==> covers (may_set B out) (part_writes B j) ==> part_owns B j q ==> reach_set B out q
proof
  intro; unfold_at h1 [covers_def]; unfold_at h2 [covers_def]; unfold_at h3 [part_owns_def, own_def]; unfold [reach_set_def, own_def]
  cases h3 { left; apply h1; assumption } { right; apply h2; assumption }
qed

theorem lead_moves: !f act B Q Stop M e n h a v out gave b L l o. now f act B Q Stop v out gave ==> lead f act B M e n h a v out gave ==>
  moves o f act h 0 M n a b L l ==> (!t q. owed b t ==> spans (L t) q ==> seen b q < t) ==>
  ?w o2 g2. soon f B (Stop B) w o2 g2 /\ lead f act B L e l h b w o2 g2 /\ n <= l /\ (!t. t <= n ==> L t = M t) /\
    (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q) /\
    (!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b) /\
    (!j q. out j ==> o2 j ==> part_owns B j q ==> memory w q = memory v q) /\
    (L = M /\ l = n /\ g2 = gave \/ gives f act B Q M n v out gave a b L l w o2 g2)
proof
  intro
  have wk "word_ok B" { have z "lead f act B M e n h a v out gave" { assumption }; unfold_at z [lead_def]; assumption }
  have G "!w o2 g2. turn f act B v out gave w o2 g2 ==> soon f B (Stop B) w o2 g2" { intro; apply turn_soon "f" "act" "B" "Q" "Stop" "v" "out" "gave" >> assumption }
  have c "sort (act (counter v)) = 0 /\ rest_stop act v out \/ sort (act (counter v)) = 2 /\ call_stop f act B (Stop B) v out gave \/ sort (act (counter v)) = 4 /\ give_stop f act B Q (Stop B) v out gave \/ sort (act (counter v)) = 3 /\ take_stop f act B (Stop B) v out gave \/ sort (act (counter v)) = 1 /\ soon f B (Stop B) (step v f (may_see B out) (may_set B out)) out gave" { apply sort_now >> assumption }
  have sv "shed v = shed (core a)" { apply lead_shed "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have mv "moves o f act h 0 M n a b L l" { assumption }
  cases c
  { have z "rest_stop act v out" { assumption }; unfold_at z [rest_stop_def]
    have no "~(act (counter (core a)) = Rest)" { apply moves_rest "o" "f" "act" "h" "0" "M" "n" "a" "b" "L" "l"; assumption }; have yes "act (counter (core a)) = Rest" { have z "act (counter v) = Rest" { assumption }; unfold_at z [pc]; assumption }; absurd }
  { have z "call_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [call_stop_def]
    have r "L = M /\ l = n /\ (?u. lead f act B M e n h b u out gave /\ turn f act B v out gave u out gave /\ (!q. ~may_set B out q ==> memory u q = memory v q)) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q)" { apply lead_call "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "L" "l" "o" "keeps" "back" "w" >> assumption }
    cases r; have lm "L = M" { assumption }; have ln "l = n" { assumption }
    exists "u"; exists "out"; exists "gave"; rewrite [lm, ln]; conjs { apply G; assumption } { assumption } { arith } { intro; simp } { assumption } { intro; left; assumption }
    { intro; have g9 "!q. ~may_set B out q ==> memory u q = memory v q" { assumption }; apply g9; intro; have no "~part_owns B j q" { apply set_not_part "B" "out" >> assumption }; absurd }
    { left; conjs >> simp } }
  { have z "give_stop f act B Q (Stop B) v out gave" { assumption }; unfold_at z [give_stop_def]
    have r "l = n + 1 /\ (!t. t <= n ==> L t = M t) /\ start_note B L j (n + 1) /\ owed b = owed a /\ lead f act B L e l h b (pass v) (UPDATE out j T) (UPDATE gave j T) /\ turn f act B v out gave (pass v) (UPDATE out j T) (UPDATE gave j T)" { apply lead_give "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "L" "l" "o" "j" >> assumption }
    cases r; have oo "owed b = owed a" { assumption }
    exists "pass v"; exists "UPDATE out j T"; exists "UPDATE gave j T"; conjs { apply G; assumption } { assumption } { arith } { assumption } { rewrite [oo]; intro; absurd } { intro; left; rewrite [set_true]; right; assumption } { intro; rewrite [pass_memory] }
    { right; unfold [gives_def]; exists "j"; conjs { assumption } { assumption } { simp } { assumption } { intro; rewrite [pass_memory] } { simp } { assumption } { assumption } { assumption } { intro; apply covers_part "B" "out" "j" >> assumption } { apply covers_fits "B" "out" >> assumption } } }
  { have z "take_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [take_stop_def]
    have r "L = M /\ l = n /\ owed b = owed a /\ ((?w. lead f act B M e n h b w out gave /\ turn f act B v out gave w out gave /\ (!q. memory w q = memory v q)) \/ (?d w. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b /\ lead f act B M e n h b w (UPDATE out j F) gave /\ turn f act B v out gave w (UPDATE out j F) gave /\ (!i q. out i ==> ~(i = j) ==> part_owns B i q ==> memory w q = memory v q)))" { apply lead_word "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "L" "l" "o" "j" "t" "x" >> assumption }
    cases r; have lm "L = M" { assumption }; have ln "l = n" { assumption }; have oo "owed b = owed a" { assumption }
    have two "(?w. lead f act B M e n h b w out gave /\ turn f act B v out gave w out gave /\ (!q. memory w q = memory v q)) \/ (?d w. e < d /\ d <= n /\ done_note B M j d /\ d <= wfloor b /\ lead f act B M e n h b w (UPDATE out j F) gave /\ turn f act B v out gave w (UPDATE out j F) gave /\ (!i q. out i ==> ~(i = j) ==> part_owns B i q ==> memory w q = memory v q))" { assumption }
    cases two
    { exists "w"; exists "out"; exists "gave"; rewrite [lm, ln]; conjs { apply G; assumption } { assumption } { arith } { intro; simp } { rewrite [oo]; intro; absurd } { intro; left; assumption } { intro; have g9 "!q. memory w q = memory v q" { assumption }; apply g9 } { left; conjs >> simp } }
    { exists "w"; exists "UPDATE out j F"; exists "gave"; rewrite [lm, ln]; conjs { apply G; assumption } { assumption } { arith } { intro; simp } { rewrite [oo]; intro; absurd }
      { intro; rewrite [set_false]; by_cases "j' = j" { right; have jj "j' = j" { assumption }; exists "d"; rewrite [jj]; conjs >> assumption } { left; split >> assumption } }
      { intro; have o9 "UPDATE out j F j'" { assumption }; unfold_at o9 [set_false]; have g9 "!i q. out i ==> ~(i = j) ==> part_owns B i q ==> memory w q = memory v q" { assumption }; apply g9 "j'" "q" >> assumption }
      { left; conjs >> simp } } }
  { have aq "act (counter v) = Quiet" { have z "now f act B Q Stop v out gave" { assumption }; apply now_quiet "f" "act" "B" "Q" "Stop" "v" "out" "gave" >> assumption }
    have go "~(step v f (may_see B out) (may_set B out) = v)" { apply now_goes "f" "act" "B" "Q" "Stop" "v" "out" "gave" >> assumption }
    have r "L = M /\ l = n /\ lead f act B M e n h b (step v f (may_see B out) (may_set B out)) out gave /\ turn f act B v out gave (step v f (may_see B out) (may_set B out)) out gave /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set B out q)" { apply lead_quiet "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "L" "l" "o" >> assumption }
    cases r; have lm "L = M" { assumption }; have ln "l = n" { assumption }
    exists "step v f (may_see B out) (may_set B out)"; exists "out"; exists "gave"; rewrite [lm, ln]; conjs { assumption } { assumption } { arith } { intro; simp } { assumption } { intro; left; assumption }
    { intro; apply reaches_outside "f" "may_see B out" "may_set B out" { apply reaches_rule2; apply reaches_rule1 } { intro; have no "~part_owns B j q" { apply set_not_part "B" "out" >> assumption }; absurd } }
    { left; conjs >> simp } }
qed

theorem lead_promise: !f act B M e n h a v out gave b L. lead f act B M e n h a v out gave ==> intends 0 a M n b L ==>
  lead f act B L e (n + 1) h b v out gave
proof
  intro; have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = 0 /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a" { apply intends_is; assumption }
  cases i1
  have same "!t. t <= n ==> L t = M t" { assumption }
  have wr "writer (L (n + 1)) = 0" { assumption }
  have ow "!t. owed b t <=> owed a t \/ t = n + 1" { assumption }
  have ss "seen b = seen a" { assumption }
  have ld "lead f act B M e n h a v out gave" { assumption }; unfold_at ld [lead_def]
  have nd "!j t. child B j ==> t <= n + 1 ==> done_note B L j t ==> t <= n /\ done_note B M j t"
  { intro; by_cases "t = n + 1"
    { have tn "t = n + 1" { assumption }; have z "done_note B L j t" { assumption }; unfold_at z [tn]
      have x "writer (L (n + 1)) = j /\ spans (L (n + 1)) = cell 8 (done_at B j) /\ load 8 (carries (L (n + 1))) (done_at B j) = number B j" { apply done_is; assumption }
      have nz "~(j = 0)" { apply child_not "B"; assumption }; cases x; arith }
    { have tl "t <= n" { arith }; have e1 "done_note B L j t = done_note B M j t" { apply done_same; apply same; assumption }; have z "done_note B L j t" { assumption }; unfold_at z [e1]; split >> assumption } }
  unfold [lead_def]; conjs { assumption } { apply fresh_grow "B" "M" "L" "e" "n" >> assumption } { arith }
  { have td "tidy B M e n 0 a" { assumption }; unfold_at td [tidy_def]; unfold [tidy_def]; intro
    have g0 "!t q. e < t ==> t <= n ==> word_byte B q ==> spans (M t) q ==> (?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = 0 /\ owed a t" { assumption }
    by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; right; rewrite [tn, ow]; split { assumption } { right; simp } }
    { have tl "t <= n" { arith }; have sm "L t = M t" { apply same; assumption }
      have sp "spans (M t) q" { have z "spans (L t) q" { assumption }; unfold_at z [sm]; assumption }
      have r "(?j. child B j /\ (start_note B M j t \/ done_note B M j t)) \/ writer (M t) = 0 /\ owed a t" { apply g0 "t" "q" >> assumption }
      cases r { have e1 "start_note B L j t = start_note B M j t" { apply start_same; assumption }; have e2 "done_note B L j t = done_note B M j t" { apply done_same; assumption }
        left; exists "j"; rewrite [e1, e2]; split >> assumption }
      { right; rewrite [sm, ow]; split { assumption } { left; assumption } } } }
  { intro; have o "owed a t \/ t = n + 1" { have z "owed b t" { assumption }; unfold_at z [ow]; assumption }
    by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; rewrite [tn]; split { arith } { assumption } }
    { have oa "owed a t" { cases o { assumption } { absurd } }; have g0 "!t. owed a t ==> t <= n /\ writer (M t) = 0" { assumption }; have r "t <= n /\ writer (M t) = 0" { apply g0; assumption }
      cases r; have sm "L t = M t" { apply same; assumption }; rewrite [sm]; split { arith } { assumption } } }
  { rewrite [ss]; intro; have g0 "!q. seen a q <= n" { assumption }; note k g0 "q"; arith }
  { exists "z"; apply held_promise "reach_set B out" "z" "0" "M" "n" "h" "a" >> assumption }
  { assumption }
  { intro; by_cases "t = n + 1" { have tn "t = n + 1" { assumption }; have yes "owed b t" { rewrite [ow]; right; assumption }; absurd }
    { have tl "t <= n" { arith }; have e1 "start_note B L j t = start_note B M j t" { apply start_same; apply same; assumption }; have z "start_note B L j t" { assumption }; unfold_at z [e1]
      have no "~owed a t" { intro; have yes "owed b t" { rewrite [ow]; left; assumption }; absurd }
      have g0 "!j t. child B j ==> e < t ==> t <= n ==> start_note B M j t ==> ~owed a t ==> gave j" { assumption }; apply g0 "j" "t" >> assumption } }
  { intro; have r "t <= n /\ done_note B M j t" { apply nd >> assumption }; cases r
    have g0 "!j t. child B j ==> e < t ==> t <= n ==> done_note B M j t ==> gave j" { assumption }; apply g0 "j" "t" >> assumption }
  { intro; have g1 "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }
    have cj "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply g1; assumption }; cases cj
    have r "t <= n /\ done_note B M j t" { apply nd >> assumption }; cases r
    have g2 "!j t. out j ==> e < t ==> t <= n ==> done_note B M j t ==> came f act B M n h j (memory v) a t" { assumption }
    have c "came f act B M n h j (memory v) a t" { apply g2 >> assumption }
    apply came_grow "f" "act" "B" "M" "L" "n" "h" "j" "memory v" "a" { assumption } { assumption } { assumption } { intro; rewrite [ow]; left; assumption } { intro; split { assumption } { rewrite [ow]; right; simp } } }
  { assumption }
qed

theorem parent_owes: !f act h i a M n c N k. alone f act h i a M n c N k ==> alone f act h i a M n c N k /\ (i = 0 ==> (!t. ~owed c t) ==>
  !B Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B M e n h a v out gave ==>
    !t q. owed a t ==> spans (M t) q ==> all_writes B q /\ !j. out j ==> part_owns B j q ==> ?d. e < d /\ d < t /\ done_note B M j d)
proof
  apply alone_induct
  { intro; split { apply alone_rule1 } { intro; have no "~owed a t" { apply h2 }; absurd } }
  { intro; cases h2; split { apply alone_rule2 "f" "act" "h" "i" "a" "M" "n" "b" "L" "l" >> assumption }
    { intro
      have z0 "i = 0" { assumption }
      have mv "moves T f act h 0 M n a b L l" { have z "moves T f act h i M n a b L l" { assumption }; unfold_at z [z0]; assumption }
      have al "alone f act h 0 b L l c N k" { have z "alone f act h i b L l c N k" { assumption }; unfold_at z [z0]; assumption }
      have lw "(!t. owed a t ==> t <= n) /\ (!q. seen a q <= n)" { apply lead_low "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }; cases lw
      have up "!u. owed b u ==> wfloor b < u /\ (!q. spans (L u) q ==> seen b q < u)" { apply moves_ahead "T" "f" "act" "h" "0" "M" "n" "a" "b" "L" "l" "c" "N" "k" >> assumption }
      have K "!u p. owed b u ==> spans (L u) p ==> seen b p < u" { intro; have r "wfloor b < u /\ (!q. spans (L u) q ==> seen b q < u)" { apply up; assumption }; cases r; have z "!q. spans (L u) q ==> seen b q < u" { assumption }; apply z; assumption }
      have LB "lead f act B M e n h a v out gave" { assumption }
      obtain "?C. kin gave B C /\ now f act C Q Stop v out gave" { apply soon_now >> assumption }
      have LC "lead f act C M e n h a v out gave" { apply kin_lead "f" "act" "B" >> assumption }
      have og "!j. out j ==> gave j" { have z "lead f act B M e n h a v out gave" { assumption }; unfold_at z [lead_def]; intro; have y "!j. out j ==> child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { assumption }; have x "child B j /\ gave j /\ !q. part_owns B j q ==> ~word_byte B q" { apply y; assumption }; cases x; assumption }
      have ca "all_writes C = all_writes B" { have z "kin gave B C" { assumption }; unfold_at z [kin_def]; assumption }
      have cd "done_note C M = done_note B M" { apply kin_done "gave"; assumption }
      have co "!j. out j ==> part_owns C j = part_owns B j" { intro; apply kin_owns "gave" { assumption } { apply og; assumption } }
      have FC "all_writes C q /\ (!j. out j ==> part_owns C j q ==> (?d. e < d /\ d < t /\ done_note C M j d))"
      {
      obtain "?w o2 g2. soon f C (Stop C) w o2 g2 /\ lead f act C L e l h b w o2 g2 /\ n <= l /\ (!t. t <= n ==> L t = M t) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set C out q) /\ (!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note C M j d /\ d <= wfloor b) /\ (!j q. out j ==> o2 j ==> part_owns C j q ==> memory w q = memory v q) /\ (L = M /\ l = n /\ g2 = gave \/ gives f act C Q M n v out gave a b L l w o2 g2)" { apply lead_moves "f" "act" "C" "Q" "Stop" "M" "e" "n" "h" "a" "v" "out" "gave" "b" "L" "l" "T" >> assumption }
      have same "!t. t <= n ==> L t = M t" { assumption }
      have tn "t <= n" { have g "!t. owed a t ==> t <= n" { assumption }; apply g; assumption }
      have sm "L t = M t" { apply same; assumption }
      have ch "!j. out j ==> o2 j \/ ?d. e < d /\ d <= n /\ done_note C M j d /\ d <= wfloor b" { assumption }
      by_cases "owed b t"
      { have sf "soon f C (Stop C) w o2 g2" { assumption }
        have ih0 "!C Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f C (Stop C) v out gave ==> lead f act C L e l h b v out gave ==> (!t q. owed b t ==> spans (L t) q ==> all_writes C q /\ (!j. out j ==> part_owns C j q ==> (?d. e < d /\ d < t /\ done_note C L j d)))" { apply h3 >> assumption }
        have r0 "!u p. owed b u ==> spans (L u) p ==> all_writes C p /\ (!j. o2 j ==> part_owns C j p ==> (?d. e < d /\ d < u /\ done_note C L j d))" { apply ih0 "C" "Q" "Stop" "e" "w" "o2" "g2" >> assumption }
        have r1 "all_writes C q /\ (!j. o2 j ==> part_owns C j q ==> (?d. e < d /\ d < t /\ done_note C L j d))" { apply r0 "t" "q" { assumption } { rewrite [sm]; assumption } }
        cases r1; split { assumption }
        { intro; have k "o2 j \/ ?d. e < d /\ d <= n /\ done_note C M j d /\ d <= wfloor b" { apply ch; assumption }; cases k
          { have g "!j. o2 j ==> part_owns C j q ==> (?d. e < d /\ d < t /\ done_note C L j d)" { assumption }
            obtain "?d. e < d /\ d < t /\ done_note C L j d" { apply g >> assumption }
            exists "d"; have e1 "done_note C L j d = done_note C M j d" { apply done_same; apply same; arith }; have z "done_note C L j d" { assumption }; unfold_at z [e1]; conjs >> assumption }
          { have u1 "wfloor b < t /\ (!q. spans (L t) q ==> seen b q < t)" { apply up; assumption }; cases u1; exists "d"; conjs { assumption } { arith } { assumption } } } }
      { have ms "may_set C out q" { have g "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> may_set C out q" { assumption }; apply g "t" "q" >> assumption }
        split { have z "may_set C out q" { assumption }; unfold_at z [may_set_def]; assumption }
        { intro; have no "~part_owns C j q" { apply set_not_part "C" "out" >> assumption }; absurd } }}
      cases FC; split { have x "all_writes C q" { assumption }; unfold_at x [ca]; assumption }
      { intro; have oc "part_owns C j = part_owns B j" { apply co; assumption }
        have g "!j. out j ==> part_owns C j q ==> (?d. e < d /\ d < t /\ done_note C M j d)" { assumption }
        obtain "?d. e < d /\ d < t /\ done_note C M j d" { apply g { assumption } { rewrite [oc]; assumption } }; exists "d"; have x "done_note C M j d" { assumption }; unfold_at x [cd]; conjs >> assumption } } }
  { intro; cases h2; split { apply alone_rule3 "f" "act" "h" "i" "a" "M" "n" "b" "L" >> assumption }
    { intro
      have z0 "i = 0" { assumption }
      have iv "intends 0 a M n b L" { have z "intends i a M n b L" { assumption }; unfold_at z [z0]; assumption }
      have lp "lead f act B L e (n + 1) h b v out gave" { apply lead_promise "f" "act" "B" "M" "e" "n" "h" "a" >> assumption }
      have i1 "(!t. t <= n ==> L t = M t) /\ writer (L (n + 1)) = 0 /\ (!t. owed b t <=> owed a t \/ t = n + 1) /\ core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\ wpast b = wpast a" { apply intends_is; assumption }
      cases i1
      have same "!t. t <= n ==> L t = M t" { assumption }
      have ow "!t. owed b t <=> owed a t \/ t = n + 1" { assumption }
      have lw "(!t. owed a t ==> t <= n) /\ (!q. seen a q <= n)" { apply lead_low "f" "act" "B" "M" "e" "n" "h" "a" "v" "out" "gave"; assumption }; cases lw
      have tn "t <= n" { have g "!t. owed a t ==> t <= n" { assumption }; apply g; assumption }
      have sm "L t = M t" { apply same; assumption }
      have ih0 "!B Q Stop e v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==> lead f act B L e (n + 1) h b v out gave ==> (!t q. owed b t ==> spans (L t) q ==> all_writes B q /\ (!j. out j ==> part_owns B j q ==> (?d. e < d /\ d < t /\ done_note B L j d)))" { apply h3 >> assumption }
      have r0 "!u p. owed b u ==> spans (L u) p ==> all_writes B p /\ (!j. out j ==> part_owns B j p ==> (?d. e < d /\ d < u /\ done_note B L j d))" { apply ih0 "B" "Q" "Stop" "e" "v" "out" "gave" >> assumption }
      have r1 "all_writes B q /\ (!j. out j ==> part_owns B j q ==> (?d. e < d /\ d < t /\ done_note B L j d))" { apply r0 "t" "q" { rewrite [ow]; left; assumption } { rewrite [sm]; assumption } }
      cases r1; split { assumption }
      { intro; have g "!j. out j ==> part_owns B j q ==> (?d. e < d /\ d < t /\ done_note B L j d)" { assumption }
        obtain "?d. e < d /\ d < t /\ done_note B L j d" { apply g >> assumption }
        exists "d"; have e1 "done_note B L j d = done_note B M j d" { apply done_same; apply same; arith }; have z "done_note B L j d" { assumption }; unfold_at z [e1]; conjs >> assumption } } }
qed
