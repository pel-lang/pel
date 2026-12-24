theorem alone_is: !f act (Q:mach -> bool) s. leaves_alone f act Q ==> Q s ==> act (counter s) = Rest \/
  act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ Q (step s f nothing nothing) \/
  (?keeps back. act (counter s) = Call keeps back 0 /\ (!u. called keeps back 0 s u ==> Q u))
proof intro; unfold_at h1 [leaves_alone_def]; apply h1; assumption qed

theorem waits_is: !f act B j (P:mach -> bool) s. waits f act B j P ==> P s ==>
  act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ P (step s f nothing nothing) \/
  (?keeps back. act (counter s) = Call keeps back 0 /\ (!u. called keeps back 0 s u ==> P u)) \/
  (?t x. asks_word act s x t /\ bank s x = start_at B j /\
    (!v. v < WORD ==> ~(v = number B j) ==> P (gain s t v)) /\ gain s t (number B j) = part_entry B j)
proof intro; unfold_at h1 [waits_def]; apply h1; assumption qed

theorem moves_quiet: !o f act h i M n a b N k. moves o f act h i M n a b N k ==> act (counter (core a)) = Quiet ==> plain f h i M n a b /\ N = M /\ k = n
proof intro; unfold_at h1 [moves_def, h2, does_def]; conjs >> assumption qed

theorem moves_call: !o f act h i M n a b N k keeps back w. moves o f act h i M n a b N k ==> act (counter (core a)) = Call keeps back w ==> call keeps back w M a b /\ N = M /\ k = n
proof intro; unfold_at h1 [moves_def, h2, does_def]; conjs >> assumption qed

theorem moves_first: !o f act h i M n a b N k w d t x. moves o f act h i M n a b N k ==> act (counter (core a)) = First w d t x ==> load_first w d t x h i M n a b /\ N = M /\ k = n
proof intro; unfold_at h1 [moves_def, h2, does_def]; conjs >> assumption qed

theorem moves_last: !o f act h i M n a b N k w l t x. moves o f act h i M n a b N k ==> act (counter (core a)) = Last w l t x ==> store_last w l t x i M n a b N k
proof intro; unfold_at h1 [moves_def, h2, does_def]; assumption qed

theorem moves_rest: !o f act h i M n a b N k. moves o f act h i M n a b N k ==> ~(act (counter (core a)) = Rest)
proof intro; unfold_at h1 [moves_def, h2, does_def]; absurd qed

theorem finished_moves: !f act Q o h i M n a b N k. leaves_alone f act Q ==> Q (shed (core a)) ==> moves o f act h i M n a b N k ==>
  Q (shed (core b)) /\ owed b = owed a /\ N = M /\ k = n /\ rises a b
proof
  intro
  have c "act (counter (shed (core a))) = Rest \/ act (counter (shed (core a))) = Quiet /\ ~(step (shed (core a)) f nothing nothing = shed (core a)) /\ Q (step (shed (core a)) f nothing nothing) \/ (?keeps back. act (counter (shed (core a))) = Call keeps back 0 /\ (!u. called keeps back 0 (shed (core a)) u ==> Q u))" { apply alone_is >> assumption }
  unfold_at c [shed_count]; cases h4
  { have no "~(act (counter (core a)) = Rest)" { apply moves_rest "o" "f" "act" "h" "i" "M" "n" "a" "b" "N" "k"; assumption }; absurd }
  { have m "plain f h i M n a b /\ N = M /\ k = n" { apply moves_quiet "o" "f" "act" >> assumption }; cases m
      have s "shed (core b) = step (shed (core a)) f nothing nothing /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b" { apply bare_step "f" "h" "i" "M" "n" >> assumption }
      cases s; conjs >> { assumption | { rewrite [h10]; assumption } } }
    { have m "call keeps back 0 M a b /\ N = M /\ k = n" { apply moves_call "o" "f" "act" "h" "i" >> assumption }; cases m
      have s "called keeps back 0 (shed (core a)) (shed (core b)) /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b" { apply bare_call "keeps" "back" "M"; assumption }
      cases s; conjs >> { assumption | { apply h5; assumption } } }
qed

theorem finished_owes: !f act h i a M n c N k. alone f act h i a M n c N k ==>
  !Q. leaves_alone f act Q ==> Q (shed (core a)) ==> !t. owed a t ==> owed c t
proof
  apply alone_induct
  { intro; assumption }
  { intro; have s "Q (shed (core b)) /\ owed b = owed a /\ L = M /\ l = n /\ rises a b" { apply finished_moves "f" "act" "Q" "T" "h" "i" >> assumption }
    cases s; have g "!t. owed b t ==> owed c t" { apply h2 "Q" >> assumption }; apply g; rewrite [h7]; assumption }
  { intro; unfold_at h1 [intends_def]
    have g "!t. owed b t ==> owed c t" { apply h2 "Q" { assumption } { rewrite [h6]; assumption } }; apply g; rewrite [h13]; left; assumption }
qed

define ground B M e n h j a =
  (word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n j a /\ (!t. owed a t ==> t <= n /\ writer (M t) = j) /\
   (!s r. e < s ==> s <= n ==> e < r ==> r <= n ==> start_note B M j s ==> start_note B M j r ==> s = r));

define part_fits B j = (covers (all_reads B) (part_reads B j) /\ covers (all_writes B) (part_writes B j));

define set_out f act B (Q:mach -> bool) M h j m s =
  (part_sound f act B j Q m /\ part_fits B j /\ (!q. part_owns B j q ==> ~word_byte B q /\ m q = newest M h s q));

define waiting f act B P Q M e n h j m a =
  (P (shed (core a)) /\
   !s. e < s ==> s <= n ==> start_note B M j s ==>
     set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\
     (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t));

define working f act B Q M e n h j m a =
  ?s v. e < s /\ s <= n /\ start_note B M j s /\ set_out f act B Q M h j m s /\ s <= wfloor a /\
    held (part_owns B j) (\q. s) j M n h a v /\ reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) v;

theorem set_out_off: !f act B Q M h j m s q. set_out f act B Q M h j m s ==> part_owns B j q ==> ~word_byte B q
proof intro; unfold_at h1 [set_out_def]; have y "!q. part_owns B j q ==> ~word_byte B q /\ m q = newest M h s q" { assumption }; note k y "q"; cases k; absurd qed

theorem set_out_memory: !f act B Q M h j m s q. set_out f act B Q M h j m s ==> part_owns B j q ==> m q = newest M h s q
proof intro; unfold_at h1 [set_out_def]; have y "!q. part_owns B j q ==> ~word_byte B q /\ m q = newest M h s q" { assumption }; note k y "q"; cases k; assumption qed

theorem ground_after: !B M e n h j a b. ground B M e n h j a ==> owed b = owed a ==> ground B M e n h j b
proof
  intro; unfold_at h1 [ground_def]; unfold [ground_def]; conjs { assumption } { assumption } { assumption }
  { unfold_at h5 [tidy_def]; unfold [tidy_def]; rewrite [h2]; assumption } { rewrite [h2]; assumption } { assumption }
qed

theorem waiting_after: !f act B P Q M e n h j m a b. waiting f act B P Q M e n h j m a ==> P (shed (core b)) ==>
  (!q. ~word_byte B q ==> seen b q = seen a q) ==> owed b = owed a ==> waiting f act B P Q M e n h j m b
proof
  intro; unfold_at h1 [waiting_def]; unfold [waiting_def]; split { assumption }
  { intro; have r "set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { apply h5 >> assumption }
    cases r; have so "set_out f act B Q M h j m s" { assumption }
    conjs { assumption }
    { intro; have no "~word_byte B q" { apply set_out_off "f" "act" "B" "Q" "M" "h" "j" "m" "s" >> assumption }; have e "seen b q = seen a q" { apply h3; assumption }; rewrite [e]
      have g "!q. part_owns B j q ==> seen a q <= s" { assumption }; apply g; assumption }
    { rewrite [h4]; assumption } }
qed

theorem held_start: !O s j M n h a v. s <= rfloor a ==> s <= wfloor a ==> s <= n ==> shed v = shed (core a) ==>
  (!q. O q ==> seen a q <= s) ==> (!q. O q ==> memory v q = newest M h s q) ==> (!t. owed a t ==> t <= n /\ writer (M t) = j) ==>
  (!t q. O q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t) ==> held O (\q. s) j M n h a v
proof
  intro; unfold [held_def]; conjs { assumption }
  { intro; have k "seen a q <= s" { apply h5; assumption }; have d "later s (seen a q) = s" { apply later_down; assumption }
    rewrite [d]; conjs { assumption } { assumption } { assumption } { arith } { apply h6; assumption } }
  { assumption }
  { intro; have k "writer (M t) = j /\ owed a t" { apply h8 "t" "q" >> assumption }; cases k; split { assumption } { left; assumption } }
qed

theorem entry_shed: !s m. shed (placed_on s m) = shed s
proof intro; apply placed_shed qed

theorem ground_owed: !B M e n h j a. ground B M e n h j a ==> !t. owed a t ==> t <= n /\ writer (M t) = j
proof intro; unfold_at h1 [ground_def]; apply h6; assumption qed

theorem ground_parts: !B M e n h j a. ground B M e n h j a ==> word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n j a
proof intro; unfold_at h1 [ground_def]; conjs >> assumption qed

theorem ground_one: !B M e n h j a s r. ground B M e n h j a ==> e < s ==> s <= n ==> e < r ==> r <= n ==> start_note B M j s ==> start_note B M j r ==> s = r
proof intro; unfold_at h1 [ground_def]; apply h12 >> assumption qed

theorem waiting_moves: !f act B P Q M e n h j m a o b N k. waits f act B j P ==> child B j ==> ground B M e n h j a ==>
  waiting f act B P Q M e n h j m a ==> moves o f act h j M n a b N k ==>
  (!t q. owed b t ==> spans (N t) q ==> seen b q < t) ==>
  N = M /\ k = n /\ owed b = owed a /\ (waiting f act B P Q M e n h j m b \/ working f act B Q M e n h j m b)
proof
  intro
  have pp "P (shed (core a))" { unfold_at h4 [waiting_def]; assumption }
  have c "act (counter (shed (core a))) = Quiet /\ ~(step (shed (core a)) f nothing nothing = shed (core a)) /\ P (step (shed (core a)) f nothing nothing) \/ (?keeps back. act (counter (shed (core a))) = Call keeps back 0 /\ (!u. called keeps back 0 (shed (core a)) u ==> P u)) \/ (?t x. asks_word act (shed (core a)) x t /\ bank (shed (core a)) x = start_at B j /\ (!v. v < WORD ==> ~(v = number B j) ==> P (gain (shed (core a)) t v)) /\ gain (shed (core a)) t (number B j) = part_entry B j)" { apply waits_is >> assumption }
  unfold_at c [shed_count, shed_bank]; cases h7
  { have m1 "plain f h j M n a b /\ N = M /\ k = n" { apply moves_quiet "o" "f" "act" >> assumption }; cases m1
    have s "shed (core b) = step (shed (core a)) f nothing nothing /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b" { apply bare_step "f" "h" "j" "M" "n" >> assumption }
    cases s; conjs { assumption } { assumption } { assumption }
    { left; apply waiting_after "f" "act" "B" "P" "Q" "M" "e" "n" "h" "j" "m" "a" { assumption } { rewrite [h13]; assumption } { intro; rewrite [h14] } { assumption } } }
  { have m1 "call keeps back 0 M a b /\ N = M /\ k = n" { apply moves_call "o" "f" "act" "h" "j" >> assumption }; cases m1
    have s "called keeps back 0 (shed (core a)) (shed (core b)) /\ (!q. seen b q = seen a q) /\ owed b = owed a /\ rises a b" { apply bare_call "keeps" "back" "M"; assumption }
    cases s; conjs { assumption } { assumption } { assumption }
    { left; apply waiting_after "f" "act" "B" "P" "Q" "M" "e" "n" "h" "j" "m" "a" { assumption } { apply h8; assumption } { intro; rewrite [h13] } { assumption } } }
  { unfold_at h7 [asks_word_def, shed_count]
    have m1 "load_first 8 d t x h j M n a b /\ N = M /\ k = n" { apply moves_first "o" "f" "act" >> assumption }; cases m1
    have nm "N = M" { assumption }
    have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { unfold_at h6 [nm]; assumption }
    have g4 "word_ok B /\ fresh B M e h /\ e <= n /\ tidy B M e n j a" { apply ground_parts; assumption }; cases g4
    have wo "word_of B (bank (core a) x)" { unfold [word_of_def]; exists "j"; split { assumption } { left; assumption } }
    obtain "?v. v < WORD /\ core b = gain (core a) t v /\ (!q. ~word_byte B q ==> seen b q = seen a q) /\ rises a b /\ owed b = owed a /\ found B M e n j b (bank (core a) x) v" { apply word_read "B" "M" "e" "n" "h" "j" "a" "b" "d" "t" "x" >> assumption }
    have cb "core b = gain (core a) t v" { assumption }
    have fo "found B M e n j b (bank (core a) x) v" { assumption }
    have oo "owed b = owed a" { assumption }
    have ss "!q. ~word_byte B q ==> seen b q = seen a q" { assumption }
    have bare "shed (core b) = gain (shed (core a)) t v" { rewrite [cb]; apply shed_gain }
    conjs { assumption } { assumption } { assumption }
    by_cases "v = number B j"
    { right; unfold_at fo [found_def]
      have r "(bank (core a) x = start_at B j ==> ?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b)) /\ (bank (core a) x = done_at B j ==> ?s. e < s /\ s <= n /\ done_note B M j s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b))" { have g "!j'. child B j' ==> v = number B j' ==> (bank (core a) x = start_at B j' ==> ?s. e < s /\ s <= n /\ start_note B M j' s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b)) /\ (bank (core a) x = done_at B j' ==> ?s. e < s /\ s <= n /\ done_note B M j' s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b))" { assumption }; apply g >> assumption }
      obtain "?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b)" { cases r; have g "bank (core a) x = start_at B j ==> ?s. e < s /\ s <= n /\ start_note B M j s /\ (foreign M j s ==> s <= rfloor b /\ s <= wfloor b)" { assumption }; apply g; assumption }
      have sn "start_note B M j s" { assumption }
      have fr "foreign M j s" { unfold [foreign_def]; unfold_at sn [start_note_def]; have w0 "writer (M s) = 0" { assumption }; have cj "child B j" { assumption }; unfold_at cj [child_def]; rewrite [w0]; split >> arith }
      have fl "s <= rfloor b /\ s <= wfloor b" { have g "foreign M j s ==> s <= rfloor b /\ s <= wfloor b" { assumption }; apply g; assumption }
      cases fl
      have wa "waiting f act B P Q M e n h j m a" { assumption }; unfold_at wa [waiting_def]
      have r2 "set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { have g "!s. e < s ==> s <= n ==> start_note B M j s ==> set_out f act B Q M h j m s /\ (!q. part_owns B j q ==> seen a q <= s) /\ (!t q. part_owns B j q ==> s < t ==> t <= n ==> spans (M t) q ==> writer (M t) = j /\ owed a t)" { assumption }; apply g >> assumption }
      cases r2; have so "set_out f act B Q M h j m s" { assumption }
      unfold [working_def]; exists "s"; exists "placed_on (part_entry B j) m"
      conjs { assumption } { assumption } { assumption } { assumption } { assumption }
      { apply held_start { assumption } { assumption } { assumption }
        { have ve "v = number B j" { assumption }; rewrite [bare, entry_shed, ve]; have ge "gain (shed (core a)) t (number B j) = part_entry B j" { assumption }; have ge2 "shed (gain (shed (core a)) t (number B j)) = shed (part_entry B j)" { rewrite [ge] }; unfold_at ge2 [shed_gain, shed_twice]; have ge3 "gain (shed (core a)) t (number B j) = shed (part_entry B j)" { assumption }; rewrite [ge3] }
        { intro; have no "~word_byte B q" { apply set_out_off "f" "act" "B" "Q" "M" "h" "j" "m" "s" >> assumption }; have e1 "seen b q = seen a q" { apply ss; assumption }; rewrite [e1]
          have g "!q. part_owns B j q ==> seen a q <= s" { assumption }; apply g; assumption }
        { intro; rewrite [placed_memory]; apply set_out_memory "f" "act" "B" "Q" "M" "h" "j" "m" "s" >> assumption }
        { rewrite [oo]; apply ground_owed "B" "M" "e" "n" "h"; assumption }
        { rewrite [oo]; assumption } }
      { apply reaches_rule1 } }
    { left; apply waiting_after "f" "act" "B" "P" "Q" "M" "e" "n" "h" "j" "m" "a" { assumption } { rewrite [bare]; have g "!v. v < WORD ==> ~(v = number B j) ==> P (gain (shed (core a)) t v)" { assumption }; apply g; assumption } { assumption } { assumption } } }
qed

theorem word_kept: !p v m. puts 8 p v m ==> v < WORD ==> load 8 m p = v
proof
  intro; unfold_at h1 [puts_def]
  have same "load 8 m p = load 8 (store 8 (\x. 0) p v) p" { apply load_cell; assumption }
  rewrite [same]; apply load_stored; rewrite [span8_word]; assumption
qed

theorem last_word: !t x j M n a b N k p v. store_last 8 T t x j M n a b N k ==> bank (core a) x = p ==> aget 1 (bank (core a)) t = v ==> v < WORD ==>
  (?g. N = UPDATE M (n + 1) (Note j (cell 8 p) g)) /\ k = n + 1 /\ owed b = owed a /\ core b = pass (core a) /\ rises a b /\
  writer (N (n + 1)) = j /\ spans (N (n + 1)) = cell 8 p /\ load 8 (carries (N (n + 1))) p = v /\
  (!q. ~cell 8 p q ==> seen b q = seen a q) /\ (!q. cell 8 p q ==> seen b q = n + 1)
proof
  intro; unfold_at h1 [store_last_def]
  have lv "leaves 8 T j p v M n a b to N k" { unfold_at h6 [h2, h3]; assumption }
  obtain "?g. puts 8 p v g /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note j (cell 8 p) g) /\ k = n + 1 /\ owed b = owed a" { apply leaves_new "8" "j" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
  have nn "N = UPDATE M (n + 1) (Note j (cell 8 p) g)" { assumption }
  have at_new "N (n + 1) = Note j (cell 8 p) g" { rewrite [nn, update_at] }
  have tt "to = n + 1" { assumption }
  unfold_at h5 [lands_def, h2, tt]
  have where "!q. seen b q = spot 8 p q (n + 1) (seen a q)" { assumption }
  conjs
  { exists "g"; assumption }
  { assumption } { assumption } { assumption } { assumption }
  { rewrite [at_new, writer_def] } { rewrite [at_new, spans_def] }
  { rewrite [at_new, carries_def]; apply word_kept >> assumption }
  { intro; rewrite [where]; unfold [spot_def]; simp [h18] }
  { intro; rewrite [where]; unfold [spot_def]; simp [h18] }
qed

theorem working_moves: !f act B Q M e n h j m a o b N k. child B j ==> ground B M e n h j a ==>
  working f act B Q M e n h j m a ==> moves o f act h j M n a b N k ==>
  (!t q. owed b t ==> spans (N t) q ==> seen b q < t) ==>
  (N = M /\ k = n /\ working f act B Q M e n h j m b /\ (!t. owed b t ==> owed a t) /\
    (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> part_writes B j q)) \/
  (Q (shed (core b)) /\ owed b = owed a /\ k = n + 1 /\ (?g. N = UPDATE M (n + 1) (Note j (cell 8 (done_at B j)) g)) /\ done_note B N j (n + 1) /\
    ?s v. e < s /\ s <= n /\ start_note B M j s /\ held (part_owns B j) (\q. s) j M n h a v /\ part_run f act B j m v)
proof
  intro; unfold_at h3 [working_def]
  have so "set_out f act B Q M h j m s" { assumption }; unfold_at so [set_out_def]
  have ps "part_sound f act B j Q m" { assumption }; unfold_at ps [part_sound_def]
  have rr "reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) v" { assumption }
  have hh "held (part_owns B j) (\q. s) j M n h a v" { assumption }
  have sv "shed v = shed (core a)" { have x "held (part_owns B j) (\q. s) j M n h a v" { assumption }; unfold_at x [held_def]; assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have c "act (counter v) = Quiet /\ ~(step v f (part_reads B j) (part_writes B j) = v) \/ tells_word act v (done_at B j) (number B j) /\ Q (pass (shed v))" { have g "!u. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) u ==> act (counter u) = Quiet /\ ~(step u f (part_reads B j) (part_writes B j) = u) \/ tells_word act u (done_at B j) (number B j) /\ Q (pass (shed u))" { assumption }; apply g; assumption }
  cases c
  { left; have aq "act (counter (core a)) = Quiet" { have z "act (counter v) = Quiet" { assumption }; unfold_at z [pc]; assumption }
    have m1 "plain f h j M n a b /\ N = M /\ k = n" { apply moves_quiet "o" "f" "act" >> assumption }; cases m1
    have nm "N = M" { assumption }
    have hh2 "held (own (part_reads B j) (part_writes B j)) (\q. s) j M n h a v" { unfold_at hh [part_owns_def]; assumption }
    have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { unfold_at h5 [nm]; assumption }
    have both "held (own (part_reads B j) (part_writes B j)) (\q. s) j M n h b (step v f (part_reads B j) (part_writes B j)) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> part_writes B j q)" { apply held_plain >> assumption }
    cases both
    have pl "plain f h j M n a b" { assumption }
    conjs { assumption } { assumption }
    { unfold [working_def]; exists "s"; exists "step v f (part_reads B j) (part_writes B j)"; conjs { assumption } { assumption } { assumption } { assumption }
      { unfold_at pl [plain_def, rises_def]; arith }
      { unfold [part_owns_def]; assumption }
      { apply reaches_next; assumption } }
    { intro; apply plain_owed "f" "h" "j" "M" "n" "a" "b" >> assumption }
    { assumption } }
  { right
    have tw "tells_word act v (done_at B j) (number B j)" { assumption }; unfold_at tw [tells_word_def, pc]
    have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
    have m1 "store_last 8 T t x j M n a b N k" { apply moves_last "o" "f" "act" "h" >> assumption }
    have w1 "word_ok B" { unfold_at h2 [ground_def]; assumption }
    have small "number B j < WORD" { unfold_at w1 [word_ok_def]; have g "!j. child B j ==> cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD" { assumption }; note y g "j"; have y2 "cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD" { apply y; assumption }; cases y2; assumption }
    have l "(?g. N = UPDATE M (n + 1) (Note j (cell 8 (done_at B j)) g)) /\ k = n + 1 /\ owed b = owed a /\ core b = pass (core a) /\ rises a b /\ writer (N (n + 1)) = j /\ spans (N (n + 1)) = cell 8 (done_at B j) /\ load 8 (carries (N (n + 1))) (done_at B j) = number B j /\ (!q. ~cell 8 (done_at B j) q ==> seen b q = seen a q) /\ (!q. cell 8 (done_at B j) q ==> seen b q = n + 1)"
    { apply last_word "t" "x" { assumption } { unfold_at h19 [bk]; assumption } { unfold_at h20 [bk]; assumption } { assumption } }
    cases l; conjs
    { have cb "core b = pass (core a)" { assumption }; rewrite [cb, shed_pass]; unfold_at h17 [sv]; assumption }
    { assumption } { assumption } { exists "g"; assumption }
    { unfold [done_note_def]; conjs >> assumption }
    { exists "s"; exists "v"; conjs { assumption } { assumption } { assumption } { assumption }
      { unfold [part_run_def]; split >> assumption } } }
qed
