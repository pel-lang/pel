define alone_at f act (words:num -> bool) s u = !q. ~words q ==> uses_write f act s q ==> ~uses_read f act u q /\ ~uses_write f act u q;

define up_to_date f act (words:num -> bool) (M:num -> note) n i a = !q t. ~words q ==> uses_read f act (core a) q \/ uses_write f act (core a) q ==> t <= n ==> spans (M t) q ==> ~(writer (M t) = i) ==> t <= rfloor a /\ t <= wfloor a;

theorem fenced_read: !f act R W words s q. fenced f act R W words s ==> ~words q ==> uses_read f act s q ==> R q
proof intro; unfold_at h1 [fenced_def]; have y "R q \/ words q" { have z "!q. uses_read f act s q ==> R q \/ words q" { assumption }; apply z; assumption }; cases y { assumption } { absurd } qed

theorem fenced_write: !f act R W words s q. fenced f act R W words s ==> ~words q ==> uses_write f act s q ==> W q
proof intro; unfold_at h1 [fenced_def]; have y "W q \/ words q" { have z "!q. uses_write f act s q ==> W q \/ words q" { assumption }; apply z; assumption }; cases y { assumption } { absurd } qed

theorem alone_by: !f act R W R2 W2 words s u. fenced f act R W words s ==> fenced f act R2 W2 words u ==> (!q. W q ==> ~R2 q /\ ~W2 q) ==> alone_at f act words s u
proof
  intro; unfold [alone_at_def]; intro; have w "W q" { apply fenced_write "f" "act" "R" "W" "words" "s" >> assumption }; have no "~R2 q /\ ~W2 q" { apply h3; assumption }; cases no
  split { intro; have y "R2 q" { apply fenced_read "f" "act" "R2" "W2" "words" "u" >> assumption }; absurd } { intro; have y "W2 q" { apply fenced_write "f" "act" "R2" "W2" "words" "u" >> assumption }; absurd }
qed

theorem dated_held: !f act O z i M n h a v R W words. held O z i M n h a v ==> fenced f act R W words (core a) ==> (!q. R q ==> O q) ==> (!q. W q ==> O q) ==> up_to_date f act words M n i a
proof
  intro; unfold [up_to_date_def]; intro
  have o "O q" { have c "uses_read f act (core a) q \/ uses_write f act (core a) q" { assumption }; cases c { apply h3; apply fenced_read "f" "act" "R" "W" "words" "core a" >> assumption } { apply h4; apply fenced_write "f" "act" "R" "W" "words" "core a" >> assumption } }
  have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }; cases fl
  by_cases "z q < t" { have y "writer (M t) = i /\ (owed a t \/ t <= seen a q)" { apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }; cases y; absurd } { split >> arith }
qed

theorem dated_idle: !f act i M n a words. fenced f act nothing nothing words (core a) ==> up_to_date f act words M n i a
proof
  intro; unfold [up_to_date_def]; intro; have no "~nothing q" { rewrite [nothing_def]; simp }
  have c "uses_read f act (core a) q \/ uses_write f act (core a) q" { assumption }; cases c { have y "nothing q" { apply fenced_read "f" "act" "nothing" "nothing" "words" "core a" >> assumption }; absurd } { have y "nothing q" { apply fenced_write "f" "act" "nothing" "nothing" "words" "core a" >> assumption }; absurd }
qed

theorem own_works: !f act B Q M e n h j m a. working f act B Q M e n h j m a ==> child B j ==> fenced f act (part_reads B j) (part_writes B j) (word_byte B) (core a)
proof
  intro; unfold_at h1 [working_def]
  have so "set_out f act B Q M h j m s" { assumption }; unfold_at so [set_out_def]
  have fits "part_fits B j" { assumption }; unfold_at fits [part_fits_def]
  have hh "held (part_owns B j) (\q. s) j M n h a v" { assumption }; unfold_at hh [held_def]
  have sv "shed v = shed (core a)" { assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have back "placed_on (core a) (memory v) = v" { apply placed_shed_same; assumption }
  have ps "part_sound f act B j Q m" { assumption }; unfold_at ps [part_sound_def]
  have c "act (counter v) = Quiet /\ ~(step v f (part_reads B j) (part_writes B j) = v) \/ tells_word act v (done_at B j) (number B j) /\ Q (pass (shed v))" { have g "!u. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) u ==> act (counter u) = Quiet /\ ~(step u f (part_reads B j) (part_writes B j) = u) \/ tells_word act u (done_at B j) (number B j) /\ Q (pass (shed u))" { assumption }; apply g; assumption }
  cases c
  { have q "act (counter v) = Quiet" { assumption }; unfold_at q [pc]
    apply fenced_quiet "f" "act" "core a" "memory v" "part_reads B j" "part_writes B j" { assumption } { rewrite [back]; assumption } { apply covers_same } { apply covers_same } }
  { have q "tells_word act v (done_at B j) (number B j)" { assumption }; unfold_at q [tells_word_def, pc, bk]
    have e2 "bank (core a) x = done_at B j" { assumption }
    apply fenced_tell "f" "act" "core a" "part_reads B j" "part_writes B j" "word_byte B" "8" "T" "t" "x" { assumption } { rewrite [e2]; intro; unfold [word_byte_def]; exists "j"; split { assumption } { right; assumption } } }
qed

theorem own_lead: !f act C Q Stop v out gave s. decent f act ==> stops f act Q Stop ==> soon f C (Stop C) v out gave ==> shed v = shed s ==>
  (!j. out j ==> gave j) ==> fenced f act (may_see C out) (may_set C out) (word_byte C) s
proof
  intro; obtain "?D. kin gave C D /\ now f act D Q Stop v out gave" { apply soon_now >> assumption }
  have k1 "word_byte D = word_byte C" { apply kin_bytes "gave"; assumption }
  have oj "!j. out j ==> gave j" { assumption }
  have rr "may_see D out = may_see C out" { apply kin_see "gave" >> assumption }; have ww "may_set D out = may_set C out" { apply kin_set "gave" >> assumption }
  have sv "shed v = shed s" { assumption }
  have pc "counter v = counter s" { apply shed_counter; assumption }
  have bk "bank v = bank s" { have x "bank (shed v) = bank (shed s)" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have back "placed_on s (memory v) = v" { apply placed_shed_same; assumption }
  have nw "now f act D Q Stop v out gave" { assumption }; unfold_at nw [now_def]
  have two "stops_at f act D Q (Stop D) v out gave \/ act (counter v) = Quiet /\ ~(step v f (may_see D out) (may_set D out) = v) /\ soon f D (Stop D) (step v f (may_see D out) (may_set D out)) out gave" { assumption }
  cases two
  { have st "stops_at f act D Q (Stop D) v out gave" { assumption }; unfold_at st [stops_at_def]
    have four "rest_stop act v out \/ call_stop f act D (Stop D) v out gave \/ give_stop f act D Q (Stop D) v out gave \/ take_stop f act D (Stop D) v out gave" { assumption }
    cases four
    { have z "rest_stop act v out" { assumption }; unfold_at z [rest_stop_def, pc]; apply fenced_rest; assumption }
    { have z "call_stop f act D (Stop D) v out gave" { assumption }; unfold_at z [call_stop_def, pc, bk]; have w "!q. below w (bank s 31) q ==> may_set D out q" { assumption }
      apply fenced_call "f" "act" "s" "may_see C out" "may_set C out" "word_byte C" "keeps" "back" "w" { assumption } { intro; have m "may_set D out q" { apply w; assumption }; unfold_at m [ww]; assumption } }
    { have z "give_stop f act D Q (Stop D) v out gave" { assumption }; unfold_at z [give_stop_def]; have y "tells_word act v (start_at D j) (number D j)" { assumption }; unfold_at y [tells_word_def, pc, bk]; have e2 "bank s x = start_at D j" { assumption }
      apply fenced_tell "f" "act" "s" "may_see C out" "may_set C out" "word_byte C" "8" "T" "t" "x" { assumption } { rewrite [e2]; intro; have b "word_byte D q" { apply word_there "D" "j" "start_at D j" { assumption } { left; simp } { assumption } }; unfold_at b [k1]; assumption } }
    { have z "take_stop f act D (Stop D) v out gave" { assumption }; unfold_at z [take_stop_def]; have y "asks_word act v x t" { assumption }; unfold_at y [asks_word_def, pc]; have e0 "bank v x = done_at D j" { assumption }; unfold_at e0 [bk]; have e2 "bank s x = done_at D j" { assumption }
      apply fenced_ask "f" "act" "s" "may_see C out" "may_set C out" "word_byte C" "8" "d" "t" "x" { assumption } { rewrite [e2]; intro; have b "word_byte D q" { apply word_there "D" "j" "done_at D j" { assumption } { right; simp } { assumption } }; unfold_at b [k1]; assumption } } }
  { have q "act (counter v) = Quiet" { assumption }; unfold_at q [pc]
    apply fenced_quiet "f" "act" "s" "memory v" "may_see D out" "may_set D out" { assumption } { rewrite [back]; assumption } { rewrite [rr]; apply covers_same } { rewrite [ww]; apply covers_same } }
qed

define at_work f act B M e n out gave j a = (fenced f act (part_reads B j) (part_writes B j) (word_byte B) (core a) /\ (?s. e < s /\ s <= n /\ start_note B M j s) /\ (gave j ==> out j));

theorem crew_use: !f act B P Q M e n h v out gave j a g. crew f act B P Q M e n h v out gave j a g ==> child B j ==> waits f act B j P ==> leaves_alone f act Q ==>
  (fenced f act nothing nothing (word_byte B) (core a) \/ at_work f act B M e n out gave j a) /\ up_to_date f act (word_byte B) M n j a
proof
  intro; unfold_at h1 [crew_def]
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { have bz "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at bz [busy_def]
    have oj "gave j ==> out j" { intro; have y "gave j ==> out j /\ !q. part_owns B j q ==> g q = memory v q" { assumption }; have z "out j /\ !q. part_owns B j q ==> g q = memory v q" { apply y; assumption }; cases z; assumption }
    have d "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }
    cases d
    { have w "waiting f act B P Q M e n h j g a" { assumption }; unfold_at w [waiting_def]; have fe "fenced f act nothing nothing (word_byte B) (core a)" { apply fenced_waits "f" "act" "B" "j" "P" >> assumption }; split { left; assumption } { apply dated_idle; assumption } }
    { have fe "fenced f act (part_reads B j) (part_writes B j) (word_byte B) (core a)" { apply own_works "f" "act" "B" "Q" "M" "e" "n" "h" "j" "g" >> assumption }
      have w "working f act B Q M e n h j g a" { assumption }; unfold_at w [working_def]
      split { right; unfold [at_work_def]; conjs { assumption } { exists "s"; conjs >> assumption } { assumption } }
      { apply dated_held "f" "act" "part_owns B j" "\q. s" "j" "M" "n" "h" "a" "v'" "part_reads B j" "part_writes B j" { assumption } { assumption } { intro; unfold [part_owns_def]; apply own_left; assumption } { intro; unfold [part_owns_def]; apply own_right; assumption } } } }
  { have fe "fenced f act nothing nothing (word_byte B) (core a)" { apply fenced_leaves "f" "act" "Q" >> assumption }; split { left; assumption } { apply dated_idle; assumption } }
qed

define by_words f act (words:num -> bool) (start:num -> bool) s = !q. words q ==>
  (uses_read f act s q ==> ?d t x. act (counter s) = First 8 d t x /\ ~(d = 0) /\ start (bank s x)) /\
  (uses_write f act s q ==> ?t x. act (counter s) = Last 8 T t x /\ start (bank s x));

define word_start B a = ?j. child B j /\ (a = start_at B j \/ a = done_at B j);

theorem kin_starts: !g B C. kin g B C ==> word_start C = word_start B
proof intro; have c "child C = child B" { apply kin_child "g"; assumption }; unfold_at h1 [kin_def]; ext; have a "start_at C = start_at B" { assumption }; have b "done_at C = done_at B" { assumption }; rewrite [word_start_def, word_start_def, c, a, b]; simp qed

theorem read_not_word: !B q. word_ok B ==> all_reads B q ==> ~word_byte B q
proof intro; unfold_at h1 [word_ok_def]; have k "~all_reads B q /\ ~all_writes B q" { apply h5; assumption }; cases k; absurd qed

theorem nothing_none: !q. ~nothing q
proof intro1; rewrite [nothing_def]; simp qed

theorem words_off: !f act R W (words:num -> bool) start s. fenced f act R W nothing s ==> (!q. R q ==> ~words q) ==> (!q. W q ==> ~words q) ==> by_words f act words start s
proof
  intro; unfold [by_words_def]; intro; have no "~nothing q" { apply nothing_none }
  split { intro; have y "R q" { apply fenced_read "f" "act" "R" "W" "nothing" "s" >> assumption }; have z "~words q" { apply h2; assumption }; absurd }
  { intro; have y "W q" { apply fenced_write "f" "act" "R" "W" "nothing" "s" >> assumption }; have z "~words q" { apply h3; assumption }; absurd }
qed

theorem words_none: !f act (words:num -> bool) start s. fenced f act nothing nothing nothing s ==> by_words f act words start s
proof intro; apply words_off "f" "act" "nothing" "nothing" { assumption } { intro; have no "~nothing q" { apply nothing_none }; absurd } { intro; have no "~nothing q" { apply nothing_none }; absurd } qed

theorem words_ask: !f act s d t x (words:num -> bool) start. act (counter s) = First 8 d t x ==> ~(d = 0) ==> start (bank s x) ==> by_words f act words start s
proof
  intro; have so "sort (act (counter s)) = 3" { rewrite [h1, sort_def] }; unfold [by_words_def]; intro; split { intro; exists "d"; exists "t"; exists "x"; conjs >> assumption }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }; cases k >> arith }
qed

theorem words_tell: !f act s t x (words:num -> bool) start. act (counter s) = Last 8 T t x ==> start (bank s x) ==> by_words f act words start s
proof
  intro; have so "sort (act (counter s)) = 4" { rewrite [h1, sort_def] }; unfold [by_words_def]; intro; split
  { intro; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }; cases k >> arith }
  { intro; exists "t"; exists "x"; conjs >> assumption }
qed

theorem words_waits: !f act B j P a. waits f act B j P ==> child B j ==> P (shed a) ==> by_words f act (word_byte B) (word_start B) a
proof
  intro; unfold_at h1 [waits_def]; have pc "counter (shed a) = counter a" { apply shed_counter; apply shed_twice }; have bk "bank (shed a) = bank a" { apply shed_bank }
  have c "act (counter (shed a)) = Quiet /\ ~(step (shed a) f nothing nothing = shed a) /\ P (step (shed a) f nothing nothing) \/ (?keeps back. act (counter (shed a)) = Call keeps back 0 /\ (!u. called keeps back 0 (shed a) u ==> P u)) \/ (?t x. asks_word act (shed a) x t /\ bank (shed a) x = start_at B j /\ (!v. v < WORD ==> ~(v = number B j) ==> P (gain (shed a) t v)) /\ gain (shed a) t (number B j) = part_entry B j)" { apply h1; assumption }
  cases c
  { have q "act (counter (shed a)) = Quiet" { assumption }; unfold_at q [pc]; have m "~(step (shed a) f nothing nothing = shed a)" { assumption }
    apply words_none; apply fenced_quiet "f" "act" "a" "\q. 0" "nothing" "nothing" { assumption } { rewrite [shed_placed]; assumption } { apply covers_same } { apply covers_same } }
  { have q "act (counter (shed a)) = Call keeps back 0" { assumption }; unfold_at q [pc]; apply words_none; apply fenced_call "f" "act" "a" "nothing" "nothing" "nothing" "keeps" "back" "0" { assumption } { intro; have no "~below 0 (bank a 31) q" { apply below_none }; absurd } }
  { have q "asks_word act (shed a) x t" { assumption }; unfold_at q [asks_word_def, pc]; have e "bank (shed a) x = start_at B j" { assumption }; unfold_at e [bk]; have e2 "bank a x = start_at B j" { assumption }
    apply words_ask "f" "act" "a" "d" "t" "x" { assumption } { assumption } { rewrite [e2]; unfold [word_start_def]; exists "j"; split { assumption } { left; simp } } }
qed

theorem words_leaves: !f act Q B a. leaves_alone f act Q ==> Q (shed a) ==> by_words f act (word_byte B) (word_start B) a
proof
  intro; unfold_at h1 [leaves_alone_def]; have pc "counter (shed a) = counter a" { apply shed_counter; apply shed_twice }
  have c "act (counter (shed a)) = Rest \/ act (counter (shed a)) = Quiet /\ ~(step (shed a) f nothing nothing = shed a) /\ Q (step (shed a) f nothing nothing) \/ (?keeps back. act (counter (shed a)) = Call keeps back 0 /\ (!u. called keeps back 0 (shed a) u ==> Q u))" { apply h1; assumption }
  cases c
  { have q "act (counter (shed a)) = Rest" { assumption }; unfold_at q [pc]; apply words_none; apply fenced_rest; assumption }
  { have q "act (counter (shed a)) = Quiet" { assumption }; unfold_at q [pc]; have m "~(step (shed a) f nothing nothing = shed a)" { assumption }
    apply words_none; apply fenced_quiet "f" "act" "a" "\q. 0" "nothing" "nothing" { assumption } { rewrite [shed_placed]; assumption } { apply covers_same } { apply covers_same } }
  { have q "act (counter (shed a)) = Call keeps back 0" { assumption }; unfold_at q [pc]; apply words_none; apply fenced_call "f" "act" "a" "nothing" "nothing" "nothing" "keeps" "back" "0" { assumption } { intro; have no "~below 0 (bank a 31) q" { apply below_none }; absurd } }
qed

theorem words_works: !f act B Q M e n h j m a. working f act B Q M e n h j m a ==> child B j ==> word_ok B ==> by_words f act (word_byte B) (word_start B) (core a)
proof
  intro; unfold_at h1 [working_def]
  have so "set_out f act B Q M h j m s" { assumption }; unfold_at so [set_out_def]
  have fits "part_fits B j" { assumption }; unfold_at fits [part_fits_def]
  have hh "held (part_owns B j) (\q. s) j M n h a v" { assumption }; unfold_at hh [held_def]
  have sv "shed v = shed (core a)" { assumption }
  have pc "counter v = counter (core a)" { apply shed_counter; assumption }
  have bk "bank v = bank (core a)" { have x "bank (shed v) = bank (shed (core a))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have back "placed_on (core a) (memory v) = v" { apply placed_shed_same; assumption }
  have ps "part_sound f act B j Q m" { assumption }; unfold_at ps [part_sound_def]
  have c "act (counter v) = Quiet /\ ~(step v f (part_reads B j) (part_writes B j) = v) \/ tells_word act v (done_at B j) (number B j) /\ Q (pass (shed v))" { have g "!u. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) u ==> act (counter u) = Quiet /\ ~(step u f (part_reads B j) (part_writes B j) = u) \/ tells_word act u (done_at B j) (number B j) /\ Q (pass (shed u))" { assumption }; apply g; assumption }
  cases c
  { have q "act (counter v) = Quiet" { assumption }; unfold_at q [pc]
    have pr "covers (all_reads B) (part_reads B j)" { assumption }; unfold_at pr [covers_def]; have pw "covers (all_writes B) (part_writes B j)" { assumption }; unfold_at pw [covers_def]; have pr "!q. part_reads B j q ==> all_reads B q" { assumption }; have pw "!q. part_writes B j q ==> all_writes B q" { assumption }
    apply words_off "f" "act" "part_reads B j" "part_writes B j" { apply fenced_quiet "f" "act" "core a" "memory v" "part_reads B j" "part_writes B j" { assumption } { rewrite [back]; assumption } { apply covers_same } { apply covers_same } } { intro; have m "all_reads B q" { apply pr; assumption }; have no "~word_byte B q" { apply read_not_word >> assumption }; absurd } { intro; have m "all_writes B q" { apply pw; assumption }; have no "~word_byte B q" { apply write_not_word >> assumption }; absurd } }
  { have q "tells_word act v (done_at B j) (number B j)" { assumption }; unfold_at q [tells_word_def, pc, bk]
    have e2 "bank (core a) x = done_at B j" { assumption }
    apply words_tell "f" "act" "core a" "t" "x" { assumption } { rewrite [e2]; unfold [word_start_def]; exists "j"; split { assumption } { right; simp } } }
qed

theorem words_lead: !f act C Q Stop v out gave s. decent f act ==> stops f act Q Stop ==> soon f C (Stop C) v out gave ==> shed v = shed s ==>
  (!j. out j ==> gave j) ==> word_ok C ==> by_words f act (word_byte C) (word_start C) s
proof
  intro; obtain "?D. kin gave C D /\ now f act D Q Stop v out gave" { apply soon_now >> assumption }
  have k1 "word_start D = word_start C" { apply kin_starts "gave"; assumption }
  have oj "!j. out j ==> gave j" { assumption }
  have rr "may_see D out = may_see C out" { apply kin_see "gave" >> assumption }; have ww "may_set D out = may_set C out" { apply kin_set "gave" >> assumption }
  have sv "shed v = shed s" { assumption }
  have pc "counter v = counter s" { apply shed_counter; assumption }
  have bk "bank v = bank s" { have x "bank (shed v) = bank (shed s)" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have back "placed_on s (memory v) = v" { apply placed_shed_same; assumption }
  have nw "now f act D Q Stop v out gave" { assumption }; unfold_at nw [now_def]
  have two "stops_at f act D Q (Stop D) v out gave \/ act (counter v) = Quiet /\ ~(step v f (may_see D out) (may_set D out) = v) /\ soon f D (Stop D) (step v f (may_see D out) (may_set D out)) out gave" { assumption }
  cases two
  { have st "stops_at f act D Q (Stop D) v out gave" { assumption }; unfold_at st [stops_at_def]
    have four "rest_stop act v out \/ call_stop f act D (Stop D) v out gave \/ give_stop f act D Q (Stop D) v out gave \/ take_stop f act D (Stop D) v out gave" { assumption }
    cases four
    { have z "rest_stop act v out" { assumption }; unfold_at z [rest_stop_def, pc]; apply words_none; apply fenced_rest; assumption }
    { have z "call_stop f act D (Stop D) v out gave" { assumption }; unfold_at z [call_stop_def, pc, bk]; have w "!q. below w (bank s 31) q ==> may_set D out q" { assumption }
      apply words_off "f" "act" "may_see C out" "may_set C out" { apply fenced_call "f" "act" "s" "may_see C out" "may_set C out" "nothing" "keeps" "back" "w" { assumption } { intro; have m "may_set D out q" { apply w; assumption }; unfold_at m [ww]; assumption } } { intro; have m "may_see C out q" { assumption }; unfold_at m [may_see_def]; have no "~word_byte C q" { apply read_not_word >> assumption }; absurd } { intro; have m "may_set C out q" { assumption }; unfold_at m [may_set_def]; have no "~word_byte C q" { apply write_not_word >> assumption }; absurd } }
    { have z "give_stop f act D Q (Stop D) v out gave" { assumption }; unfold_at z [give_stop_def]; have y "tells_word act v (start_at D j) (number D j)" { assumption }; unfold_at y [tells_word_def, pc, bk]; have e2 "bank s x = start_at D j" { assumption }
      apply words_tell "f" "act" "s" "t" "x" { assumption } { rewrite [e2]; have b "word_start D (start_at D j)" { unfold [word_start_def]; exists "j"; split { assumption } { left; simp } }; unfold_at b [k1]; assumption } }
    { have z "take_stop f act D (Stop D) v out gave" { assumption }; unfold_at z [take_stop_def]; have y "asks_word act v x t" { assumption }; unfold_at y [asks_word_def, pc]; have e0 "bank v x = done_at D j" { assumption }; unfold_at e0 [bk]; have e2 "bank s x = done_at D j" { assumption }
      apply words_ask "f" "act" "s" "d" "t" "x" { assumption } { assumption } { rewrite [e2]; have b "word_start D (done_at D j)" { unfold [word_start_def]; exists "j"; split { assumption } { right; simp } }; unfold_at b [k1]; assumption } } }
  { have q "act (counter v) = Quiet" { assumption }; unfold_at q [pc]
    apply words_off "f" "act" "may_see C out" "may_set C out" { apply fenced_quiet "f" "act" "s" "memory v" "may_see D out" "may_set D out" { assumption } { rewrite [back]; assumption } { rewrite [rr]; apply covers_same } { rewrite [ww]; apply covers_same } } { intro; have m "may_see C out q" { assumption }; unfold_at m [may_see_def]; have no "~word_byte C q" { apply read_not_word >> assumption }; absurd } { intro; have m "may_set C out q" { assumption }; unfold_at m [may_set_def]; have no "~word_byte C q" { apply write_not_word >> assumption }; absurd } }
qed

theorem words_crew: !f act B P Q M e n h v out gave j a g. crew f act B P Q M e n h v out gave j a g ==> child B j ==> waits f act B j P ==> leaves_alone f act Q ==> word_ok B ==>
  by_words f act (word_byte B) (word_start B) (core a)
proof
  intro; unfold_at h1 [crew_def]
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { have bz "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at bz [busy_def]
    have d "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }
    cases d { have w "waiting f act B P Q M e n h j g a" { assumption }; unfold_at w [waiting_def]; apply words_waits "f" "act" "B" "j" "P" >> assumption } { apply words_works "f" "act" "B" "Q" "M" "e" "n" "h" "j" "g" >> assumption } }
  { apply words_leaves "f" "act" "Q" >> assumption }
qed

define sole f act (words:num -> bool) (start:num -> bool) c (Y:num -> self) N k =
  ((!i j. i < c ==> j < c ==> ~(i = j) ==> alone_at f act words (core (Y i)) (core (Y j))) /\
   (!i. i < c ==> up_to_date f act words N k i (Y i)) /\
   !i. i < c ==> by_words f act words start (core (Y i)));

theorem gang_sole: !f act C P Q N n k h Y Stop w o2 g2 m2. gang f act C P Q N n k h Y w o2 g2 m2 ==> soon f C (Stop C) w o2 g2 ==> decent f act ==> stops f act Q Stop ==>
  (!j. child C j ==> waits f act C j (P j) /\ leaves_alone f act (Q j)) ==> sole f act (word_byte C) (word_start C) (parts C) Y N k
proof
  intro; have gg "gang f act C P Q N n k h Y w o2 g2 m2" { assumption }; unfold_at gg [gang_def]
  have ld "lead f act C N n k h (Y 0) w o2 g2" { assumption }
  have sv "shed w = shed (core (Y 0))" { apply lead_shed "f" "act" "C" "N" "n" "k" "h" "Y 0" "w" "o2" "g2"; assumption }
  have l2 "lead f act C N n k h (Y 0) w o2 g2" { assumption }; unfold_at l2 [lead_def]
  have hz "held (reach_set C o2) z 0 N k h (Y 0) w" { assumption }
  have og "!j. o2 j ==> g2 j" { intro; have y "!j. o2 j ==> child C j /\ g2 j /\ !q. part_owns C j q ==> ~word_byte C q" { assumption }; have x "child C j /\ g2 j /\ !q. part_owns C j q ==> ~word_byte C q" { apply y; assumption }; cases x; assumption }
  have dj "!i j q. o2 i ==> o2 j ==> ~(i = j) ==> part_writes C i q ==> ~part_owns C j q" { assumption }
  have sg "!j t. child C j ==> n < t ==> t <= k ==> start_note C N j t ==> ~owed (Y 0) t ==> g2 j" { assumption }
  have fl "fenced f act (may_see C o2) (may_set C o2) (word_byte C) (core (Y 0))" { apply own_lead "f" "act" "C" "Q" "Stop" "w" "o2" "g2" >> assumption }
  have ks "!j. child C j ==> (fenced f act nothing nothing (word_byte C) (core (Y j)) \/ at_work f act C N n k o2 g2 j (Y j)) /\ up_to_date f act (word_byte C) N k j (Y j)"
  { intro; have wl "waits f act C j (P j) /\ leaves_alone f act (Q j)" { have y "!j. child C j ==> waits f act C j (P j) /\ leaves_alone f act (Q j)" { assumption }; apply y; assumption }; cases wl
    apply crew_use "f" "act" "C" "P j" "Q j" "N" "n" "k" "h" "w" "o2" "g2" "j" "Y j" "m2 j" { have y "!j. child C j ==> crew f act C (P j) (Q j) N n k h w o2 g2 j (Y j) (m2 j)" { assumption }; apply y; assumption } { assumption } { assumption } { assumption } }
  have kid "!i. i < parts C ==> ~(i = 0) ==> child C i" { intro; unfold [child_def]; split >> arith }
  unfold [sole_def]; conjs
  { intro
    have ow "!t q. owed (Y 0) t ==> spans (N t) q ==> all_writes C q /\ !j. o2 j ==> part_owns C j q ==> ?d. n < d /\ d < t /\ done_note C N j d" { assumption }
    have wo "!j. at_work f act C N n k o2 g2 j (Y j) ==> child C j ==> fenced f act (part_reads C j) (part_writes C j) (word_byte C) (core (Y j)) /\ o2 j"
    { intro; have aw "at_work f act C N n k o2 g2 j' (Y j')" { assumption }; unfold_at aw [at_work_def]; have nn "~owed (Y 0) s"
      { intro; have sn "start_note C N j' s" { assumption }; unfold_at sn [start_note_def]; have ss "spans (N s) = cell 8 (start_at C j')" { assumption }
        have sc "cell 8 (start_at C j') (start_at C j')" { unfold [cell_def]; split >> arith }
        have aa "all_writes C (start_at C j') /\ !j. o2 j ==> part_owns C j (start_at C j') ==> ?d. n < d /\ d < s /\ done_note C N j d" { apply ow { assumption } { rewrite [ss]; assumption } }; cases aa
        have no "~word_byte C (start_at C j')" { apply write_not_word >> assumption }; have yes "word_byte C (start_at C j')" { unfold [word_byte_def]; exists "j'"; split { assumption } { left; assumption } }; absurd }; have gj "g2 j'" { apply sg "j'" "s" >> assumption }; split { assumption } { have y "g2 j' ==> o2 j'" { assumption }; apply y; assumption } }
    have none "!q. ~nothing q" { intro1; rewrite [nothing_def]; simp }
    by_cases "i = 0"
    { have i0 "i = 0" { assumption }; have cj "child C j" { apply kid { assumption } { arith } }; rewrite [i0]
      have kj "(fenced f act nothing nothing (word_byte C) (core (Y j)) \/ at_work f act C N n k o2 g2 j (Y j)) /\ up_to_date f act (word_byte C) N k j (Y j)" { apply ks; assumption }; cases kj
      have two "fenced f act nothing nothing (word_byte C) (core (Y j)) \/ at_work f act C N n k o2 g2 j (Y j)" { assumption }; cases two
      { apply alone_by "f" "act" "may_see C o2" "may_set C o2" "nothing" "nothing" { assumption } { assumption } { intro; split { apply none } { apply none } } }
      { have fo "fenced f act (part_reads C j) (part_writes C j) (word_byte C) (core (Y j)) /\ o2 j" { apply wo >> assumption }; cases fo
        apply alone_by "f" "act" "may_see C o2" "may_set C o2" "part_reads C j" "part_writes C j" { assumption } { assumption }
        { intro; have no "~part_owns C j q" { apply set_not_part "C" "o2" >> assumption }
          split { intro; have y "part_owns C j q" { unfold [part_owns_def]; apply own_left; assumption }; absurd } { intro; have y "part_owns C j q" { unfold [part_owns_def]; apply own_right; assumption }; absurd } } } }
    { have ci "child C i" { apply kid >> assumption }
      have ki "(fenced f act nothing nothing (word_byte C) (core (Y i)) \/ at_work f act C N n k o2 g2 i (Y i)) /\ up_to_date f act (word_byte C) N k i (Y i)" { apply ks; assumption }; cases ki
      have two "fenced f act nothing nothing (word_byte C) (core (Y i)) \/ at_work f act C N n k o2 g2 i (Y i)" { assumption }; cases two
      { unfold [alone_at_def]; intro; have y "nothing q" { apply fenced_write "f" "act" "nothing" "nothing" "word_byte C" "core (Y i)" >> assumption }; have no "~nothing q" { apply none }; absurd }
      { have fo "fenced f act (part_reads C i) (part_writes C i) (word_byte C) (core (Y i)) /\ o2 i" { apply wo >> assumption }; cases fo
        by_cases "j = 0"
        { have j0 "j = 0" { assumption }; rewrite [j0]
          apply alone_by "f" "act" "part_reads C i" "part_writes C i" "may_see C o2" "may_set C o2" { assumption } { assumption }
          { intro; split { intro; have y "may_see C o2 q" { assumption }; unfold_at y [may_see_def]; have no "~part_writes C i q" { have z "!j. o2 j ==> ~part_writes C j q" { assumption }; apply z; assumption }; absurd }
            { intro; have no "~part_owns C i q" { apply set_not_part "C" "o2" >> assumption }; have y "part_owns C i q" { unfold [part_owns_def]; apply own_right; assumption }; absurd } } }
        { have cj "child C j" { apply kid >> assumption }
          have kj "(fenced f act nothing nothing (word_byte C) (core (Y j)) \/ at_work f act C N n k o2 g2 j (Y j)) /\ up_to_date f act (word_byte C) N k j (Y j)" { apply ks; assumption }; cases kj
          have more "fenced f act nothing nothing (word_byte C) (core (Y j)) \/ at_work f act C N n k o2 g2 j (Y j)" { assumption }; cases more
          { apply alone_by "f" "act" "part_reads C i" "part_writes C i" "nothing" "nothing" { assumption } { assumption } { intro; split { apply none } { apply none } } }
          { have fj "fenced f act (part_reads C j) (part_writes C j) (word_byte C) (core (Y j)) /\ o2 j" { apply wo >> assumption }; cases fj
            apply alone_by "f" "act" "part_reads C i" "part_writes C i" "part_reads C j" "part_writes C j" { assumption } { assumption }
            { intro; have no "~part_owns C j q" { apply dj "i" >> assumption }
              split { intro; have y "part_owns C j q" { unfold [part_owns_def]; apply own_left; assumption }; absurd } { intro; have y "part_owns C j q" { unfold [part_owns_def]; apply own_right; assumption }; absurd } } } } } } }
  { intro; by_cases "i = 0"
    { have i0 "i = 0" { assumption }; rewrite [i0]; apply dated_held "f" "act" "reach_set C o2" "z" "0" "N" "k" "h" "Y 0" "w" "may_see C o2" "may_set C o2" { assumption } { assumption } { intro; rewrite [reach_set_def]; apply own_left; assumption } { intro; rewrite [reach_set_def]; apply own_right; assumption } }
    { have ci "child C i" { apply kid >> assumption }; have ki "(fenced f act nothing nothing (word_byte C) (core (Y i)) \/ at_work f act C N n k o2 g2 i (Y i)) /\ up_to_date f act (word_byte C) N k i (Y i)" { apply ks; assumption }; cases ki; assumption } }
  { intro; by_cases "i = 0"
    { have i0 "i = 0" { assumption }; rewrite [i0]; apply words_lead "f" "act" "C" "Q" "Stop" "w" "o2" "g2" >> assumption }
    { have ci "child C i" { apply kid >> assumption }; have wl "waits f act C i (P i) /\ leaves_alone f act (Q i)" { have y "!j. child C j ==> waits f act C j (P j) /\ leaves_alone f act (Q j)" { assumption }; apply y; assumption }; cases wl
      apply words_crew "f" "act" "C" "P i" "Q i" "N" "n" "k" "h" "w" "o2" "g2" "i" "Y i" "m2 i" { have y "!j. child C j ==> crew f act C (P j) (Q j) N n k h w o2 g2 j (Y j) (m2 j)" { assumption }; apply y; assumption } { assumption } { assumption } { assumption } { assumption } } }
qed

theorem sole_kin: !f act g B C Y N k. kin g B C ==> sole f act (word_byte C) (word_start C) (parts C) Y N k ==> sole f act (word_byte B) (word_start B) (parts B) Y N k
proof intro; have b "word_byte C = word_byte B" { apply kin_bytes "g"; assumption }; have st "word_start C = word_start B" { apply kin_starts "g"; assumption }; have p "parts C = parts B" { have k "kin g B C" { assumption }; unfold_at k [kin_def]; assumption }; unfold_at h2 [b, st, p]; assumption qed

theorem all_sole: !f act h B P Q Stop X M n z Y N k s.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==>
  stops f act Q Stop ==> soon f B (Stop B) s blank blank ==>
  opening act B P h M n z X s ==>
  honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> sole f act (word_byte B) (word_start B) (parts B) Y N k
proof
  intro
  have g0 "gang f act B P Q M n n h X s blank blank (\j. memory s)" { apply gang_start "f" "act" "B" "P" "Q" "Stop" "M" "n" "h" "X" "z" >> assumption }
  have g1 "!B' P Q Stop e v out gave m. parts B = parts B' ==> (!j. child B' j ==> waits f act B' j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B' (Stop B') v out gave ==> gang f act B' P Q M e n h X v out gave m ==> ?w o2 g2 m2 C. kin blank B' C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { apply gang_late; assumption }
  have same "parts B = parts B" { simp }
  obtain "?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N n k h Y w o2 g2 m2" { apply g1 "B" "P" "Q" "Stop" "n" "s" "blank" "blank" "\j. memory s" >> assumption }
  apply sole_kin "f" "act" "blank" "B" "C" { assumption }
  apply gang_sole "f" "act" "C" "P" "Q" "N" "n" "k" "h" "Y" "Stop" "w" "o2" "g2" "m2" { assumption } { assumption } { assumption } { assumption }
  { intro; have cb "child B j" { apply kin_leaves "B" "C" >> assumption }; have wl "waits f act B j (P j) /\ leaves_alone f act (Q j)" { have y "!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)" { assumption }; apply y; assumption }; cases wl
    split { apply kin_waits "f" "act" "blank" "B" >> assumption } { assumption } }
qed

theorem drives_sole: !f act h B Poll Leave A X M n z Y N k s.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  drives f act (polls f Leave) (resting_with act A) B s blank blank ==>
  opening act B (polls f Poll) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> sole f act (word_byte B) (word_start B) (parts B) Y N k
proof
  intro; have st "stops f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A))" { apply drives_stops }
  have kid "!j. child B j ==> waits f act B j (polls f Poll j) /\ leaves_alone f act (polls f Leave j)" { apply children >> assumption }
  unfold_at h5 [drives_def]
  apply all_sole "f" "act" "h" "B" "polls f Poll" "polls f Leave" "heading f act (polls f Leave) (resting_with act A)" "X" "M" "n" "z" "Y" "N" "k" "s" >> assumption
qed
