define uses_read f act s q =
  ((act (counter s) = Quiet /\ asks_read f s q) \/ (?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q));

define uses_write f act s q =
  ((act (counter s) = Quiet /\ asks_write f s q) \/ (?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/
   (?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q));

define fenced f act (RP:num -> bool) (WP:num -> bool) (words:num -> bool) s =
  (sort (act (counter s)) <= 4 /\
   (act (counter s) = Quiet ==> !g. ~(step (placed_on s g) f anywhere anywhere = placed_on s g)) /\
   (!q. uses_read f act s q ==> RP q \/ words q) /\ (!q. uses_write f act s q ==> WP q \/ words q));

theorem reads_sort: !f act s q. uses_read f act s q ==> sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)
proof intro; unfold_at h1 [uses_read_def]; cases h1 { left; split { rewrite [h1, sort_def] } { assumption } } { right; split { rewrite [h1, sort_def] } { exists "w"; exists "d"; exists "t"; exists "x"; split >> assumption } } qed

theorem writes_sort: !f act s q. uses_write f act s q ==> sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/
  (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)
proof intro; unfold_at h1 [uses_write_def]; cases h1 { left; split { rewrite [h1, sort_def] } { assumption } } { right; left; split { rewrite [h1, sort_def] } { exists "w"; exists "l"; exists "t"; exists "x"; split >> assumption } } { right; right; split { rewrite [h1, sort_def] } { exists "keeps"; exists "back"; exists "w"; split >> assumption } } qed

theorem fenced_quiet: !f act s g R W RP WP words. act (counter s) = Quiet ==> ~(step (placed_on s g) f R W = placed_on s g) ==> covers RP R ==> covers WP W ==> fenced f act RP WP words s
proof
  intro; have so "sort (act (counter s)) = 1" { rewrite [h1, sort_def] }
  have cr "!q. (R:num -> bool) q ==> RP q" { unfold_at h3 [covers_def]; assumption }; have cw "!q. (W:num -> bool) q ==> WP q" { unfold_at h4 [covers_def]; assumption }
  have mv "~(step (placed_on s g) f R W = placed_on s g)" { assumption }
  unfold [fenced_def]; conjs { arith }
  { intro; intro; intro; have a "step (placed_on s g) f anywhere anywhere = placed_on s g" { apply step_still "f" "s" "g'"; assumption }
    have b "step (placed_on s g) f R W = step (placed_on s g) f anywhere anywhere" { apply step_grant "f" "s" "g" "g" "R" "W" { apply covers_same } { apply covers_same } { assumption } }
    have c "step (placed_on s g) f R W = placed_on s g" { rewrite [b, a] }; absurd }
  { intro; left; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }
    cases k { apply cr; apply asked_read "f" "s" "g" "R" "W" >> assumption } { arith } }
  { intro; left; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }
    cases k { apply cw; apply asked_write "f" "s" "g" "R" "W" >> assumption } { arith } { arith } }
qed

theorem fenced_rest: !f act s RP WP words. act (counter s) = Rest ==> fenced f act RP WP words s
proof
  intro; have so "sort (act (counter s)) = 0" { rewrite [h1, sort_def] }
  unfold [fenced_def]; conjs { arith } { intro; have z "sort (act (counter s)) = 1" { rewrite [h2, sort_def] }; arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }; cases k >> arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }; cases k >> arith }
qed

theorem fenced_call: !f act s RP WP words keeps back w. act (counter s) = Call keeps back w ==> (!q. below w (bank s 31) q ==> WP q) ==> fenced f act RP WP words s
proof
  intro; have so "sort (act (counter s)) = 2" { rewrite [h1, sort_def] }; have eq "act (counter s) = Call keeps back w" { assumption }
  unfold [fenced_def]; conjs { arith } { intro; have z "sort (act (counter s)) = 1" { rewrite [h3, sort_def] }; arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }; cases k >> arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }; cases k { arith } { arith }
    { have z "act (counter s) = Call keeps' back' w'" { assumption }; unfold_at z [eq, act_Call_inj]; have we "w = w'" { assumption }; left; apply h2; rewrite [we]; assumption } }
qed

theorem fenced_ask: !f act s RP WP words w d t x. act (counter s) = First w d t x ==> (!q. cell w (bank s x) q ==> words q) ==> fenced f act RP WP words s
proof
  intro; have so "sort (act (counter s)) = 3" { rewrite [h1, sort_def] }; have eq "act (counter s) = First w d t x" { assumption }
  unfold [fenced_def]; conjs { arith } { intro; have z "sort (act (counter s)) = 1" { rewrite [h3, sort_def] }; arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }; cases k { arith }
    { have z "act (counter s) = First w' d' t' x'" { assumption }; unfold_at z [eq, act_First_inj]; have we "w = w'" { assumption }; have xe "x = x'" { assumption }; right; apply h2; rewrite [we, xe]; assumption } }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }; cases k >> arith }
qed

theorem fenced_tell: !f act s RP WP words w l t x. act (counter s) = Last w l t x ==> (!q. cell w (bank s x) q ==> words q) ==> fenced f act RP WP words s
proof
  intro; have so "sort (act (counter s)) = 4" { rewrite [h1, sort_def] }; have eq "act (counter s) = Last w l t x" { assumption }
  unfold [fenced_def]; conjs { arith } { intro; have z "sort (act (counter s)) = 1" { rewrite [h3, sort_def] }; arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_read f s q \/ (sort (act (counter s)) = 3 /\ ?w d t x. act (counter s) = First w d t x /\ cell w (bank s x) q)" { apply reads_sort; assumption }; cases k >> arith }
  { intro; have k "sort (act (counter s)) = 1 /\ asks_write f s q \/ (sort (act (counter s)) = 4 /\ ?w l t x. act (counter s) = Last w l t x /\ cell w (bank s x) q) \/ (sort (act (counter s)) = 2 /\ ?keeps back w. act (counter s) = Call keeps back w /\ below w (bank s 31) q)" { apply writes_sort; assumption }; cases k { arith }
    { have z "act (counter s) = Last w' l' t' x'" { assumption }; unfold_at z [eq, act_Last_inj]; have we "w = w'" { assumption }; have xe "x = x'" { assumption }; right; apply h2; rewrite [we, xe]; assumption } { arith } }
qed

theorem shed_placed: !s. placed_on s (\q. 0) = shed s
proof apply mach_induct; intro; simp [placed_on_def, shed_def] qed

theorem placed_shed_same: !v s. shed v = shed s ==> placed_on s (memory v) = v
proof intro; apply placed_same; rewrite [h1] qed

theorem fenced_waits: !f act B j P RP WP a. waits f act B j P ==> child B j ==> P (shed a) ==> fenced f act RP WP (word_byte B) a
proof
  intro; unfold_at h1 [waits_def]; have pc "counter (shed a) = counter a" { apply shed_counter; apply shed_twice }; have bk "bank (shed a) = bank a" { apply shed_bank }
  have c "act (counter (shed a)) = Quiet /\ ~(step (shed a) f nothing nothing = shed a) /\ P (step (shed a) f nothing nothing) \/ (?keeps back. act (counter (shed a)) = Call keeps back 0 /\ (!u. called keeps back 0 (shed a) u ==> P u)) \/ (?t x. asks_word act (shed a) x t /\ bank (shed a) x = start_at B j /\ (!v. v < WORD ==> ~(v = number B j) ==> P (gain (shed a) t v)) /\ gain (shed a) t (number B j) = part_entry B j)" { apply h1; assumption }
  cases c
  { have q "act (counter (shed a)) = Quiet" { assumption }; unfold_at q [pc]; have m "~(step (shed a) f nothing nothing = shed a)" { assumption }
    apply fenced_quiet "f" "act" "a" "\q. 0" "nothing" "nothing" { assumption } { rewrite [shed_placed]; assumption } { unfold [covers_def, nothing_def]; intro; absurd } { unfold [covers_def, nothing_def]; intro; absurd } }
  { have q "act (counter (shed a)) = Call keeps back 0" { assumption }; unfold_at q [pc]; apply fenced_call "f" "act" "a" "RP" "WP" "word_byte B" "keeps" "back" "0" { assumption } { intro; have no "~below 0 (bank a 31) q" { apply below_none }; absurd } }
  { have q "asks_word act (shed a) x t" { assumption }; unfold_at q [asks_word_def, pc]; have e "bank (shed a) x = start_at B j" { assumption }; unfold_at e [bk]; have e2 "bank a x = start_at B j" { assumption }
    apply fenced_ask "f" "act" "a" "RP" "WP" "word_byte B" "8" "d" "t" "x" { assumption } { rewrite [e2]; intro; unfold [word_byte_def]; exists "j"; split { assumption } { left; assumption } } }
qed

theorem fenced_leaves: !f act Q RP WP words a. leaves_alone f act Q ==> Q (shed a) ==> fenced f act RP WP words a
proof
  intro; unfold_at h1 [leaves_alone_def]; have pc "counter (shed a) = counter a" { apply shed_counter; apply shed_twice }
  have c "act (counter (shed a)) = Rest \/ act (counter (shed a)) = Quiet /\ ~(step (shed a) f nothing nothing = shed a) /\ Q (step (shed a) f nothing nothing) \/ (?keeps back. act (counter (shed a)) = Call keeps back 0 /\ (!u. called keeps back 0 (shed a) u ==> Q u))" { apply h1; assumption }
  cases c
  { have q "act (counter (shed a)) = Rest" { assumption }; unfold_at q [pc]; apply fenced_rest; assumption }
  { have q "act (counter (shed a)) = Quiet" { assumption }; unfold_at q [pc]; have m "~(step (shed a) f nothing nothing = shed a)" { assumption }
    apply fenced_quiet "f" "act" "a" "\q. 0" "nothing" "nothing" { assumption } { rewrite [shed_placed]; assumption } { unfold [covers_def, nothing_def]; intro; absurd } { unfold [covers_def, nothing_def]; intro; absurd } }
  { have q "act (counter (shed a)) = Call keeps back 0" { assumption }; unfold_at q [pc]; apply fenced_call "f" "act" "a" "RP" "WP" "words" "keeps" "back" "0" { assumption } { intro; have no "~below 0 (bank a 31) q" { apply below_none }; absurd } }
qed

theorem fenced_works: !f act B Q M e n h j m a. working f act B Q M e n h j m a ==> child B j ==> fenced f act (all_reads B) (all_writes B) (word_byte B) (core a)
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
    apply fenced_quiet "f" "act" "core a" "memory v" "part_reads B j" "part_writes B j" { assumption } { rewrite [back]; assumption } { assumption } { assumption } }
  { have q "tells_word act v (done_at B j) (number B j)" { assumption }; unfold_at q [tells_word_def, pc, bk]
    have e2 "bank (core a) x = done_at B j" { assumption }
    apply fenced_tell "f" "act" "core a" "all_reads B" "all_writes B" "word_byte B" "8" "T" "t" "x" { assumption } { rewrite [e2]; intro; unfold [word_byte_def]; exists "j"; split { assumption } { right; assumption } } }
qed

theorem fenced_crew: !f act B P Q M e n h v out gave j a g. crew f act B P Q M e n h v out gave j a g ==> child B j ==> waits f act B j P ==> leaves_alone f act Q ==>
  fenced f act (all_reads B) (all_writes B) (word_byte B) (core a)
proof
  intro; unfold_at h1 [crew_def]
  have c "busy f act B P Q M e n h v out gave j a g \/ Q (shed (core a))" { assumption }
  cases c
  { have bz "busy f act B P Q M e n h v out gave j a g" { assumption }; unfold_at bz [busy_def]
    have d "waiting f act B P Q M e n h j g a \/ working f act B Q M e n h j g a" { assumption }
    cases d { have w "waiting f act B P Q M e n h j g a" { assumption }; unfold_at w [waiting_def]; apply fenced_waits "f" "act" "B" "j" "P" >> assumption } { apply fenced_works "f" "act" "B" "Q" "M" "e" "n" "h" "j" "g" >> assumption } }
  { apply fenced_leaves "f" "act" "Q" >> assumption }
qed

theorem word_there: !B j a q. child B j ==> (a = start_at B j \/ a = done_at B j) ==> cell 8 a q ==> word_byte B q
proof intro; unfold [word_byte_def]; exists "j"; split { assumption } { cases h2 { left; have e "a = start_at B j" { assumption }; have z "cell 8 a q" { assumption }; unfold_at z [e]; assumption } { right; have e "a = done_at B j" { assumption }; have z "cell 8 a q" { assumption }; unfold_at z [e]; assumption } } qed

theorem fenced_lead: !f act B C Q Stop v out gave s. decent f act ==> stops f act Q Stop ==> kin blank B C ==> soon f C (Stop C) v out gave ==> shed v = shed s ==>
  fenced f act (all_reads B) (all_writes B) (word_byte B) s
proof
  intro; obtain "?D. kin gave C D /\ now f act D Q Stop v out gave" { apply soon_now >> assumption }
  have k1 "word_byte D = word_byte C" { apply kin_bytes "gave"; assumption }; have k2 "word_byte C = word_byte B" { apply kin_bytes "blank"; assumption }
  have r1 "all_reads D = all_reads B /\ all_writes D = all_writes B" { have a "kin gave C D" { assumption }; unfold_at a [kin_def]; have b "kin blank B C" { assumption }; unfold_at b [kin_def]; have x1 "all_reads D = all_reads C" { assumption }; have x2 "all_reads C = all_reads B" { assumption }; have x3 "all_writes D = all_writes C" { assumption }; have x4 "all_writes C = all_writes B" { assumption }; rewrite [x1, x2, x3, x4]; simp }
  cases r1; have rr "all_reads D = all_reads B" { assumption }; have ww "all_writes D = all_writes B" { assumption }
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
      apply fenced_call "f" "act" "s" "all_reads B" "all_writes B" "word_byte B" "keeps" "back" "w" { assumption } { intro; have m "may_set D out q" { apply w; assumption }; unfold_at m [may_set_def, ww]; assumption } }
    { have z "give_stop f act D Q (Stop D) v out gave" { assumption }; unfold_at z [give_stop_def]; have y "tells_word act v (start_at D j) (number D j)" { assumption }; unfold_at y [tells_word_def, pc, bk]; have e2 "bank s x = start_at D j" { assumption }
      apply fenced_tell "f" "act" "s" "all_reads B" "all_writes B" "word_byte B" "8" "T" "t" "x" { assumption } { rewrite [e2]; intro; have b "word_byte D q" { apply word_there "D" "j" "start_at D j" { assumption } { left; simp } { assumption } }; unfold_at b [k1, k2]; assumption } }
    { have z "take_stop f act D (Stop D) v out gave" { assumption }; unfold_at z [take_stop_def]; have y "asks_word act v x t" { assumption }; unfold_at y [asks_word_def, pc]; have e0 "bank v x = done_at D j" { assumption }; unfold_at e0 [bk]; have e2 "bank s x = done_at D j" { assumption }
      apply fenced_ask "f" "act" "s" "all_reads B" "all_writes B" "word_byte B" "8" "d" "t" "x" { assumption } { rewrite [e2]; intro; have b "word_byte D q" { apply word_there "D" "j" "done_at D j" { assumption } { right; simp } { assumption } }; unfold_at b [k1, k2]; assumption } } }
  { have q "act (counter v) = Quiet" { assumption }; unfold_at q [pc]
    apply fenced_quiet "f" "act" "s" "memory v" "may_see D out" "may_set D out" { assumption } { rewrite [back]; assumption } { unfold [covers_def, may_see_def]; rewrite [rr]; intro; assumption } { unfold [covers_def, may_set_def]; rewrite [ww]; intro; assumption } }
qed

theorem kin_leaves: !B C j. kin blank B C ==> child C j ==> child B j
proof intro; have e "child C = child B" { apply kin_child "blank"; assumption }; have z "child C j" { assumption }; unfold_at z [e]; assumption qed

theorem all_fenced: !f act h B P Q Stop X M n z Y N k s i.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)) ==>
  stops f act Q Stop ==> soon f B (Stop B) s blank blank ==>
  opening act B P h M n z X s ==>
  honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> i < parts B ==>
  fenced f act (all_reads B) (all_writes B) (word_byte B) (core (Y i))
proof
  intro
  have g0 "gang f act B P Q M n n h X s blank blank (\j. memory s)" { apply gang_start "f" "act" "B" "P" "Q" "Stop" "M" "n" "h" "X" "z" >> assumption }
  have lt "late f act h (parts B) X M n Y N k" { assumption }
  have g1 "!B' P Q Stop e v out gave m. parts B = parts B' ==> (!j. child B' j ==> waits f act B' j (P j) /\ leaves_alone f act (Q j)) ==> decent f act ==> stops f act Q Stop ==> soon f B' (Stop B') v out gave ==> gang f act B' P Q M e n h X v out gave m ==> ?w o2 g2 m2 C. kin blank B' C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N e k h Y w o2 g2 m2" { apply gang_late; assumption }
  have same "parts B = parts B" { simp }
  obtain "?w o2 g2 m2 C. kin blank B C /\ soon f C (Stop C) w o2 g2 /\ gang f act C P Q N n k h Y w o2 g2 m2" { apply g1 "B" "P" "Q" "Stop" "n" "s" "blank" "blank" "\j. memory s" >> assumption }
  have gg "gang f act C P Q N n k h Y w o2 g2 m2" { assumption }; unfold_at gg [gang_def]
  by_cases "i = 0"
  { have i0 "i = 0" { assumption }; rewrite [i0]; have ld "lead f act C N n k h (Y 0) w o2 g2" { assumption }
    have sv "shed w = shed (core (Y 0))" { apply lead_shed "f" "act" "C" "N" "n" "k" "h" "Y 0" "w" "o2" "g2"; assumption }
    apply fenced_lead "f" "act" "B" "C" "Q" "Stop" "w" "o2" "g2" >> assumption }
  { have cb "child B i" { unfold [child_def]; split >> arith }
    have ce "child C = child B" { apply kin_child "blank"; assumption }
    have cc "child C i" { rewrite [ce]; assumption }
    have kids "!j. child C j ==> crew f act C (P j) (Q j) N n k h w o2 g2 j (Y j) (m2 j)" { assumption }
    have wl "waits f act B i (P i) /\ leaves_alone f act (Q i)" { have y "!j. child B j ==> waits f act B j (P j) /\ leaves_alone f act (Q j)" { assumption }; apply y; assumption }; cases wl
    have wc "waits f act C i (P i)" { apply kin_waits "f" "act" "blank" "B" >> assumption }
    have fc "fenced f act (all_reads C) (all_writes C) (word_byte C) (core (Y i))" { apply fenced_crew "f" "act" "C" "P i" "Q i" "N" "n" "k" "h" "w" "o2" "g2" "i" "Y i" "m2 i" { apply kids; assumption } { assumption } { assumption } { assumption } }
    have kb "word_byte C = word_byte B" { apply kin_bytes "blank"; assumption }
    have b "kin blank B C" { assumption }; unfold_at b [kin_def]; have x2 "all_reads C = all_reads B" { assumption }; have x4 "all_writes C = all_writes B" { assumption }
    unfold_at fc [kb, x2, x4]; assumption }
qed
