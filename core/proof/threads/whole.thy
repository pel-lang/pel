define idle_kid p (kr:num -> num -> num) (kz:num -> bool) (kc:num -> bool) (kn:num -> bool) (kv:num -> bool) j (u:mach) =
  ?v. u = Mach (UPDATE (kr j) 8 v) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j);

theorem update_again: !(r:num -> num) k v w. UPDATE (UPDATE r k v) k w = UPDATE r k w
proof intro; ext; rewrite [put_apply, put_apply, put_apply]; by_cases "x = k" { simp [h1] } { simp [h1] } qed

define last_words (P:mach -> bool) (C:pool) = P;

theorem kid_waits: !f act p d1 d2 ds df b L Rd Wr RP WP kr kz kc kn kv j. hall f act p d1 d2 ds df b L kr ==> child (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) j ==>
  child_code f act (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) j (idle_kid p kr kz kc kn kv j) (resign act j)
proof
  intro; unfold_at h1 [hall_def]; note k yard_parts "b" "L" "(kids p kr kz kc kn kv)" "Rd" "Wr" "RP" "WP"; cases k
  have e1 "start_at (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have e2 "number (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = lap L" { assumption }; have e3 "part_entry (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = (\j. gain ((kids p kr kz kc kn kv) j) 8 (lap L j))" { assumption }
  note yc yard_child "b" "L" "(kids p kr kz kc kn kv)" "Rd" "Wr" "RP" "WP" "j"
  apply wait_by
  { intro; have ik "idle_kid p kr kz kc kn kv j u" { assumption }; unfold_at ik [idle_kid_def]; have eu "u = Mach (UPDATE (kr j) 8 v) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)" { assumption }
    cases yc; have jp "0 < j" { assumption }; have ks "kid_state b L p kr act j" { have y "!j. 0 < j ==> kid_state b L p kr act j" { assumption }; apply y; assumption }; unfold_at ks [kid_state_def]
    have k0 "kr j 0 = lap L j" { assumption }; have k1 "kr j 1 = b + bay L j * 131072" { assumption }; have lw "lap L j < WORD" { assumption }
    have w4 "WADD (p + 228) 4 = p + 228 + 4" { apply wadd_small >> arith }; have p4 "p + 228 + 4 = p + 232" { arith }
    have gi "!w. w < WORD ==> gain (Mach (UPDATE (kr j) 8 v) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)) 8 w = Mach (UPDATE (kr j) 8 w) (kz j) (kc j) (p + 232) (\q:num. 0) (kn j) (kv j)"
    { intro; have g "gain (Mach (UPDATE (kr j) 8 v) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)) 8 w = Mach (UPDATE (UPDATE (kr j) 8 v) 8 w) (kz j) (kc j) (p + 228 + 4) (\q:num. 0) (kn j) (kv j)" { apply gain_is >> assumption }; rewrite [g, p4, update_again] }
    have ge "gain (kids p kr kz kc kn kv j) 8 (lap L j) = Mach (UPDATE (kr j) 8 (lap L j)) (kz j) (kc j) (p + 232) (\q:num. 0) (kn j) (kv j)"
    { rewrite [kids_def]; have g "gain (Mach (kr j) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)) 8 (lap L j) = Mach (UPDATE (kr j) 8 (lap L j)) (kz j) (kc j) (p + 228 + 4) (\q:num. 0) (kn j) (kv j)" { apply gain_is >> assumption }; rewrite [g, p4] }
    exists "8"; exists "1"; conjs
    { unfold [asks_word_def]; exists "1"; rewrite [eu, counter_def]; split { assumption } { simp } }
    { rewrite [eu, bank_def, e1]; simp [put_apply]; assumption }
    { rewrite [eu, e2, e3, ge]; apply gi; assumption }
    { rewrite [e2]; intro; have g "gain (Mach (UPDATE (kr j) 8 v) (kz j) (kc j) (p + 228) (\q:num. 0) (kn j) (kv j)) 8 v' = Mach (UPDATE (kr j) 8 v') (kz j) (kc j) (p + 232) (\q:num. 0) (kn j) (kv j)" { apply gi; assumption }; rewrite [eu, g]
      apply kid_miss "p" "v'" "lap L j" { assumption } { assumption } { simp [put_apply] } { simp [put_apply]; assumption } { assumption } { assumption } { assumption }
      apply leave; unfold [idle_kid_def]; exists "WSUB v' (lap L j)"; rewrite [update_again] } }
  { intro; have a "resign act j u" { assumption }; unfold_at a [resign_def, waited_def]; assumption }
qed

define room_words b L q = ?r. r < L /\ (cell 8 (b + r * 131072) q \/ cell 8 (b + r * 131072 + 128) q);

theorem words_room: !b L kid Rd Wr RP WP q. word_byte (yard b L kid Rd Wr RP WP) q ==> room_words b L q
proof
  intro; unfold_at h1 [word_byte_def]; note yp yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases yp
  have s1 "start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have s2 "done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }
  have in "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply yard_child "b" "L" "kid" "Rd" "Wr" "RP" "WP"; assumption }; cases in
  have two "cell 8 (start_at (yard b L kid Rd Wr RP WP) j) q \/ cell 8 (done_at (yard b L kid Rd Wr RP WP) j) q" { assumption }; unfold_at two [s1, s2]
  unfold [room_words_def]; exists "bay L j"; split >> assumption
qed

define room_starts b L a = ?r. r < L /\ (a = b + r * 131072 \/ a = b + r * 131072 + 128);

theorem room_sets: !b L kid Rd Wr RP WP. word_byte (yard b L kid Rd Wr RP WP) = room_words b L /\ word_start (yard b L kid Rd Wr RP WP) = room_starts b L
proof
  intro; note yp yard_parts "b" "L" "kid" "Rd" "Wr" "RP" "WP"; cases yp
  have s1 "start_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072)" { assumption }; have s2 "done_at (yard b L kid Rd Wr RP WP) = (\j. b + bay L j * 131072 + 128)" { assumption }
  have at "!r. r < L ==> child (yard b L kid Rd Wr RP WP) (seat L r 1) /\ bay L (seat L r 1) = r" { intro; split { apply seat_child { assumption } { arith } { simp [WORD_def] } } { have y "bay L (seat L r 1) = r /\ lap L (seat L r 1) = 1" { apply seat_places { assumption } { arith } }; cases y; assumption } }
  split
  { ext; split { intro; apply words_room "b" "L" "kid" "Rd" "Wr" "RP" "WP"; assumption }
    { intro; have w "room_words b L x" { assumption }; unfold_at w [room_words_def]; have a "child (yard b L kid Rd Wr RP WP) (seat L r 1) /\ bay L (seat L r 1) = r" { apply at; assumption }; cases a; have e "bay L (seat L r 1) = r" { assumption }
      unfold [word_byte_def]; rewrite [s1, s2]; exists "seat L r 1"; rewrite [e]; split >> assumption } }
  { ext; split     { intro; have w "word_start (yard b L kid Rd Wr RP WP) x" { assumption }; unfold_at w [word_start_def, s1, s2]; unfold [room_starts_def]; have in "bay L j < L /\ 1 <= lap L j /\ lap L j < WORD /\ 0 < j" { apply yard_child "b" "L" "kid" "Rd" "Wr" "RP" "WP"; assumption }; cases in; exists "bay L j"; split >> assumption }
    { intro; have w "room_starts b L x" { assumption }; unfold_at w [room_starts_def]; have a "child (yard b L kid Rd Wr RP WP) (seat L r 1) /\ bay L (seat L r 1) = r" { apply at; assumption }; cases a; have e "bay L (seat L r 1) = r" { assumption }
      unfold [word_start_def]; rewrite [s1, s2]; exists "seat L r 1"; rewrite [e]; split >> assumption } }
qed

theorem fenced_words: !f act RP WP A B s. fenced f act RP WP A s ==> (!q. A q ==> B q) ==> fenced f act RP WP B s
proof
  intro; unfold_at h1 [fenced_def]; unfold [fenced_def]; conjs { assumption } { assumption }
  { intro; have y "RP q \/ A q" { have z "!q. uses_read f act s q ==> RP q \/ A q" { assumption }; apply z; assumption }; cases y { left; assumption } { right; apply h2; assumption } }
  { intro; have y "WP q \/ A q" { have z "!q. uses_write f act s q ==> WP q \/ A q" { assumption }; apply z; assumption }; cases y { left; assumption } { right; apply h2; assumption } }
qed

theorem threads_run: !f act p d1 d2 ds df b L Rd Wr RP WP kr kz kc kn kv R W P h X M n z Y N k s. hall f act p d1 d2 ds df b L kr ==> camp b L RP WP ==>
  guards (tent b L (kids p kr kz kc kn kv) RP WP) R W ==> weaves f act (tent b L (kids p kr kz kc kn kv) RP WP) R W s P ==> (!t. P t ==> act (counter t) = Rest) ==>
  (0 < L ==> load 8 (memory s) (b + 256) < WORD) ==>
  opening act (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) (polls f (idle_kid p kr kz kc kn kv)) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (1 + DIFF WORD 1 * L) X M n Y N k ==>
  (!i. i < 1 + DIFF WORD 1 * L ==> fenced f act RP WP (room_words b L) (core (Y i))) /\
  sole f act (room_words b L) (room_starts b L) (1 + DIFF WORD 1 * L) Y N k /\
  (act (counter (core (Y 0))) = Rest ==> ?v. P v /\ shed v = shed (core (Y 0)) /\ !q. own RP WP q ==> newest N h k q = memory v q)
proof
  intro; have ha "hall f act p d1 d2 ds df b L kr" { assumption }; unfold_at ha [hall_def]; have ca "camp b L RP WP" { assumption }; unfold_at ca [camp_def]
  note yp yard_parts "b" "L" "(kids p kr kz kc kn kv)" "Rd" "Wr" "RP" "WP"; cases yp
  have e0 "parts (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = 1 + DIFF WORD 1 * L" { assumption }; have e1 "all_reads (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = RP" { assumption }; have e2 "all_writes (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = WP" { assumption }
  have ok "word_ok (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)" { apply yard_ok { have dm "b = 16 * DIV b 16 + MOD b 16 /\ MOD b 16 < 16" { apply div_mod; arith }; cases dm; apply arith_mod "b" "8" "2 * DIV b 16" "0" >> arith } { arith } { assumption } { assumption } }
  have te "tent b L (kids p kr kz kc kn kv) RP WP (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) blank (memory s)"
  { by_cases "0 < L" { unfold [tent_def]; exists "load 8 (memory s) (b + 256)"; exists "Rd"; exists "Wr"; conjs { have y "0 < L ==> load 8 (memory s) (b + 256) < WORD" { assumption }; apply y; assumption } { intro; simp } { simp } { intro; have no "~blank j" { apply blank_is }; absurd } }
    { unfold [tent_def]; exists "0"; exists "Rd"; exists "Wr"; conjs { simp [WORD_def] } { intro; absurd } { simp } { intro; have no "~blank j" { apply blank_is }; absurd } } }
  have we "weaves f act (tent b L (kids p kr kz kc kn kv) RP WP) R W s P" { assumption }; unfold_at we [weaves_def]
  have dr "drives f act (polls f (resign act)) (homely (tent b L (kids p kr kz kc kn kv) RP WP) P) (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) s blank blank" { have y "guards (tent b L (kids p kr kz kc kn kv) RP WP) R W ==> !B gave. tent b L (kids p kr kz kc kn kv) RP WP B gave (memory s) ==> drives f act (polls f (resign act)) (homely (tent b L (kids p kr kz kc kn kv) RP WP) P) B s blank gave" { assumption }; apply y >> assumption }
  have dr2 "drives f act (polls f (resign act)) (resting_with act (last_words P)) (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) s blank blank"
  { apply drives_bind "f" "act" "polls f (resign act)" "homely (tent b L (kids p kr kz kc kn kv) RP WP) P" { assumption }
    intro; have ho "homely (tent b L (kids p kr kz kc kn kv) RP WP) P B u out gave" { assumption }; unfold_at ho [homely_def]; apply drives_now; unfold [resting_with_def, last_words_def, rest_stop_def]; conjs { have y "!t. P t ==> act (counter t) = Rest" { assumption }; apply y; assumption } { intro; have eb "out = blank" { assumption }; have o "out j" { assumption }; unfold_at o [eb]; have no "~blank j" { apply blank_is }; absurd } { assumption } }
  conjs
  { intro; have fe "fenced f act (all_reads (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (all_writes (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (word_byte (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (core (Y i))"
    { apply drives_fenced "f" "act" "h" "yard b L (kids p kr kz kc kn kv) Rd Wr RP WP" "idle_kid p kr kz kc kn kv" "resign act" "last_words P" "X" "M" "n" "z" "Y" "N" "k" "s" { assumption } { rewrite [e0]; arith } { assumption } { intro; apply kid_waits "f" "act" "p" "d1" "d2" "ds" "df" >> assumption } { assumption } { assumption } { assumption } { rewrite [e0]; assumption } { rewrite [e0]; assumption } }
    unfold_at fe [e1, e2]; apply fenced_words "f" "act" "RP" "WP" "word_byte (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)" { assumption } { intro; apply words_room "b" "L" "(kids p kr kz kc kn kv)" "Rd" "Wr" "RP" "WP"; assumption } }
  { have s "sole f act (word_byte (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (word_start (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (parts (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) Y N k" { apply drives_sole "f" "act" "h" "yard b L (kids p kr kz kc kn kv) Rd Wr RP WP" "idle_kid p kr kz kc kn kv" "resign act" "last_words P" "X" "M" "n" "z" "Y" "N" "k" "s" { assumption } { rewrite [e0]; arith } { assumption } { intro; apply kid_waits "f" "act" "p" "d1" "d2" "ds" "df" >> assumption } { assumption } { assumption } { assumption } { rewrite [e0]; assumption } }
    note two room_sets "b" "L" "(kids p kr kz kc kn kv)" "Rd" "Wr" "RP" "WP"; cases two; have w1 "word_byte (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = room_words b L" { assumption }; have w2 "word_start (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) = room_starts b L" { assumption }; unfold_at s [e0, w1, w2]; assumption }
  intro
  have fin "?C v. kin blank (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP) C /\ last_words P C v /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (all_writes (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) q ==> newest N h k q = memory v q"
  { apply drives_end "f" "act" "h" "yard b L (kids p kr kz kc kn kv) Rd Wr RP WP" "idle_kid p kr kz kc kn kv" "resign act" "last_words P" "X" "M" "n" "z" "Y" "N" "k" "s" { assumption } { rewrite [e0]; arith } { assumption } { intro; apply kid_waits "f" "act" "p" "d1" "d2" "ds" "df" >> assumption } { assumption } { assumption } { assumption } { rewrite [e0]; assumption } { assumption } }
  cases fin; have la "last_words P C v" { assumption }; unfold_at la [last_words_def]; have ne "!q. own (all_reads (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) (all_writes (yard b L (kids p kr kz kc kn kv) Rd Wr RP WP)) q ==> newest N h k q = memory v q" { assumption }; unfold_at ne [e1, e2]
  exists "v"; conjs >> assumption
qed
