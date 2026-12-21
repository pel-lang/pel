define start_stream off =
  Cons (Adr 24 off) (Cons (Movz 21 1024) (Cons (Mul 21 21 21)
  (Cons (Mov 0 24) (Cons (Mov 1 21) (Cons (Adr 9 120) (Cons (Blr 9)
  (Cons (Mov 22 0) (Cons (Cmp 21 22) (Cons (Blo 76) (Cons (Movz 23 0)
  (Cons (Sub 2 22 23) (Cons (Cbz 2 40) (Cons (Cbz 0 48) (Cons (Movz 0 1) (Cons (Add 1 24 23) (Cons (Movz 8 64) (Cons Undefined
  (Cons (Cmp 2 0) (Cons (Blo 24) (Cons (Add 23 23 0) (Cons (Branch 18446744073709551576)
  (Cons (Movz 0 0) (Cons (Movz 8 93) (Cons Undefined
  (Cons (Movz 0 2) (Cons (Movz 8 93) (Cons Undefined
  (Cons (Sub 0 22 21) (Cons (Movz 9 125) (Cons (Cmp 0 9) (Cons (Blo 8) (Cons (Mov 0 9) (Cons (Movz 8 93) (Cons Undefined Nil))))))))))))))))))))))))))))))))));

define exit_code k = (if DIFF k 1048576 < 125 then DIFF k 1048576 else 125);

theorem stream_first: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ WADD p off = B /\ B + 1048576 < WORD ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = p + 140 /\ h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 30 = p + 28 /\ k 0 = B /\ k 1 = 1048576 /\ k 24 = B /\ k 21 = 1048576 /\ k 2 = r 2 /\ k 3 = r 3))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_stream off) f p" { assumption }
  unfold_at t [start_stream_def, installed_def, add_assoc]
  have big "1048576 < WORD" { arith [WORD_def] }
  run_to "p + 140" [] >> { at_pc "p + 140"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]
    repeat { apply upd_small { arith } }; assumption } }
qed

theorem stream_first_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ WADD p off = B /\ B + 1048576 < WORD ==>
  ?kk zz cc nff vff. reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc (p + 140) h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 30 = p + 28 /\ kk 0 = B /\ kk 1 = 1048576 /\ kk 24 = B /\ kk 21 = 1048576 /\ kk 2 = r 2 /\ kk 3 = r 3
proof
  intro
  obtain "?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = p + 140 /\ h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ k 30 = p + 28 /\ k 0 = B /\ k 1 = 1048576 /\ k 24 = B /\ k 21 = 1048576 /\ k 2 = r 2 /\ k 3 = r 3))" { apply stream_first "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc pp hh nff vff) /\ pp = p + 140 /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 30 = p + 28 /\ kk 0 = B /\ kk 1 = 1048576 /\ kk 24 = B /\ kk 21 = 1048576 /\ kk 2 = r 2 /\ kk 3 = r 3" { apply at_reach "f" "R" "W" "Mach r z c p h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have pe "pp = p + 140" { assumption }
  have rr "reaches f R W (Mach r z c p h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he, pe]
  exists "kk" "zz" "cc" "nff" "vff"; conjs >> assumption
qed

theorem stream_back: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 21 = 1048576 /\ r 24 = B ==>
  ?u. reaches f R W (Mach r z c (p + 28) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\
    ((p1 = p + 136 /\ k 8 = 93 /\ 1048576 < r 0 /\ k 0 = exit_code (r 0)) \/ (p1 = p + 96 /\ k 8 = 93 /\ k 0 = 0 /\ r 0 = 0) \/ (p1 = p + 68 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B /\ k 2 = k 22))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_stream off) f p" { assumption }
  unfold_at t [start_stream_def, installed_def, add_assoc]
  have big "1048576 < WORD" { arith [WORD_def] }
  run_to "p + 136" "p + 96" "p + 68" "p + 108" [] >> {
    { at_pc "p + 108"; at_state { words []; contradiction; arith } }
  | { at_pc "p + 136"; at_state { words []; apply reach_here; have rw "r 0 < WORD" { apply pre_2 }
      simp [at_def, update_at, update_same, exit_code_def]
      conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption | { ifs; arith } | { intro; arith } } } }
  | { at_state { words []; apply reach_here; simp [at_def, update_at, update_same]
      { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption }
      | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem stream_back_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 21 = 1048576 /\ r 24 = B ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 28) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\
    ((pp = p + 136 /\ kk 8 = 93 /\ 1048576 < r 0 /\ kk 0 = exit_code (r 0)) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 0 = 0) \/ (pp = p + 68 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B /\ kk 2 = kk 22))
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 28) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ ((p1 = p + 136 /\ k 8 = 93 /\ 1048576 < r 0 /\ k 0 = exit_code (r 0)) \/ (p1 = p + 96 /\ k 8 = 93 /\ k 0 = 0 /\ r 0 = 0) \/ (p1 = p + 68 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B /\ k 22 = r 0 /\ k 23 = 0 /\ 0 < k 22 /\ k 22 <= 1048576 /\ k 1 = B /\ k 2 = k 22))))" { apply stream_back "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 28) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ ((pp = p + 136 /\ kk 8 = 93 /\ 1048576 < r 0 /\ kk 0 = exit_code (r 0)) \/ (pp = p + 96 /\ kk 8 = 93 /\ kk 0 = 0 /\ r 0 = 0) \/ (pp = p + 68 /\ kk 8 = 64 /\ kk 0 = 1 /\ kk 21 = 1048576 /\ kk 24 = B /\ kk 22 = r 0 /\ kk 23 = 0 /\ 0 < kk 22 /\ kk 22 <= 1048576 /\ kk 1 = B /\ kk 2 = kk 22))" { apply at_reach "f" "R" "W" "Mach r z c (p + 28) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 28) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem stream_bad2: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 2 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 72) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\
    p1 = p + 108 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_stream off) f p" { assumption }
  unfold_at t [start_stream_def, installed_def, add_assoc]
  have big "1048576 < WORD" { arith [WORD_def] }
  have no "~(r 0 <= r 2)" { intro; arith }
  run_to "p + 108" [] >> { { at_pc "p + 108"; at_state { words []; apply reach_here; simp [at_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } } }
qed

theorem stream_bad2_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 2 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\
    pp = p + 108 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 72) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 108 /\ k 8 = 93 /\ k 0 = 2))" { apply stream_bad2 "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 108 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 72) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

define stream_after_write p B (r:num -> num) (k:num -> num) pc =
  ((pc = p + 96 /\ k 8 = 93 /\ k 0 = 0 /\ r 23 + r 0 = r 22) \/
   (pc = p + 68 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B /\ k 22 = r 22 /\
    k 23 = r 23 + r 0 /\ k 23 < k 22 /\ k 1 = B + k 23 /\ k 2 + k 23 = k 22 /\ 0 < r 0) \/
   (pc = p + 108 /\ k 8 = 93 /\ k 0 = 2 /\ r 0 = 0));

theorem stream_wrote: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 21 = 1048576 /\ r 24 = B /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?u. reaches f R W (Mach r z c (p + 72) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\
    stream_after_write p B r k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (start_stream off) f p" { assumption }
  unfold_at t [start_stream_def, installed_def, add_assoc]
  have big "1048576 < WORD" { arith [WORD_def] }
  have ed "r 22 = r 23 + DIFF (r 22) (r 23)" { apply diff_spec; arith }
  run_to "p + 96" "p + 68" "p + 108" [] >> {
    at_state { words []; apply reach_here; simp [at_def, stream_after_write_def, update_at, update_same]
      { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption }
      | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption } } } } }
qed

theorem stream_wrote_x: !f R W p off B (r:num -> num) z c h nf vf.
  installed (start_stream off) f p /\ p + 144 < WORD /\ (!y. r y < WORD) /\ B + 1048576 < WORD /\
  r 21 = 1048576 /\ r 24 = B /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\
    stream_after_write p B r kk pp
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 72) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ stream_after_write p B r k p1))" { apply stream_wrote "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ stream_after_write p B r kk pp" { apply at_reach "f" "R" "W" "Mach r z c (p + 72) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

primrec positive_puts:
  (!t1. positive_puts Quiet t1 <=> t1 = Quiet) /\
  (!k (x:num -> num) t t1. positive_puts (Got k x t) t1 <=> t1 = Got k x t) /\
  (!k (x:num -> num) t t1. positive_puts (Put k x t) t1 <=> t1 = Put k x t \/ (0 < k /\ positive_puts t t1)) /\
  (!c t t1. positive_puts (Exit c t) t1 <=> t1 = Exit c t) /\
  (!k m (x:num -> num) t t1. positive_puts (Sys k m x t) t1 <=> t1 = Sys k m x t);

theorem positive_puts_refl: !t. positive_puts t t
proof apply trace_induct >> { intro; unfold [positive_puts_def]; simp } qed

define flush_step t t1 n =
  (positive_puts t t1 \/ (n = 0 /\ ?x u. t = Put 0 x u /\ positive_puts u t1));

theorem flush_put: !n x t t1. positive_puts t t1 ==> flush_step (Put n x t) t1 n
proof
  intro; unfold [flush_step_def]; cases "n = 0"
  { have eq "n = 0" { assumption }; right; split { assumption } { exists "x" "t"; rewrite [eq]; simp } }
  { left; unfold [positive_puts_def]; right; split { arith } { assumption } }
qed

theorem flush_progress: !t t1 n. flush_step t t1 n /\ 0 < n ==> positive_puts t t1
proof
  intro; unfold_at h1 [flush_step_def]; cases h1
  { assumption }
  { contradiction; arith }
qed

define stream_short (E:elog -> num -> (num -> num) -> bool) t =
  (?t1 j y k. E (elog_of t1) k y /\ puts t t1 j y /\ j < k /\ k <= 1048576 /\ flush_step t t1 0);

define stream_live (A:elog -> bool) (E:elog -> num -> (num -> num) -> bool) t =
  (A (elog_of t) \/ ?t1 j y k. E (elog_of t1) k y /\ puts t t1 j y /\ j <= k /\
    (t = t1 \/ (k <= 1048576 /\ (positive_puts t t1 \/ (j < k /\ flush_step t t1 0)))));

define stream_told (A:elog -> bool) (E:elog -> num -> (num -> num) -> bool) t =
  (stream_live A E t \/ (?t1. t = Exit 2 t1 /\ (t1 = Quiet \/ stream_short E t1)) \/
   (?t1 t2 y k. t = Exit 0 t2 /\ k <= 1048576 /\ E (elog_of t1) k y /\ puts t2 t1 k y /\ positive_puts t2 t1 /\ (k = 0 ==> t2 = t1)) \/
   (?t1 k y. t = Exit (exit_code k) t1 /\ 1048576 < k /\ E (elog_of t1) k y));

theorem stream_put: !A E t t1 j y k.
  E (elog_of t1) k y /\ puts t t1 j y /\ j <= k /\ k <= 1048576 /\ positive_puts t t1 ==> stream_live A E t
proof
  intro; unfold [stream_live_def]; right; exists "t1" "j" "y" "k"
  conjs >> { assumption | { right; split { assumption } { left; assumption } } }
qed

theorem stream_short_live: !A E t. stream_short E t ==> stream_live A E t
proof
  intro; unfold_at h1 [stream_short_def]; unfold [stream_live_def]; right; exists "t1" "j" "y" "k"
  conjs >> { assumption | arith | { right; split { assumption } { right; split >> assumption } } }
qed

theorem stream_missing: !E t t1 j y k.
  E (elog_of t1) k y /\ puts t t1 j y /\ j < k /\ k <= 1048576 /\ positive_puts t t1 ==> stream_short E t
proof
  intro; unfold [stream_short_def]; exists "t1" "j" "y" "k"
  conjs >> { assumption | { unfold [flush_step_def]; left; assumption } }
qed

theorem stream_open: !A E t. stream_live A E t ==> stream_told A E t
proof intro; unfold [stream_told_def]; left; assumption qed

theorem stream_done: !A E t t1 y k.
  k <= 1048576 /\ E (elog_of t1) k y /\ puts t t1 k y /\ positive_puts t t1 /\ (k = 0 ==> t = t1) ==>
  stream_told A E (Exit 0 t)
proof intro; unfold [stream_told_def]; right; right; left; exists "t1" "t" "y" "k"; conjs >> { simp | assumption } qed

theorem stream_told_exit: !A E c t.
  stream_told A E (Exit c t) /\ ~A (elog_of (Exit c t)) /\ (!k y. ~E (elog_of (Exit c t)) k y) ==>
  (c = 2 /\ (t = Quiet \/ stream_short E t)) \/
  (?t1 k y. c = 0 /\ k <= 1048576 /\ E (elog_of t1) k y /\ puts t t1 k y /\ positive_puts t t1 /\ (k = 0 ==> t = t1)) \/
  (?k y. c = exit_code k /\ 1048576 < k /\ E (elog_of t) k y)
proof
  intro; unfold_at h1 [stream_told_def]; cases h1
  { have live "stream_live A E (Exit c t)" { assumption }
    unfold_at live [stream_live_def]; cases h4
    { absurd }
    { have p "puts (Exit c t) t1 j y" { assumption }
      unfold_at p [puts_def]
      have eq "t1 = Exit c t" { assumption }
      have ok "(E:elog -> num -> (num -> num) -> bool) (elog_of t1) k y" { assumption }
      unfold_at ok [eq]; use h3 "k" "y"; absurd } }
  { have ex "Exit c t = Exit 2 t1" { assumption }
    unfold_at ex [trace_Exit_inj]
    have eq "t = t1" { assumption }
    left; split { assumption } { rewrite [eq]; assumption } }
  { have ex "Exit c t = Exit 0 t2" { assumption }
    unfold_at ex [trace_Exit_inj]
    have eq "t = t2" { assumption }
    right; left; exists "t1" "k" "y"; conjs >> { assumption | { rewrite [eq]; assumption } } }
  { have ex "Exit c t = Exit (exit_code k) t1" { assumption }
    unfold_at ex [trace_Exit_inj]
    have eq "t = t1" { assumption }
    right; right; exists "k" "y"; conjs >> { assumption | { rewrite [eq]; assumption } } }
qed

define stream_write p B (E0:elog -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc (h:num -> num) =
  (pc = p + 68 /\ k 8 = 64 /\ k 0 = 1 /\ k 21 = 1048576 /\ k 24 = B /\ k 23 < k 22 /\ k 22 <= 1048576 /\ k 1 = B + k 23 /\ k 2 + k 23 = k 22 /\
   (?t1. E0 (elog_of t1) (k 22) (\i. h (B + i)) /\ puts t t1 (k 23) (\i. h (B + i)) /\ positive_puts t t1));

define stream_exit p (A0:elog -> bool) (E0:elog -> num -> (num -> num) -> bool) (t:trace) (k:num -> num) pc =
  ((pc = p + 108 \/ pc = p + 96 \/ pc = p + 136) /\ k 8 = 93 /\ stream_told A0 E0 t /\ (~closed t ==> stream_told A0 E0 (Exit (k 0) t)));

define stream_at p B sp (A0:elog -> bool) (E0:elog -> num -> (num -> num) -> bool) (W:num -> bool) (h0:num -> num) s t =
  at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
    (stream_write p B E0 t k pc h \/ stream_exit p A0 E0 t k pc));

define stream_return p B (E:elog -> num -> (num -> num) -> bool) r u x =
  (mpc u = p + 28 /\ abi (regs u) r /\ E x (regs u 0) (\i. memory u (B + i)));

define stream_env (R:num -> bool) W p e off B sp (A0:elog -> bool) (E0:elog -> num -> (num -> num) -> bool) (h0:num -> num) (a2:num) (a3:num) =
  (installed (start_stream off) (within p e (fetch h0)) p /\
   svc h0 (p + 68) /\ svc h0 (p + 96) /\ svc h0 (p + 108) /\ svc h0 (p + 136) /\ untouched W p e /\ p + 144 <= e /\ e < WORD /\
   WADD p off = B /\ B + 1048576 < WORD /\ A0 Enil /\
   (!r z w nf vf. fine r h0 /\ r 31 = sp /\ r 30 = p + 28 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 ==>
     evs (tlog R W) A0 (stream_return p B E0 r) (Mach r z w (p + 140) h0 nf vf) (elog_of Quiet)));

theorem st_stop: !R W p e off B sp A0 E0 h0 a2 a3 r z c pc h t nf vf.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==> stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "stream_env R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_env_def]
  have sa "stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [stream_at_def, at_def]
  have st "stream_write p B E0 t r pc h \/ stream_exit p A0 E0 t r pc" { assumption }
  cases st
  { have x "stream_write p B E0 t r pc h" { assumption }; unfold_at x [stream_write_def]
    have pe "pc = p + 68" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "stream_exit p A0 E0 t r pc" { assumption }; unfold_at x [stream_exit_def]
    have pd "pc = p + 108 \/ pc = p + 96 \/ pc = p + 136" { assumption }
    cases pd
    { have pe "pc = p + 108" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 96" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 136" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem st_wait: !R W p B sp A0 E0 h0 s k z c pc h t nf vf.
  runs R W s (Mach k z c pc h nf vf) /\ (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\
  (stream_write p B E0 t k pc h \/ stream_exit p A0 E0 t k pc) ==> waits R W (stream_at p B sp A0 E0 W h0) s t
proof
  intro; unfold [waits_def]; exists "Mach k z c pc h nf vf"; split { assumption } { unfold [stream_at_def, at_def]; conjs >> assumption }
qed

theorem st_ok: !p B sp A0 E0 W h0 s t. stream_at p B sp A0 E0 W h0 s t ==> stream_told A0 E0 t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t. at s (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (stream_write p B E0 t k pc h \/ stream_exit p A0 E0 t k pc)) ==> stream_told A0 E0 t"
    { apply mach_induct; intro
      have sa "at (Mach x0 x1 x2 x3 x4 x5 x6) (\k z c pc h. (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ (stream_write p B E0 t k pc h \/ stream_exit p A0 E0 t k pc))" { assumption }
      unfold_at sa [at_def]
      have st "stream_write p B E0 t x0 x3 x4 \/ stream_exit p A0 E0 t x0 x3" { assumption }
      cases st
      { have x "stream_write p B E0 t x0 x3 x4" { assumption }; unfold_at x [stream_write_def]
        apply stream_open; apply stream_put "A0" "E0" "t" "t1" "x0 23" "\i. x4 (B + i)" "x0 22" >> { assumption | arith } }
      { have x "stream_exit p A0 E0 t x0 x3" { assumption }; unfold_at x [stream_exit_def]; assumption } }
  intro; apply all "s" "t"; have sa "stream_at p B sp A0 E0 W h0 s t" { assumption }; unfold_at sa [stream_at_def]; assumption
qed

theorem st_xfail: !p A0 E0 t (k:num -> num) pc. pc = p + 108 /\ k 8 = 93 /\ k 0 = 2 /\ stream_short E0 t ==> stream_exit p A0 E0 t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = 2" { assumption }
  unfold [stream_exit_def]; conjs
  { left; assumption }
  { assumption }
  { apply stream_open; apply stream_short_live; assumption }
  { intro; rewrite [e2]; unfold [stream_told_def]; right; left; exists "t"; split { simp } { right; assumption } }
qed

theorem st_written: !R W p e off B sp A0 E0 h0 r z c h t nf vf.
  installed (start_stream off) (within p e (fetch h0)) p /\ untouched W p e /\ p + 144 <= e /\ e < WORD /\ B + 1048576 < WORD ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 21 = 1048576 /\ r 24 = B /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\
  (?t1. E0 (elog_of t1) (r 22) (\i. h (B + i)) /\ puts t t1 (r 23 + r 0) (\i. h (B + i)) /\ flush_step t t1 (r 0)) ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach r z c (p + 72) h nf vf) t
proof
  intro
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ stream_after_write p B r kk pp"
    { apply stream_wrote_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have way "stream_after_write p B r kk pp" { assumption }
  unfold_last [stream_after_write_def]
  have sd "puts t t1 (r 23 + r 0) (\i. (h:num -> num) (B + i))" { assumption }
  have ee "(E0:elog -> num -> (num -> num) -> bool) (elog_of t1) (r 22) (\i. (h:num -> num) (B + i))" { assumption }
  apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 72) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith |
    { cases way
      { right; have e0 "kk 0 = 0" { assumption }; have eq "r 23 + r 0 = r 22" { assumption }
        have positive "positive_puts t t1" { apply flush_progress "t" "t1" "r 0" >> { assumption | arith } }
        unfold_at sd [eq]
        unfold [stream_exit_def]; conjs
        { right; left; assumption } { assumption }
        { apply stream_open; apply stream_put "A0" "E0" "t" "t1" "r 22" "\i. (h:num -> num) (B + i)" "r 22" >> { assumption | arith } }
        { intro; rewrite [e0]; apply stream_done "A0" "E0" "t" "t1" "\i. (h:num -> num) (B + i)" "r 22"
          >> { assumption | { intro; have ne "~(r 22 = 0)" { intro; arith }; absurd } } } }
      { left; have e23 "kk 23 = r 23 + r 0" { assumption }; have e22 "kk 22 = r 22" { assumption }
        have positive "positive_puts t t1" { apply flush_progress "t" "t1" "r 0" >> assumption }
        unfold [stream_write_def]; conjs >> { assumption | arith | { exists "t1"; rewrite [e23, e22]; conjs >> assumption } } }
      { right; have zero "r 0 = 0" { assumption }
        have last "flush_step t t1 (r 0)" { assumption }
        unfold_at last [zero]
        apply st_xfail >> { assumption | { unfold [stream_short_def]; exists "t1" "r 23 + r 0" "\i. (h:num -> num) (B + i)" "r 22"; conjs >> { assumption | arith } } } } } }
qed

theorem st_wrote_on: !R W p e off B sp A0 E0 h0 a2 a3 r z c h t nf vf.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 21 = 1048576 /\ r 24 = B /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\
  (?t1. E0 (elog_of t1) (r 22) (\i. h (B + i)) /\ puts t t1 (r 23 + r 0) (\i. h (B + i)) /\ flush_step t t1 (r 0)) ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach r z c (p + 72) h nf vf) t
proof
  intro
  have env "stream_env R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_env_def]
  apply st_written "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "r" "z" "c" "h" "t" "nf" "vf"
    >> { assumption | { exists "t1"; conjs >> assumption } }
qed

theorem st_xcode: !p A0 E0 t (k:num -> num) pc kr (y:num -> num).
  pc = p + 136 /\ k 8 = 93 /\ k 0 = exit_code kr /\ 1048576 < kr /\ E0 (elog_of t) kr y ==> stream_exit p A0 E0 t k pc
proof
  intro
  have e2 "(k:num -> num) 0 = exit_code kr" { assumption }
  unfold [stream_exit_def]; conjs
  { right; right; assumption }
  { assumption }
  { apply stream_open; unfold [stream_live_def]; right; exists "t" "0" "y" "kr"
    conjs >> { assumption | arith | apply puts_refl | { left; simp } } }
  { intro; rewrite [e2]; unfold [stream_told_def]; right; right; right; exists "t" "kr" "y"; conjs >> { assumption | simp } }
qed

theorem st_back: !R W p e off B sp A0 E0 h0 a2 a3 kk k2 z2 w2 g2 t1 nf2 vf2.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  kk 21 = 1048576 /\ kk 24 = B /\ kk 31 = sp /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h0 q) /\
  E0 (elog_of t1) (k2 0) (\i. g2 (B + i)) ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) t1
proof
  intro
  have env "stream_env R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_env_def]
  have fs "fine k2 g2" { assumption }
  unfold_at fs [fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ ((p3 = p + 136 /\ k3 8 = 93 /\ 1048576 < k2 0 /\ k3 0 = exit_code (k2 0)) \/ (p3 = p + 96 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 68 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B /\ k3 2 = k3 22))"
    { apply stream_back_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have way "(p3 = p + 136 /\ k3 8 = 93 /\ 1048576 < k2 0 /\ k3 0 = exit_code (k2 0)) \/ (p3 = p + 96 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 68 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B /\ k3 2 = k3 22)" { assumption }
  have ev "(E0:elog -> num -> (num -> num) -> bool) (elog_of t1) (k2 0) (\i. (g2:num -> num) (B + i))" { assumption }
  apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k2 z2 w2 (p + 28) g2 nf2 vf2" "k3" "z3" "c3" "p3" "g2" "t1" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; apply st_xcode "p" "A0" "E0" "t1" "k3" "p3" "k2 0" "\i. (g2:num -> num) (B + i)" >> { assumption | arith } }
      { right; have e0 "k3 0 = 0" { assumption }; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [stream_exit_def]; conjs
        { right; left; assumption } { assumption }
        { apply stream_open; apply stream_put "A0" "E0" "t1" "t1" "0" "\i. (g2:num -> num) (B + i)" "0" >> { assumption | arith | apply puts_refl | apply positive_puts_refl } }
        { intro; rewrite [e0]; apply stream_done "A0" "E0" "t1" "t1" "\i. (g2:num -> num) (B + i)" "0"
          >> { assumption | arith | apply puts_refl | apply positive_puts_refl | { intro; simp } } } }
      { left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [stream_write_def]; conjs >> { assumption | arith | { exists "t1"; rewrite [e23, e22]; conjs >> { assumption | apply puts_refl | apply positive_puts_refl } } } } } }
qed

theorem st_write_error: !R W p e off B sp A0 E0 h0 a2 a3 r z c h t nf vf.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ stream_short E0 t ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach r z c (p + 72) h nf vf) t
proof
  intro
  have env "stream_env R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 108 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply stream_bad2_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 72) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; apply st_xfail >> assumption } }
qed

theorem st_wstep: !R W p e off B sp A0 E0 h0 a2 a3 k z c pc h t s1 t1 nf vf.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ stream_write p B E0 t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (stream_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have wr "stream_write p B E0 t k pc h" { assumption }
  unfold_at wr [stream_write_def]
  have pe "pc = p + 68" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 72" { arith }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "puts (Put n (\i. (h:num -> num) (k 1 + i)) t) t1' (k 23 + n) (\i. (h:num -> num) (B + i))"
      { apply puts_put { assumption } { intro; simp []; have e "B + (k 23 + i) = B + k 23 + i" { arith }; rewrite [e] } }
    apply st_wrote_on "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> {
      { exists "t1'"; conjs
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 0 = n" { simp [update_at] }; rewrite [a]; apply flush_put; assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply st_write_error "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply stream_missing "E0" "t" "t1'" "k 23" "\i. (h:num -> num) (B + i)" "k 22" >> { assumption | arith } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem st_xstep: !R W p e off B sp A0 E0 h0 a2 a3 k z c pc h t s1 t1 nf vf.
  stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ stream_exit p A0 E0 t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (stream_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have ex "stream_exit p A0 E0 t k pc" { assumption }
  unfold_at ex [stream_exit_def]
  have pd "pc = p + 108 \/ pc = p + 96 \/ pc = p + 136" { assumption }
  have td "~closed t ==> stream_told A0 E0 (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; unfold [stream_exit_def]; conjs { assumption } { assumption } { apply td; assumption } { intro; have cl "closed (Exit (k 0) t)" { simp [closed_def] }; absurd } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem st_stop2: !R W p e off B sp A0 E0 h0 a2 a3. stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  !r z c pc h t nf vf. stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply st_stop "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem st_move: !R W p e off B sp A0 E0 h0 a2 a3. stream_env R W p e off B sp A0 E0 h0 a2 a3 ==>
  !s t s1 t1. stream_at p B sp A0 E0 W h0 s t /\ tnext s R W t s1 t1==> evi R W (stream_at p B sp A0 E0 W h0) (stream_told A0 E0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. stream_at p B sp A0 E0 W h0 s t ==> tnext s R W t s1 t1==> evi R W (stream_at p B sp A0 E0 W h0) (stream_told A0 E0) s1 t1"
    { apply mach_induct; intro
      have sa "stream_at p B sp A0 E0 W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply st_stop "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [stream_at_def, at_def]
      have st "stream_write p B E0 t x0 x3 x4 \/ stream_exit p A0 E0 t x0 x3" { assumption }
      cases st
      { unfold [evi_def]; left; apply st_wstep "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { unfold [evi_def]; left; apply st_xstep "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem evs_observed: !R W G (P:mach -> elog -> bool) h0 s t.
  evs (tlog R W) G P s (elog_of t) ==> fines s ==> (!q. ~W q ==> memory s q = h0 q) ==>
  evs (tlog R W) (\x. G x /\ evlog x)
    (\u x. (P u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)) s (elog_of t)
proof
  intro
  apply evs_bound "tlog R W" "G" "\u x. ((P:mach -> elog -> bool) u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)" "evlog" "evlog"
  { intro; assumption }
  { intro; split
    { have tl "tlog R W s' x s1 x1" { assumption }; unfold_at tl [tlog_def]; unfold [evlog_def]; exists "t1"; assumption }
    { intro; assumption } }
  { apply evs_inv "R" "W" "G" "P" "h0" "s" "t" >> assumption }
  { unfold [evlog_def]; exists "t"; simp }
qed

theorem stream_return_wait: !R W p e off B sp A E h0 a2 a3 kk u x.
  stream_env R W p e off B sp A E h0 a2 a3 ==> kk 21 = 1048576 ==> kk 24 = B ==> kk 31 = sp ==>
  (stream_return p B E kk u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q) ==>
  ?t. x = elog_of t /\ waits R W (stream_at p B sp A E W h0) u t
proof
  intro
  have ret "stream_return p B E kk u x" { assumption }
  unfold_at ret [stream_return_def]
  have pc "mpc u = p + 28" { assumption }
  have ab "abi (regs u) kk" { assumption }
  have fs "fines u" { assumption }
  have mk "!q. ~W q ==> memory u q = h0 q" { assumption }
  have ev "(E:elog -> num -> (num -> num) -> bool) x (regs u 0) (\i. memory u (B + i))" { assumption }
  have xe "x = elog_of t1" { assumption }
  use mach_cases "u"
  have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pe "x3 = p + 28" { unfold_at pc [ue, mpc_def]; assumption }
  unfold_at ab [ue, regs_def]
  unfold_at fs [ue, fines_def]
  unfold_at mk [ue, memory_def]
  unfold_at ev [ue, xe, regs_def, memory_def]
  exists "t1"; split { assumption }
  { rewrite [ue, pe]; apply st_back "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3" "kk" "x0" "x1" "x2" "x4" "t1" "x5" "x6" >> assumption }
qed

theorem stream_traces: !R W p e off B sp A E h0 a2 a3 r z c nf vf.
  stream_env R W p e off B sp A E h0 a2 a3 /\ fine r h0 /\ r 31 = sp /\ r 2 = a2 /\ r 3 = a3 ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A E t2
proof
  intro
  have env "stream_env R W p e off B sp A E h0 a2 a3" { assumption }
  have facts "stream_env R W p e off B sp A E h0 a2 a3" { assumption }
  unfold_at facts [stream_env_def]
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  obtain "?kk zz cc nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 140) h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 30 = p + 28 /\ kk 0 = B /\ kk 1 = 1048576 /\ kk 24 = B /\ kk 21 = 1048576 /\ kk 2 = r 2 /\ kk 3 = r 3"
    { apply stream_first_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 140) h0 nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
  have gt "stream_told A E Quiet" { apply stream_open; unfold [stream_live_def]; left; rewrite [elog_of_def]; assumption }
  have kkf "fine kk h0" { unfold [fine_def]; split >> assumption }
  have ksp "kk 31 = sp" { arith }
  have main "!a z1 c1 nf1 vf1. fine a h0 /\ a 31 = sp /\ a 30 = p + 28 /\ a 0 = B /\ a 1 = 1048576 /\ a 2 = a2 /\ a 3 = a3 ==> evs (tlog R W) A (stream_return p B E a) (Mach a z1 c1 (p + 140) h0 nf1 vf1) (elog_of Quiet)" { assumption }
  have go "evs (tlog R W) A (stream_return p B E kk) (Mach kk zz cc (p + 140) h0 nff vff) (elog_of Quiet)"
    { apply main >> { assumption | arith } }
  have ret "evs (tlog R W) (\x. A x /\ evlog x) (\u x. (stream_return p B E kk u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)) (Mach kk zz cc (p + 140) h0 nff vff) (elog_of Quiet)"
    { apply evs_observed "R" "W" "A" "stream_return p B E kk" "h0" "Mach kk zz cc (p + 140) h0 nff vff" "Quiet" >> { assumption | { rewrite [fines_def]; assumption } | { intro; simp [memory_def] } } }
  obtain "?k1. ends (tlog R W) (\x. ?t1. x = elog_of t1 /\ stream_told A E t1) k1 (\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet) (Mach r z c p h0 nf vf) (elog_of Quiet)"
    { apply runs_tlog "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 140) h0 nff vff" >> { assumption | { exists "Quiet"; split { simp } { assumption } } } }
  have enter "evs (tlog R W) (\x. ?t1. x = elog_of t1 /\ stream_told A E t1) (\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet) (Mach r z c p h0 nf vf) (elog_of Quiet)"
    { apply ends_evs "tlog R W" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet" "k1"; assumption }
  have k "!s t s1 t1. treaches R W s t s1 t1 ==> evi R W (stream_at p B sp A E W h0) (stream_told A E) s t ==> stream_told A E t1"
  { apply evi_traces "R" "W" "stream_at p B sp A E W h0" "stream_told A E"
  { apply st_stop2 "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3"; assumption }
  { apply st_move "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3"; assumption }
  { intro; apply st_ok "p" "B" "sp" "A" "E" "W" "h0" "s" "t"; assumption } }
  apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2"
  { assumption }
  { unfold [evi_def]; right; exists "\x. ?t1. x = elog_of t1 /\ stream_told A E t1"
    split { intro; exists "t1"; split { simp } { assumption } }
    { apply evs_seq "tlog R W" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet"
      { assumption }
      { intro_as "s1" "e1"; intro
        have q1 "s1 = Mach kk zz cc (p + 140) h0 nff vff" { assumption }
        have q2 "e1 = elog_of Quiet" { assumption }
        rewrite [q1, q2]
        apply evs_weak "tlog R W" "\x. A x /\ evlog x" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. (stream_return p B E kk u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)"
        { intro; have el "evlog t" { assumption }; unfold_at el [evlog_def]
          have te "t = elog_of t0" { assumption }; exists "t0"; split { assumption }
          { apply stream_open; unfold [stream_live_def]; left; have at0 "(A:elog -> bool) t" { assumption }; unfold_at at0 [te]; assumption } }
        { intro; apply stream_return_wait "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3" "kk" >> { assumption | { conjs >> { assumption | { exists "t1"; assumption } } } } }
        { assumption } } } }
qed

theorem stream_link: !R W p e off B sp n M Ag Z A E h0 a2 a3 (G:num -> bool).
  installed (start_stream off) (within p e (fetch h0)) p /\
  svc h0 (p + 68) /\ svc h0 (p + 96) /\ svc h0 (p + 108) /\ svc h0 (p + 136) /\ untouched W p e /\
  p + 144 <= e /\ e < WORD /\ WADD p off = B /\ B + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  (!q. G q ==> R q /\ ~(sp <= q + n /\ q < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  meets2 tlog (sys_conv p e h0) n M Ag Z (p + 140) /\
  A Enil /\
  (!r x. r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ Ag r h0 Enil x ==> A x) /\
  (!U V r. fine r h0 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (!i. i < 1048576 ==> U (B + i) /\ V (B + i)) /\ (!q. G q ==> U q) ==>
     Z U V r h0 Enil (\v h1 x. E x v (\i. h1 (B + i)))) ==>
  stream_env R W p e off B sp A E h0 a2 a3
proof
  intro
  have buf "!i. i < 1048576 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have gh "!q. G q ==> R q /\ ~(sp <= q + n /\ q < sp)" { assumption }
  have hz "!U V r. fine r h0 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (!i. i < 1048576 ==> U (B + i) /\ V (B + i)) /\ (!q. G q ==> U q) ==> Z U V r h0 Enil (\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i)))" { assumption }
  have ok "!r x. r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h0 Enil x ==> A x" { assumption }
  unfold [stream_env_def]; conjs >> { assumption | {
    intro
    have r31 "r 31 = sp" { assumption }
    have r30 "r 30 = p + 28" { assumption }
    have en "evs (tlog R W) (Ag (c_args (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) (c_mem (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) Enil) (\u t1. c_leave (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) u /\ (\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i))) (c_result (sys_conv p e h0) u) (c_mem (sys_conv p e h0) u) t1 /\ (!p1. ~c_own (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) n p1 /\ ~M (c_args (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) p1 ==> c_mem (sys_conv p e h0) u p1 = c_mem (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) p1)) (Mach r z w (p + 140) h0 nf vf) Enil"
      { apply meets2_at "tlog" "sys_conv p e h0" "n" "M" "Ag" "Z" "p + 140" "R" "W" "Mach r z w (p + 140) h0 nf vf" "Enil" "\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i))"
        { assumption }
        { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; simp } } }
        { unfold [sys_conv_parts]; rewrite [regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs >> assumption } { assumption } }
        { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; apply hz >> { assumption | { intro; rewrite [r31]; use buf "i"; conjs >> assumption } | { intro; rewrite [r31]; use gh "q"; conjs >> assumption } } } }
    unfold_at en [sys_conv_parts, regs_def, memory_def, r30, r31]
    rewrite [elog_of_def]
    apply evs_weak "tlog R W" "Ag r h0 Enil" "A" "\u x. (mpc u = p + 28 /\ abi (regs u) r) /\ (E:elog -> num -> (num -> num) -> bool) x (regs u 0) (\i. memory u (B + i)) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h0 p1)"
    { intro; apply ok "r" >> assumption }
    { intro; unfold [stream_return_def]; conjs >> assumption }
    { assumption } } }
qed

theorem tnext_size: !s R W t s1 t1. tnext s R W t s1 t1 ==> esize (elog_of t) <= esize (elog_of t1)
proof
  intro
  have g "elog_of t1 = elog_of t \/ ?k m (c:num -> num). elog_of t1 = Ev k m c (elog_of t)" { apply tnext_grow "s" "R" "W" "t" "s1" "t1"; assumption }
  cases g
  { have e "elog_of t1 = elog_of t" { assumption }; rewrite [e]; arith }
  { have e "elog_of t1 = Ev k m c (elog_of t)" { assumption }; rewrite [e, esize_def]; arith }
qed

theorem tnext_spent: !s R W t s1 t1 b. tnext s R W t s1 t1 ==> espent b (elog_of t) ==> espent b (elog_of t1)
proof
  intro
  have sz "esize (elog_of t) <= esize (elog_of t1)" { apply tnext_size "s" "R" "W" "t" "s1" "t1"; assumption }
  have a "espent b (elog_of t)" { assumption }; unfold_at a [espent_def]; unfold [espent_def]; arith
qed

theorem treaches_spent: !R W b s t s2 t2. treaches R W s t s2 t2 ==> espent b (elog_of t) ==> espent b (elog_of t2)
proof
  intro1; intro1; intro1
  apply treaches_keeps "R" "W" "\(s:mach) t. espent b (elog_of t)"
  intro; apply tnext_spent "s" "R" "W" "t" "s1" >> assumption
qed

define evix R W (At:mach -> trace -> bool) (Ok:trace -> bool) (b:num) s t =
  (espent b (elog_of t) \/ waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ Ok t1) /\ evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s (elog_of t)));

theorem evi_evix: !R W (At:mach -> trace -> bool) (Ok:trace -> bool) b s t. evi R W At Ok s t ==> evix R W At Ok b s t
proof
  intro
  have ev "evi R W At Ok s t" { assumption }
  unfold_at ev [evi_def]
  have dj "waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1) /\ evs (tlog R W) G (\u x. ?t1. x = elog_of t1 /\ waits R W At u t1) s (elog_of t))" { assumption }
  cases dj
  { unfold [evix_def]; right; left; assumption }
  { unfold [evix_def]; right; right; exists "G"; split { assumption } { apply evs_evx; assumption } }
qed

theorem evix_step: !R W (At:mach -> trace -> bool) (Ok:trace -> bool) b.
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1) ==>
  !s t s1 t1. evix R W At Ok b s t /\ tnext s R W t s1 t1 ==> evix R W At Ok b s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have stop "!r z c p h t nf vf. (At:mach -> trace -> bool) (Mach r z c p h nf vf) t ==> svc h p" { assumption }
  have move "!s t s1 t1. (At:mach -> trace -> bool) s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1" { assumption }
  have tn "tnext s R W t s1 t1" { assumption }
  have sp "espent b (elog_of t) ==> evix R W At Ok b s1 t1"
    { intro; unfold [evix_def]; left; apply tnext_spent "s" "R" "W" "t" "s1" "t1" >> assumption }
  have wk "waits R W At s t ==> evix R W At Ok b s1 t1"
    { intro
      have bb "(At:mach -> trace -> bool) s t \/ waits R W At s1 t1" { apply waits_step "R" "W" "At" >> { assumption | { split >> assumption } } }
      cases bb { apply evi_evix; apply move "s" "t" "s1" "t1" >> assumption } { unfold [evix_def]; right; left; assumption } }
  have ev "evix R W At Ok b s t" { assumption }
  unfold_at ev [evix_def]
  have dj "espent b (elog_of t) \/ waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1) /\ evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s (elog_of t))" { assumption }
  cases dj
  { apply sp; assumption }
  { apply wk; assumption }
  { have en "evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s (elog_of t)" { assumption }
    have cs "(espent b (elog_of t) \/ (?t1. elog_of t = elog_of t1 /\ waits R W At s t1)) \/ (G (elog_of t) /\ canstep (tlog R W) s (elog_of t) /\ (!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s2 t2))"
      { apply evs_cases "tlog R W" "G" "\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)" "s" "elog_of t"; assumption }
    cases cs
    { apply sp; assumption }
    { have te "t = t1'" { apply elog_of_inj; assumption }
      apply wk; rewrite [te]; assumption }
    { have nx "!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s2 t2" { assumption }
      unfold [evix_def]; right; right; exists "G"; split { assumption } { apply nx; apply tlog_tnext; assumption } } }
qed

theorem evix_ok: !R W (At:mach -> trace -> bool) (Ok:trace -> bool) b s t. (!s t. At s t ==> Ok t) ==> evix R W At Ok b s t ==> ~espent b (elog_of t) ==> Ok t
proof
  intro
  have at "!s t. (At:mach -> trace -> bool) s t ==> (Ok:trace -> bool) t" { assumption }
  have ns "~espent b (elog_of t)" { assumption }
  have ev "evix R W At Ok b s t" { assumption }
  unfold_at ev [evix_def]
  have dj "espent b (elog_of t) \/ waits R W At s t \/ (?G. (!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1) /\ evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s (elog_of t))" { assumption }
  cases dj
  { absurd }
  { have w "waits R W At s t" { assumption }; unfold_at w [waits_def]; apply at "u"; assumption }
  { have gg "!x. G x ==> ?t1. x = elog_of t1 /\ (Ok:trace -> bool) t1" { assumption }
    have cs "(espent b (elog_of t) \/ (?t1. elog_of t = elog_of t1 /\ waits R W At s t1)) \/ (G (elog_of t) /\ canstep (tlog R W) s (elog_of t) /\ (!s2 t2. tlog R W s (elog_of t) s2 t2 ==> evs (tlog R W) G (\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)) s2 t2))"
      { apply evs_cases "tlog R W" "G" "\u x. espent b x \/ (?t1. x = elog_of t1 /\ waits R W At u t1)" "s" "elog_of t"; assumption }
    cases cs
    { absurd }
    { have te "t = t1" { apply elog_of_inj; assumption }
      have w "waits R W At s t1" { assumption }; unfold_at w [waits_def]; rewrite [te]; apply at "u"; assumption }
    { obtain "?t1. elog_of t = elog_of t1 /\ (Ok:trace -> bool) t1" { apply gg; assumption }
      have te "t = t1" { apply elog_of_inj; assumption }
      rewrite [te]; assumption } }
qed

theorem evix_traces: !R W (At:mach -> trace -> bool) (Ok:trace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ tnext s R W t s1 t1 ==> evi R W At Ok s1 t1) ==>
  (!s t. At s t ==> Ok t) ==>
  !s t s2 t2. treaches R W s t s2 t2 ==> (!b. evix R W At Ok b s t) ==> Ok t2
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
  have al "!b. evix R W At Ok b s t" { assumption }
  have m "!a x a1 x1. evix R W At Ok (esize (elog_of t2) + 1) a x /\ tnext a R W x a1 x1 ==> evix R W At Ok (esize (elog_of t2) + 1) a1 x1" { apply evix_step "R" "W" "At" "Ok" "esize (elog_of t2) + 1" >> assumption }
  have k "!a x a2 x2. treaches R W a x a2 x2 ==> evix R W At Ok (esize (elog_of t2) + 1) a x ==> evix R W At Ok (esize (elog_of t2) + 1) a2 x2"
    { apply treaches_keeps "R" "W" "evix R W At Ok (esize (elog_of t2) + 1)"; intro; apply m "s'" "t'" "s1" "t1" >> assumption }
  have e "evix R W At Ok (esize (elog_of t2) + 1) s2 t2" { apply k "s" "t" >> { assumption | apply al } }
  apply evix_ok "R" "W" "At" "Ok" "esize (elog_of t2) + 1" "s2" "t2" >> { assumption | { intro; have a "espent (esize (elog_of t2) + 1) (elog_of t2)" { assumption }; unfold_at a [espent_def]; arith } }
qed

define stream_envx (R:num -> bool) W p e off B sp (A0:elog -> bool) (E0:elog -> num -> (num -> num) -> bool) (h0:num -> num) (a2:num) (a3:num) =
  (installed (start_stream off) (within p e (fetch h0)) p /\
   svc h0 (p + 68) /\ svc h0 (p + 96) /\ svc h0 (p + 108) /\ svc h0 (p + 136) /\ untouched W p e /\ p + 144 <= e /\ e < WORD /\
   WADD p off = B /\ B + 1048576 < WORD /\ A0 Enil /\
   (!r z w nf vf. fine r h0 /\ r 31 = sp /\ r 30 = p + 28 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 ==>
     !b. evs (tlog R W) A0 (\u x. espent b x \/ stream_return p B E0 r u x) (Mach r z w (p + 140) h0 nf vf) (elog_of Quiet)));

theorem st_stopx: !R W p e off B sp A0 E0 h0 a2 a3 r z c pc h t nf vf.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==> stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro
  have env "stream_envx R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_envx_def]
  have sa "stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at sa [stream_at_def, at_def]
  have st "stream_write p B E0 t r pc h \/ stream_exit p A0 E0 t r pc" { assumption }
  cases st
  { have x "stream_write p B E0 t r pc h" { assumption }; unfold_at x [stream_write_def]
    have pe "pc = p + 68" { assumption }
    rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
  { have x "stream_exit p A0 E0 t r pc" { assumption }; unfold_at x [stream_exit_def]
    have pd "pc = p + 108 \/ pc = p + 96 \/ pc = p + 136" { assumption }
    cases pd
    { have pe "pc = p + 108" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 96" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } }
    { have pe "pc = p + 136" { assumption }; rewrite [pe]; apply svc_kept "W" "p" "e" "h0" >> { assumption | arith } } }
qed

theorem st_wrote_onx: !R W p e off B sp A0 E0 h0 a2 a3 r z c h t nf vf.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\
  r 21 = 1048576 /\ r 24 = B /\ r 23 < r 22 /\ r 22 <= 1048576 /\ r 2 + r 23 = r 22 /\ r 0 <= r 2 /\
  (?t1. E0 (elog_of t1) (r 22) (\i. h (B + i)) /\ puts t t1 (r 23 + r 0) (\i. h (B + i)) /\ flush_step t t1 (r 0)) ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach r z c (p + 72) h nf vf) t
proof
  intro
  have env "stream_envx R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_envx_def]
  apply st_written "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "r" "z" "c" "h" "t" "nf" "vf"
    >> { assumption | { exists "t1"; conjs >> assumption } }
qed

theorem st_backx: !R W p e off B sp A0 E0 h0 a2 a3 kk k2 z2 w2 g2 t1 nf2 vf2.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  kk 21 = 1048576 /\ kk 24 = B /\ kk 31 = sp /\ abi k2 kk /\ fine k2 g2 /\ (!q. ~W q ==> g2 q = h0 q) /\
  E0 (elog_of t1) (k2 0) (\i. g2 (B + i)) ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) t1
proof
  intro
  have env "stream_envx R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_envx_def]
  have fs "fine k2 g2" { assumption }
  unfold_at fs [fine_def]
  have ab "abi k2 kk" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k2 y = kk y" { assumption }
  have a21 "k2 21 = kk 21" { apply keep; left; split >> arith }
  have a24 "k2 24 = kk 24" { apply keep; left; split >> arith }
  have a31 "k2 31 = kk 31" { apply keep; left; split >> arith }
  have same2 "!q. ~W q ==> (g2:num -> num) q = h0 q" { assumption }
  obtain "?k3 z3 c3 p3 nf3 vf3. reaches (within p e (fetch h0)) R W (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3) /\ (!y. k3 y < WORD) /\ k3 31 = k2 31 /\ ((p3 = p + 136 /\ k3 8 = 93 /\ 1048576 < k2 0 /\ k3 0 = exit_code (k2 0)) \/ (p3 = p + 96 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 68 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B /\ k3 2 = k3 22))"
    { apply stream_back_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "k2" "z2" "w2" "g2" "nf2" "vf2" >> { assumption | arith } }
  have ru3 "runs R W (Mach k2 z2 w2 (p + 28) g2 nf2 vf2) (Mach k3 z3 c3 p3 g2 nf3 vf3)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same2; assumption } }
  have way "(p3 = p + 136 /\ k3 8 = 93 /\ 1048576 < k2 0 /\ k3 0 = exit_code (k2 0)) \/ (p3 = p + 96 /\ k3 8 = 93 /\ k3 0 = 0 /\ k2 0 = 0) \/ (p3 = p + 68 /\ k3 8 = 64 /\ k3 0 = 1 /\ k3 21 = 1048576 /\ k3 24 = B /\ k3 22 = k2 0 /\ k3 23 = 0 /\ 0 < k3 22 /\ k3 22 <= 1048576 /\ k3 1 = B /\ k3 2 = k3 22)" { assumption }
  have ev "(E0:elog -> num -> (num -> num) -> bool) (elog_of t1) (k2 0) (\i. (g2:num -> num) (B + i))" { assumption }
  apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k2 z2 w2 (p + 28) g2 nf2 vf2" "k3" "z3" "c3" "p3" "g2" "t1" "nf3" "vf3" >> { assumption | arith |
    { cases way
      { right; apply st_xcode "p" "A0" "E0" "t1" "k3" "p3" "k2 0" "\i. (g2:num -> num) (B + i)" >> { assumption | arith } }
      { right; have e0 "k3 0 = 0" { assumption }; have r0 "k2 0 = 0" { assumption }
        unfold_at ev [r0]
        unfold [stream_exit_def]; conjs
        { right; left; assumption } { assumption }
        { apply stream_open; apply stream_put "A0" "E0" "t1" "t1" "0" "\i. (g2:num -> num) (B + i)" "0" >> { assumption | arith | apply puts_refl | apply positive_puts_refl } }
        { intro; rewrite [e0]; apply stream_done "A0" "E0" "t1" "t1" "\i. (g2:num -> num) (B + i)" "0"
          >> { assumption | arith | apply puts_refl | apply positive_puts_refl | { intro; simp } } } }
      { left; have e23 "k3 23 = 0" { assumption }; have e22 "k3 22 = k2 0" { assumption }
        unfold [stream_write_def]; conjs >> { assumption | arith | { exists "t1"; rewrite [e23, e22]; conjs >> { assumption | apply puts_refl | apply positive_puts_refl } } } } } }
qed

theorem st_write_errorx: !R W p e off B sp A0 E0 h0 a2 a3 r z c h t nf vf.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. r y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 2 < r 0 /\ stream_short E0 t ==>
  waits R W (stream_at p B sp A0 E0 W h0) (Mach r z c (p + 72) h nf vf) t
proof
  intro
  have env "stream_envx R W p e off B sp A0 E0 h0 a2 a3" { assumption }
  unfold_at env [stream_envx_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 108 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply stream_bad2_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 72) h nf vf) (Mach kk zz cc pp h nff vff)" { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach r z c (p + 72) h nf vf" "kk" "zz" "cc" "pp" "h" "t" "nff" "vff" >> { assumption | arith | { right; apply st_xfail >> assumption } }
qed

theorem st_wstepx: !R W p e off B sp A0 E0 h0 a2 a3 k z c pc h t s1 t1 nf vf.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ stream_write p B E0 t k pc h /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (stream_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have wr "stream_write p B E0 t k pc h" { assumption }
  unfold_at wr [stream_write_def]
  have pe "pc = p + 68" { assumption }
  have big "1048576 + 4095 < WORD" { arith [WORD_def] }
  have p4 "pc + 4 = p + 72" { arith }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have s1e "s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = Put n (\i. (h:num -> num) (k 1 + i)) t" { assumption }
    rewrite [s1e, t1e, p4]
    have sp2 "puts (Put n (\i. (h:num -> num) (k 1 + i)) t) t1' (k 23 + n) (\i. (h:num -> num) (B + i))"
      { apply puts_put { assumption } { intro; simp []; have e "B + (k 23 + i) = B + k 23 + i" { arith }; rewrite [e] } }
    apply st_wrote_onx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "UPDATE k 0 n" "z" "c" "h" "Put n (\i. (h:num -> num) (k 1 + i)) t" "nf" "vf" >> {
      { exists "t1'"; conjs
        { have a "UPDATE k 0 n 22 = k 22" { simp [update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 23 + UPDATE k 0 n 0 = k 23 + n" { simp [update_at, update_same] }; rewrite [a]; assumption }
        { have a "UPDATE k 0 n 0 = n" { simp [update_at] }; rewrite [a]; apply flush_put; assumption } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have s1e "s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf" { assumption }
    have t1e "t1 = t" { assumption }
    rewrite [s1e, t1e, p4]
    apply st_write_errorx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "UPDATE k 0 v" "z" "c" "h" "t" "nf" "vf" >> { { apply stream_missing "E0" "t" "t1'" "k 23" "\i. (h:num -> num) (B + i)" "k 22" >> { assumption | arith } } | { assumption | arith | { apply upd_small { arith } { assumption } } | { simp [update_at, update_same] } | { simp [update_at, update_same]; assumption } | { simp [update_at, update_same]; arith } } } }
  { have x "k 8 = 93" { assumption }; have ne "~(k 8 = 93)" { intro; arith }; absurd }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem st_xstepx: !R W p e off B sp A0 E0 h0 a2 a3 k z c pc h t s1 t1 nf vf.
  stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  (!y. k y < WORD) /\ (!q. h q < 256) /\ (!q. ~W q ==> h q = h0 q) /\ k 31 = sp /\ stream_exit p A0 E0 t k pc /\ svc h pc /\
  tnext (Mach k z c pc h nf vf) R W t s1 t1 ==> waits R W (stream_at p B sp A0 E0 W h0) s1 t1
proof
  intro
  have ex "stream_exit p A0 E0 t k pc" { assumption }
  unfold_at ex [stream_exit_def]
  have pd "pc = p + 108 \/ pc = p + 96 \/ pc = p + 136" { assumption }
  have td "~closed t ==> stream_told A0 E0 (Exit (k 0) t)" { assumption }
  have tn "tnext (Mach k z c pc h nf vf) R W t s1 t1" { assumption }
  unfold_at tn [tnext_def]
  have way "(~svc h pc /\ s1 = go (fetch h pc) R W k z c pc h nf vf /\ t1 = t) \/ (svc h pc /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) (\q. if k 1 <= q /\ q < k 1 + n then b (DIFF q (k 1)) else h q) nf vf /\ t1 = Got n b t)) \/ (svc h pc /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (pc + 4) h nf vf /\ t1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h pc /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (pc + 4) h nf vf /\ t1 = t)) \/ (svc h pc /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c pc h nf vf /\ t1 = Exit (k 0) t) \/ (svc h pc /\ sysrun (k 8) k h R W z c pc nf vf t s1 t1)" { assumption }
  cases way
  { absurd }
  { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd }
  { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd }
  { have d "k 8 = 63 \/ k 8 = 64" { assumption }; cases d { have x "k 8 = 63" { assumption }; have ne "~(k 8 = 63)" { intro; arith }; absurd } { have x "k 8 = 64" { assumption }; have ne "~(k 8 = 64)" { intro; arith }; absurd } }
  { have s1e "s1 = Mach k z c pc h nf vf" { assumption }
    have t1e "t1 = Exit (k 0) t" { assumption }
    have nc "~closed t" { assumption }
    rewrite [s1e, t1e]
    apply st_wait "R" "W" "p" "B" "sp" "A0" "E0" "h0" "Mach k z c pc h nf vf" "k" "z" "c" "pc" "h" "Exit (k 0) t" "nf" "vf" >> { assumption | { apply runs_rule1 } |
      { right; unfold [stream_exit_def]; conjs { assumption } { assumption } { apply td; assumption } { intro; have cl "closed (Exit (k 0) t)" { simp [closed_def] }; absurd } } } }
  { have so "sysrun (k 8) k h R W z c pc nf vf t s1 t1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "pc" "nf" "vf" "t" "s1" "t1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } }
qed

theorem st_stop2x: !R W p e off B sp A0 E0 h0 a2 a3. stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  !r z c pc h t nf vf. stream_at p B sp A0 E0 W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; apply st_stopx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "r" "z" "c" "pc" "h" "t" "nf" "vf" >> assumption
qed

theorem st_movex: !R W p e off B sp A0 E0 h0 a2 a3. stream_envx R W p e off B sp A0 E0 h0 a2 a3 ==>
  !s t s1 t1. stream_at p B sp A0 E0 W h0 s t /\ tnext s R W t s1 t1==> evi R W (stream_at p B sp A0 E0 W h0) (stream_told A0 E0) s1 t1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have all "!s t s1 t1. stream_at p B sp A0 E0 W h0 s t ==> tnext s R W t s1 t1==> evi R W (stream_at p B sp A0 E0 W h0) (stream_told A0 E0) s1 t1"
    { apply mach_induct; intro
      have sa "stream_at p B sp A0 E0 W h0 (Mach x0 x1 x2 x3 x4 x5 x6) t" { assumption }
      have sv "svc x4 x3" { apply st_stopx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" >> assumption }
      unfold_at sa [stream_at_def, at_def]
      have st "stream_write p B E0 t x0 x3 x4 \/ stream_exit p A0 E0 t x0 x3" { assumption }
      cases st
      { unfold [evi_def]; left; apply st_wstepx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption }
      { unfold [evi_def]; left; apply st_xstepx "R" "W" "p" "e" "off" "B" "sp" "A0" "E0" "h0" "a2" "a3" "x0" "x1" "x2" "x3" "x4" "t" "s1" "t1" "x5" "x6" >> assumption } }
  intro; apply all "s" "t" "s1" "t1" >> assumption
qed

theorem stream_return_waitx: !R W p e off B sp A E h0 a2 a3 kk u x.
  stream_envx R W p e off B sp A E h0 a2 a3 ==> kk 21 = 1048576 ==> kk 24 = B ==> kk 31 = sp ==>
  (stream_return p B E kk u x /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q) ==>
  ?t. x = elog_of t /\ waits R W (stream_at p B sp A E W h0) u t
proof
  intro
  have ret "stream_return p B E kk u x" { assumption }
  unfold_at ret [stream_return_def]
  have pc "mpc u = p + 28" { assumption }
  have ab "abi (regs u) kk" { assumption }
  have fs "fines u" { assumption }
  have mk "!q. ~W q ==> memory u q = h0 q" { assumption }
  have ev "(E:elog -> num -> (num -> num) -> bool) x (regs u 0) (\i. memory u (B + i))" { assumption }
  have xe "x = elog_of t1" { assumption }
  use mach_cases "u"
  have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pe "x3 = p + 28" { unfold_at pc [ue, mpc_def]; assumption }
  unfold_at ab [ue, regs_def]
  unfold_at fs [ue, fines_def]
  unfold_at mk [ue, memory_def]
  unfold_at ev [ue, xe, regs_def, memory_def]
  exists "t1"; split { assumption }
  { rewrite [ue, pe]; apply st_backx "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3" "kk" "x0" "x1" "x2" "x4" "t1" "x5" "x6" >> assumption }
qed

theorem stream_tracesx: !R W p e off B sp A E h0 a2 a3 r z c nf vf.
  stream_envx R W p e off B sp A E h0 a2 a3 /\ fine r h0 /\ r 31 = sp /\ r 2 = a2 /\ r 3 = a3 ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told A E t2
proof
  intro
  have env "stream_envx R W p e off B sp A E h0 a2 a3" { assumption }
  have facts "stream_envx R W p e off B sp A E h0 a2 a3" { assumption }
  unfold_at facts [stream_envx_def]
  have fn "fine r h0" { assumption }
  unfold_at fn [fine_def]
  obtain "?kk zz cc nff vff. reaches (within p e (fetch h0)) R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 140) h0 nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ kk 30 = p + 28 /\ kk 0 = B /\ kk 1 = 1048576 /\ kk 24 = B /\ kk 21 = 1048576 /\ kk 2 = r 2 /\ kk 3 = r 3"
    { apply stream_first_x "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h0" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c p h0 nf vf) (Mach kk zz cc (p + 140) h0 nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def] } }
  have gt "stream_told A E Quiet" { apply stream_open; unfold [stream_live_def]; left; rewrite [elog_of_def]; assumption }
  have kkf "fine kk h0" { unfold [fine_def]; split >> assumption }
  have ksp "kk 31 = sp" { arith }
  have main "!a z1 c1 nf1 vf1. fine a h0 /\ a 31 = sp /\ a 30 = p + 28 /\ a 0 = B /\ a 1 = 1048576 /\ a 2 = a2 /\ a 3 = a3 ==> !b. evs (tlog R W) A (\u x. espent b x \/ stream_return p B E a u x) (Mach a z1 c1 (p + 140) h0 nf1 vf1) (elog_of Quiet)" { assumption }
  have go "!b. evs (tlog R W) A (\u x. espent b x \/ stream_return p B E kk u x) (Mach kk zz cc (p + 140) h0 nff vff) (elog_of Quiet)"
    { apply main >> { assumption | arith } }
  have ret "!b. evs (tlog R W) (\x. A x /\ evlog x) (\u x. ((espent b x \/ stream_return p B E kk u x) /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)) (Mach kk zz cc (p + 140) h0 nff vff) (elog_of Quiet)"
    { intro; apply evs_observed "R" "W" "A" "\u x. espent b x \/ stream_return p B E kk u x" "h0" "Mach kk zz cc (p + 140) h0 nff vff" "Quiet" >> { apply go | { rewrite [fines_def]; assumption } | { intro; simp [memory_def] } } }
  obtain "?k1. ends (tlog R W) (\x. ?t1. x = elog_of t1 /\ stream_told A E t1) k1 (\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet) (Mach r z c p h0 nf vf) (elog_of Quiet)"
    { apply runs_tlog "R" "W" "Mach r z c p h0 nf vf" "Mach kk zz cc (p + 140) h0 nff vff" >> { assumption | { exists "Quiet"; split { simp } { assumption } } } }
  have enter "evs (tlog R W) (\x. ?t1. x = elog_of t1 /\ stream_told A E t1) (\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet) (Mach r z c p h0 nf vf) (elog_of Quiet)"
    { apply ends_evs "tlog R W" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet" "k1"; assumption }
  have k "!s t s1 t1. treaches R W s t s1 t1 ==> (!b. evix R W (stream_at p B sp A E W h0) (stream_told A E) b s t) ==> stream_told A E t1"
  { apply evix_traces "R" "W" "stream_at p B sp A E W h0" "stream_told A E"
  { apply st_stop2x "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3"; assumption }
  { apply st_movex "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3"; assumption }
  { intro; apply st_ok "p" "B" "sp" "A" "E" "W" "h0" "s" "t"; assumption } }
  apply k "Mach r z c p h0 nf vf" "Quiet" "s2" "t2"
  { assumption }
  { intro; unfold [evix_def]; right; right; exists "\x. ?t1. x = elog_of t1 /\ stream_told A E t1"
    split { intro; exists "t1"; split { simp } { assumption } }
    { apply evs_seq "tlog R W" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. u = Mach kk zz cc (p + 140) h0 nff vff /\ x = elog_of Quiet"
      { assumption }
      { intro_as "s1" "e1"; intro
        have q1 "s1 = Mach kk zz cc (p + 140) h0 nff vff" { assumption }
        have q2 "e1 = elog_of Quiet" { assumption }
        rewrite [q1, q2]
        apply evs_weak "tlog R W" "\x. A x /\ evlog x" "\x. ?t1. x = elog_of t1 /\ stream_told A E t1" "\u x. ((espent b x \/ stream_return p B E kk u x) /\ ?t1. x = elog_of t1) /\ fines u /\ (!q. ~W q ==> memory u q = h0 q)"
        { intro; have el "evlog t" { assumption }; unfold_at el [evlog_def]
          have te "t = elog_of t0" { assumption }; exists "t0"; split { assumption }
          { apply stream_open; unfold [stream_live_def]; left; have at0 "(A:elog -> bool) t" { assumption }; unfold_at at0 [te]; assumption } }
        { intro; have d "espent b t \/ stream_return p B E kk s t" { assumption }; cases d { left; assumption } { right; apply stream_return_waitx "R" "W" "p" "e" "off" "B" "sp" "A" "E" "h0" "a2" "a3" "kk" >> { assumption | { conjs >> { assumption | { exists "t1"; assumption } } } } } }
        { apply ret } } } }
qed

theorem stream_linkx: !R W p e off B sp n M Ag Z A E h0 a2 a3 (G:num -> bool).
  installed (start_stream off) (within p e (fetch h0)) p /\
  svc h0 (p + 68) /\ svc h0 (p + 96) /\ svc h0 (p + 108) /\ svc h0 (p + 136) /\ untouched W p e /\
  p + 144 <= e /\ e < WORD /\ WADD p off = B /\ B + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)) /\
  (!q. G q ==> R q /\ ~(sp <= q + n /\ q < sp)) /\
  MOD sp 16 = 0 /\ n <= sp /\ (!q. sp <= q + n /\ q < sp ==> R q /\ W q) /\
  (!b. meets2x tlog (sys_conv p e h0) n M Ag Z (\a h t y. espent b y /\ Ag a h t y) (p + 140)) /\
  A Enil /\
  (!r x. r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ Ag r h0 Enil x ==> A x) /\
  (!U V r. fine r h0 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (!i. i < 1048576 ==> U (B + i) /\ V (B + i)) /\ (!q. G q ==> U q) ==>
     Z U V r h0 Enil (\v h1 x. E x v (\i. h1 (B + i)))) ==>
  stream_envx R W p e off B sp A E h0 a2 a3
proof
  intro
  have buf "!i. i < 1048576 ==> R (B + i) /\ W (B + i) /\ ~(sp <= B + i + n /\ B + i < sp)" { assumption }
  have gh "!q. G q ==> R q /\ ~(sp <= q + n /\ q < sp)" { assumption }
  have hz "!U V r. fine r h0 /\ r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (!i. i < 1048576 ==> U (B + i) /\ V (B + i)) /\ (!q. G q ==> U q) ==> Z U V r h0 Enil (\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i)))" { assumption }
  have ok "!r x. r 0 = B /\ r 1 = 1048576 /\ r 2 = a2 /\ r 3 = a3 /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h0 Enil x ==> A x" { assumption }
  unfold [stream_envx_def]; conjs >> { assumption | {
    intro
    have r31 "r 31 = sp" { assumption }
    have r30 "r 30 = p + 28" { assumption }
    have en "evs (tlog R W) (Ag (c_args (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) (c_mem (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) Enil) (\u t1. (\a h t y. espent b y /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) a h t y) (c_args (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) (c_mem (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) Enil t1 \/ (c_leave (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) u /\ (\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i))) (c_result (sys_conv p e h0) u) (c_mem (sys_conv p e h0) u) t1 /\ (!p1. ~c_own (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) n p1 /\ ~M (c_args (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf)) p1 ==> c_mem (sys_conv p e h0) u p1 = c_mem (sys_conv p e h0) (Mach r z w (p + 140) h0 nf vf) p1))) (Mach r z w (p + 140) h0 nf vf) Enil"
      { apply meets2x_at "tlog" "sys_conv p e h0" "n" "M" "Ag" "Z" "\a h t y. espent b y /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) a h t y" "p + 140" "R" "W" "Mach r z w (p + 140) h0 nf vf" "Enil" "\v h1 x. (E:elog -> num -> (num -> num) -> bool) x v (\i. h1 (B + i))"
        { have mx "!b. meets2x tlog (sys_conv p e h0) n M Ag Z (\a h t y. espent b y /\ Ag a h t y) (p + 140)" { assumption }; apply mx }
        { unfold [sys_conv_parts]; rewrite [mpc_def, regs_def, memory_def]; conjs >> { assumption | rewrite [] | { intro; simp } } }
        { unfold [sys_conv_parts]; rewrite [regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs >> assumption } { assumption } }
        { unfold [sys_conv_parts]; rewrite [regs_def, memory_def]; apply hz >> { assumption | { intro; rewrite [r31]; use buf "i"; conjs >> assumption } | { intro; rewrite [r31]; use gh "q"; conjs >> assumption } } } }
    unfold_at en [sys_conv_parts, regs_def, memory_def, r30, r31]
    rewrite [elog_of_def]
    apply evs_weakx2 "tlog R W" "Ag r h0 Enil" "A" "\x. espent b x /\ (Ag:(num -> num) -> (num -> num) -> elog -> elog -> bool) r h0 Enil x" "espent b" "\u x. (mpc u = p + 28 /\ abi (regs u) r) /\ (E:elog -> num -> (num -> num) -> bool) x (regs u 0) (\i. memory u (B + i)) /\ (!p1. ~(sp <= p1 + n /\ p1 < sp) /\ ~M r p1 ==> memory u p1 = h0 p1)" "stream_return p B E r"
    { intro; apply ok "r" >> assumption }
    { intro; assumption }
    { intro; unfold [stream_return_def]; conjs >> assumption }
    { assumption } } }
qed
