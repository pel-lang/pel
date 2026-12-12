datatype filetrace = Opened | Transfer num num num num filetrace | Failed num num num filetrace | Halt num filetrace;

primrec fd_done:
  (fd_done Opened <=> F) /\
  (!a b n x t. fd_done (Transfer a b n x t) <=> F) /\
  (!a b v t. fd_done (Failed a b v t) <=> F) /\
  (!c t. fd_done (Halt c t) <=> T);

define fd_kind (r:num -> num) =
  if r 8 = 93 then (if r 0 = 0 then 0 else 1) else
  if r 8 = 63 then (if r 0 = 0 then 2 else 3) else
  if r 8 = 64 then (if r 0 = 1 then 4 else 5) else
  if r 8 = 82 then 6 else if r 8 = 57 then 7 else r 1 + 8;

define fd_safe B (r:num -> num) =
  if r 8 = 93 then (r 0 = 0 \/ r 0 = 2) else
  if r 8 = 63 then ((r 0 = 0 \/ r 0 = 3) /\ r 1 = B /\ r 2 = 1) else
  if r 8 = 64 then ((r 0 = 1 \/ r 0 = 3) /\ r 1 = B + 1048576 /\ r 2 = 1) else
  ((r 8 = 82 \/ r 8 = 57 \/ r 8 = 46) /\ r 0 = 3);

define fd_count a n = (2 <= a /\ n <= 1 /\ (6 <= a ==> n = 0));

define fd_sent a b = if a = 4 \/ a = 5 then b else 0;

define fd_got a n x = if (a = 2 \/ a = 3) /\ n = 1 then x else 0;

define fd_update (r:num -> num) h n x = if r 8 = 63 /\ n = 1 then UPDATE h (r 1) x else h;

primrec fd_next:
  (!r z c p h (R:num -> bool) (W:num -> bool) t s1 t1 nf vf. fd_next (Mach r z c p h nf vf) R W t s1 t1 <=>
    (~svc h p /\ s1 = go (fetch h p) R W r z c p h nf vf /\ t1 = t) \/
    (svc h p /\ ~fd_done t /\ ~(r 8 = 93) /\
     (?n x. fd_count (fd_kind r) n /\ x < 256 /\
       (r 8 = 63 /\ n = 1 ==> W (r 1)) /\ (r 8 = 64 /\ n = 1 ==> R (r 1)) /\
       s1 = Mach (UPDATE r 0 n) z c (p + 4) (fd_update r h n x) nf vf /\
       t1 = Transfer (fd_kind r) (fd_sent (fd_kind r) (h (r 1))) n (fd_got (fd_kind r) n x) t)) \/
    (svc h p /\ ~fd_done t /\ ~(r 8 = 93) /\
     (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE r 0 v) z c (p + 4) h nf vf /\
       t1 = Failed (fd_kind r) (fd_sent (fd_kind r) (h (r 1))) v t)) \/
    (svc h p /\ ~fd_done t /\ r 8 = 93 /\ s1 = Mach r z c p h nf vf /\ t1 = Halt (r 0) t));

inductive fd_reaches:
  (!(R:num -> bool) (W:num -> bool) (s:mach) (t:filetrace). fd_reaches R W s t s t) /\
  (!R W s t s1 t1 s2 t2. fd_next s R W t s1 t1 /\ fd_reaches R W s1 t1 s2 t2 ==> fd_reaches R W s t s2 t2);

define fd_turn (E:seq -> seq -> seq -> seq -> seq -> num -> bool) n x st a v st1 =
  (?o y. sq_len y = 1 /\ sq_at y 0 = v /\ sq_len st1 = 1048576 /\ E (sq_of n (\i. x)) (sq_of 1 (\i. o)) st y st1 a);

inductive fd_flow:
  (!E a v st. fd_turn E 0 0 (sq_of 1048576 (\i. 0)) a v st ==> fd_flow E Opened a v st) /\
  (!E t a v st n x a1 v1 st1. fd_flow E t a v st /\ ~fd_done t /\ fd_count a n /\ x < 256 /\ fd_turn E n x st a1 v1 st1 ==>
    fd_flow E (Transfer a (fd_sent a v) n (fd_got a n x) t) a1 v1 st1) /\
  (!E t a v st err. fd_flow E t a v st /\ ~fd_done t /\ 2 <= a /\ WORD <= err + 4095 /\ err < WORD ==>
    fd_flow E (Failed a (fd_sent a v) err t) 1 v st) /\
  (!E t a v st. fd_flow E t a v st /\ ~fd_done t /\ a <= 1 ==>
    fd_flow E (Halt (2 * a) t) a v st);

theorem fd_reaches_keeps: !R W (I:mach -> filetrace -> bool).
  (!s t s1 t1. I s t /\ fd_next s R W t s1 t1 ==> I s1 t1) ==>
  !s t s2 t2. fd_reaches R W s t s2 t2 ==> I s t ==> I s2 t2
proof
  intro1; intro1; intro1; intro1
  have step "!s t s1 t1. I s t /\ fd_next s R W t s1 t1 ==> (I:mach -> filetrace -> bool) s1 t1" { assumption }
  have all "!R1 W1 s t s2 t2. fd_reaches R1 W1 s t s2 t2 ==> R1 = R /\ W1 = W ==> I s t ==> (I:mach -> filetrace -> bool) s2 t2"
    { apply fd_reaches_induct
      { intro; assumption }
      { intro
        have tn "fd_next s R' W' t s1 t1" { assumption }
        unfold_at tn [h4, h5]
        have i1 "(I:mach -> filetrace -> bool) s1 t1" { apply step "s" "t" "s1" "t1" >> assumption }
        apply h3 >> assumption } }
  intro; apply all "R" "W" "s" "t" "s2" "t2" >> { assumption | simp }
qed

define fd_waits R W (At:mach -> filetrace -> bool) s t = (?u. runs R W s u /\ At u t);

theorem fd_stations_step: !R W (At:mach -> filetrace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ fd_next s R W t s1 t1 ==> fd_waits R W At s1 t1) ==>
  !s t s1 t1. fd_waits R W At s t /\ fd_next s R W t s1 t1 ==> fd_waits R W At s1 t1
proof
  intro1; intro1; intro1; intro1; intro1
  have stop "!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p" { assumption }
  have move "!s t s1 t1. At s t /\ fd_next s R W t s1 t1 ==> fd_waits R W At s1 t1" { assumption }
  intro1; intro1; intro1; intro1; intro
  have wt "fd_waits R W At s t" { assumption }
  unfold_at wt [fd_waits_def]
  have ru "runs R W s u" { assumption }
  have au "(At:mach -> filetrace -> bool) u t" { assumption }
  have tn "fd_next s R W t s1 t1" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  cases "svc x4 x3"
  { have sv "svc x4 x3" { assumption }
    have st "dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W = Mach x0 x1 x2 x3 x4 x5 x6" { apply svc_stuck; assumption }
    unfold_at ru [se]
    have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { apply runs_stuck "R" "W" >> assumption }
    have as "(At:mach -> filetrace -> bool) s t" { rewrite [se]; have a2 "(At:mach -> filetrace -> bool) u t" { assumption }; unfold_at a2 [ue]; assumption }
    apply move "s" "t" "s1" "t1" >> assumption }
  { have ns "~svc x4 x3" { assumption }
    unfold_at ru [se]
    have bk "u = Mach x0 x1 x2 x3 x4 x5 x6 \/ runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { apply runs_back; assumption }
    cases bk
    { have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      have a2 "(At:mach -> filetrace -> bool) u t" { assumption }
      unfold_at a2 [ue]
      have sv "svc x4 x3" { apply stop "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6"; assumption }
      absurd }
    { have r1 "runs R W (dstep (Mach x0 x1 x2 x3 x4 x5 x6) R W) u" { assumption }
      unfold_at r1 [dstep_def]
      unfold_at tn [se, fd_next_def]
      cases h12
      { have e1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { assumption }
        have e2 "t1 = t" { assumption }
        rewrite [e1, e2]; unfold [fd_waits_def]; exists "u"; split >> assumption }
      { absurd }
      { absurd }
      { absurd } } }
qed

theorem fd_stations: !R W (At:mach -> filetrace -> bool).
  (!r z c p h t nf vf. At (Mach r z c p h nf vf) t ==> svc h p) ==>
  (!s t s1 t1. At s t /\ fd_next s R W t s1 t1 ==> fd_waits R W At s1 t1) ==>
  !s t s2 t2. fd_reaches R W s t s2 t2 ==> fd_waits R W At s t ==> fd_waits R W At s2 t2
proof
  intro1; intro1; intro1; intro1; intro1
  have step "!s t s1 t1. fd_waits R W At s t /\ fd_next s R W t s1 t1 ==> fd_waits R W At s1 t1"
    { apply fd_stations_step >> assumption }
  apply fd_reaches_keeps "R" "W" "fd_waits R W At"; assumption
qed

define fd_code off =
  Cons (Adr 19 off) (
  Cons (Movz 21 1024) (
  Cons (Mul 21 21 21) (
  Cons (Add 24 19 21) (
  Cons (Add 25 24 21) (
  Cons (Movz 1 0) (
  Cons (Mov 0 19) (
  Cons (Mov 2 24) (
  Cons (Movz 3 1) (
  Cons (Mov 4 25) (
  Cons (Mov 5 21) (
  Cons (Adr 9 216) (
  Cons (Blr 9) (
  Cons (Cbz 0 180) (
  Cons (Movz 10 2) (
  Cons (Cmp 0 10) (
  Cons (Blo 164) (
  Cons (Movz 10 3) (
  Cons (Cmp 0 10) (
  Cons (Blo 96) (
  Cons (Movz 10 4) (
  Cons (Cmp 0 10) (
  Cons (Blo 92) (
  Cons (Movz 10 5) (
  Cons (Cmp 0 10) (
  Cons (Blo 100) (
  Cons (Movz 10 6) (
  Cons (Cmp 0 10) (
  Cons (Blo 96) (
  Cons (Movz 10 7) (
  Cons (Cmp 0 10) (
  Cons (Blo 28) (
  Cons (Movz 10 8) (
  Cons (Cmp 0 10) (
  Cons (Blo 24) (
  Cons (Subi 1 0 8) (
  Cons (Movz 8 46) (
  Cons (Branch 16) (
  Cons (Movz 8 82) (
  Cons (Branch 8) (
  Cons (Movz 8 57) (
  Cons (Movz 0 3) (
  Cons (Branch 68) (
  Cons (Movz 0 0) (
  Cons (Branch 8) (
  Cons (Movz 0 3) (
  Cons (Mov 1 19) (
  Cons (Movz 2 1) (
  Cons (Movz 8 63) (
  Cons (Branch 40) (
  Cons (Movz 0 1) (
  Cons (Branch 8) (
  Cons (Movz 0 3) (
  Cons (Mov 1 24) (
  Cons (Movz 2 1) (
  Cons (Movz 8 64) (
  Cons (Branch 12) (
  Cons (Movz 0 2) (
  Cons (Movz 8 93) (
  Cons (Undefined) (
  Cons (Movz 9 1) (
  Cons (Cmp 9 0) (
  Cons (Blo 18446744073709551596) (
  Cons (Mov 1 0) (
  Cons (Branch 18446744073709551384) (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));

theorem fd_boot_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  WADD p off = B ==>
  ?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 260 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 30 = p + 52 /\ k 0 = B /\ k 1 = 0 /\ k 2 = B + 1048576 /\ k 3 = 1 /\ k 4 = B + 2097152 /\ k 5 = 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (fd_code off) f p" { assumption }
  unfold_at t [fd_code_def, installed_def, add_assoc]
  have small "r 0 < WORD" { apply pre_2 }
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 260" "p + 260" [] >> { arith | absurd | { at_pc "p + 260"; at_state { words []; apply reach_here; simp [at_def, fd_kind_def, fd_safe_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption | { diffs; arith } } } } } } }
qed

theorem fd_boot: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  WADD p off = B ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 260 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 30 = p + 52 /\ k 0 = B /\ k 1 = 0 /\ k 2 = B + 1048576 /\ k 3 = 1 /\ k 4 = B + 2097152 /\ k 5 = 1048576))" { apply fd_boot_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576" { apply at_reach "f" "R" "W" "Mach r z c (p) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem fd_again_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= 1 ==>
  ?u. reaches f R W (Mach r z c (p + 240) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 260 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 30 = p + 52 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1 /\ k 4 = B + 2097152 /\ k 5 = 1048576))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (fd_code off) f p" { assumption }
  unfold_at t [fd_code_def, installed_def, add_assoc]
  have small "r 0 < WORD" { apply pre_2 }
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 260" "p + 260" [] >> { arith | absurd | { at_pc "p + 260"; at_state { words []; apply reach_here; simp [at_def, fd_kind_def, fd_safe_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption | { diffs; arith } } } } } } }
qed

theorem fd_again: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= 1 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 240) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 260 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 30 = p + 52 /\ k 0 = B /\ k 1 = r 0 /\ k 2 = B + 1048576 /\ k 3 = 1 /\ k 4 = B + 2097152 /\ k 5 = 1048576))" { apply fd_again_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576" { apply at_reach "f" "R" "W" "Mach r z c (p + 240) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem fd_bad_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ 1 < r 0 ==>
  ?u. reaches f R W (Mach r z c (p + 240) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 236 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 8 = 93 /\ k 0 = 2))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (fd_code off) f p" { assumption }
  unfold_at t [fd_code_def, installed_def, add_assoc]
  have small "r 0 < WORD" { apply pre_2 }
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 236" "p + 260" [] >> { arith | absurd | { at_pc "p + 236"; at_state { words []; apply reach_here; simp [at_def, fd_kind_def, fd_safe_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption | { diffs; arith } } } } } } }
qed

theorem fd_bad: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ 1 < r 0 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 8 = 93 /\ kk 0 = 2
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 240) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 236 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ k 8 = 93 /\ k 0 = 2))" { apply fd_bad_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 8 = 93 /\ kk 0 = 2" { apply at_reach "f" "R" "W" "Mach r z c (p + 240) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

theorem fd_dispatch_at: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 ==>
  ?u. reaches f R W (Mach r z c (p + 52) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 236 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ fd_kind k = r 0 /\ fd_safe B k))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed (fd_code off) f p" { assumption }
  unfold_at t [fd_code_def, installed_def, add_assoc]
  have small "r 0 < WORD" { apply pre_2 }
  have big "3145728 < WORD" { arith [WORD_def] }
  run_to "p + 236" "p + 260" [] >> { arith | absurd | { at_pc "p + 236"; at_state { words []; apply reach_here; simp [at_def, fd_kind_def, fd_safe_def, update_at, update_same]; { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | { conjs >> { { repeat { apply upd_small { arith | { apply pre_2 } } }; assumption } | arith | assumption | { diffs; arith } } } } } } }
qed

theorem fd_dispatch: !f R W p off B (r:num -> num) z c h nf vf.
  installed (fd_code off) f p /\ p + 264 < WORD /\ (!y. r y < WORD) /\ B + 3145728 < WORD /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 ==>
  ?kk zz cc pp nff vff. reaches f R W (Mach r z c (p + 52) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ fd_kind kk = r 0 /\ fd_safe B kk
proof
  intro
  obtain "?u. reaches f R W (Mach r z c (p + 52) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ (!y. k y < WORD) /\ k 31 = r 31 /\ p1 = p + 236 /\ k 19 = B /\ k 21 = 1048576 /\ k 24 = B + 1048576 /\ k 25 = B + 2097152 /\ fd_kind k = r 0 /\ fd_safe B k))" { apply fd_dispatch_at "f" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> assumption }
  obtain "?kk zz cc pp hh nff vff. reaches f R W (Mach r z c (p + 52) h nf vf) (Mach kk zz cc pp hh nff vff) /\ hh = h /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ fd_kind kk = r 0 /\ fd_safe B kk" { apply at_reach "f" "R" "W" "Mach r z c (p + 52) h nf vf" "u" >> assumption }
  have he "hh = (h:num -> num)" { assumption }
  have rr "reaches f R W (Mach r z c (p + 52) h nf vf) (Mach kk zz cc pp hh nff vff)" { assumption }
  unfold_at rr [he]
  exists "kk" "zz" "cc" "pp" "nff" "vff"; conjs >> assumption
qed

define fd_state B (h:num -> num) = sq_of 1048576 (\i. h (B + 2097152 + i));

define fd_env R W p e off B sp (E:seq -> seq -> seq -> seq -> seq -> num -> bool) (h0:num -> num) =
  (installed (fd_code off) (within p e (fetch h0)) p /\ svc h0 (p + 236) /\
   untouched W p e /\ p + 264 <= e /\ e < WORD /\ WADD p off = B /\ B + 3145728 < WORD /\ W B /\
   (!h r z w nf vf x. (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\ r 30 = p + 52 /\
     r 0 = B /\ r 1 <= 1 /\ r 2 = B + 1048576 /\ r 3 = 1 /\ r 4 = B + 2097152 /\ r 5 = 1048576 /\
     (r 1 = 1 ==> h B = x) ==>
     ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w (p + 260) h nf vf) (Mach k z1 w1 (p + 52) h1 nf1 vf1) /\
       fd_turn E (r 1) x (fd_state B h) (k 0) (h1 (B + 1048576)) (fd_state B h1) /\ abi k r /\ (!q. ~W q ==> h1 q = h q)));

define fd_at p B sp E (W:num -> bool) (h0:num -> num) s t =
  at s (\r z c pc h. pc = p + 236 /\ svc h pc /\ fine r h /\ (!q. ~W q ==> h q = h0 q) /\
    r 31 = sp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ fd_safe B r /\
    fd_flow E t (fd_kind r) (h (B + 1048576)) (fd_state B h));

theorem fd_halts: !p B sp E W h0 r z c pc h t nf vf.
  fd_at p B sp E W h0 (Mach r z c pc h nf vf) t ==> svc h pc
proof
  intro; unfold_at h1 [fd_at_def, at_def]; assumption
qed

theorem fd_land: !R W p e off B sp E h0 s t r z c pc h nf vf.
  fd_env R W p e off B sp E h0 /\ runs R W s (Mach r z c pc h nf vf) /\ pc = p + 236 /\ fine r h /\
  (!q. ~W q ==> h q = h0 q) /\ r 31 = sp /\ r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\
  fd_safe B r /\ fd_flow E t (fd_kind r) (h (B + 1048576)) (fd_state B h) ==>
  fd_waits R W (fd_at p B sp E W h0) s t
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def, untouched_def]
  have un "!q. p <= q /\ q < e ==> ~W q" { assumption }
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have pc0 "pc = p + 236" { assumption }
  have sv "svc h pc" { rewrite [pc0]; apply svc_same "h0" { intro; apply same; apply un >> arith } { assumption } }
  unfold [fd_waits_def]; exists "Mach r z c pc h nf vf"; split { assumption } { unfold [fd_at_def, at_def]; conjs >> assumption }
qed

theorem fd_later: !R W At s s1 t. runs R W s s1 /\ fd_waits R W At s1 t ==> fd_waits R W At s t
proof
  intro; unfold_at h2 [fd_waits_def]; unfold [fd_waits_def]
  exists "u"; split { apply runs_trans "R" "W" "s" "s1" >> assumption } { assumption }
qed

theorem fd_main: !R W p e off B sp E h0 r z c h nf vf x t.
  fd_env R W p e off B sp E h0 /\ (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\
  r 30 = p + 52 /\ r 0 = B /\ r 1 <= 1 /\ r 2 = B + 1048576 /\ r 3 = 1 /\ r 4 = B + 2097152 /\ r 5 = 1048576 /\
  (r 1 = 1 ==> h B = x) /\
  (!a v st1. fd_turn E (r 1) x (fd_state B h) a v st1 ==> fd_flow E t a v st1) ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach r z c (p + 260) h nf vf) t
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have main "!g l y w n v b. (!q. ~W q ==> g q = (h0:num -> num) q) /\ fine l g /\ l 31 = sp /\ l 30 = p + 52 /\ l 0 = B /\ l 1 <= 1 /\ l 2 = B + 1048576 /\ l 3 = 1 /\ l 4 = B + 2097152 /\ l 5 = 1048576 /\ (l 1 = 1 ==> g B = b) ==> ?k z1 w1 h1 nf1 vf1. runs R W (Mach l y w (p + 260) g n v) (Mach k z1 w1 (p + 52) h1 nf1 vf1) /\ fd_turn E (l 1) b (fd_state B g) (k 0) (h1 (B + 1048576)) (fd_state B h1) /\ abi k l /\ (!q. ~W q ==> h1 q = g q)" { assumption }
  obtain "?k z1 w1 g nf1 vf1. runs R W (Mach r z c (p + 260) h nf vf) (Mach k z1 w1 (p + 52) g nf1 vf1) /\ fd_turn E (r 1) x (fd_state B h) (k 0) (g (B + 1048576)) (fd_state B g) /\ abi k r /\ (!q. ~W q ==> g q = h q)"
    { apply main "h" "r" "z" "c" "nf" "vf" "x" >> assumption }
  have fs "fines (Mach k z1 w1 (p + 52) g nf1 vf1)"
    { apply runs_fine "R" "W" "Mach r z c (p + 260) h nf vf" { assumption } { unfold [fines_def]; assumption } }
  unfold_at fs [fines_def, fine_def]
  have ab "abi k r" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = r y" { assumption }
  have a19 "k 19 = r 19" { apply keep; left; split >> arith }
  have a21 "k 21 = r 21" { apply keep; left; split >> arith }
  have a24 "k 24 = r 24" { apply keep; left; split >> arith }
  have a25 "k 25 = r 25" { apply keep; left; split >> arith }
  have a31 "k 31 = r 31" { apply keep; left; split >> arith }
  have ck "!q. ~W q ==> (g:num -> num) q = h q" { assumption }
  have cg "!q. ~W q ==> (g:num -> num) q = h0 q"
    { intro; have eq "g q = h q" { apply ck; assumption }; rewrite [eq]; apply same; assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach k z1 w1 (p + 52) g nf1 vf1) (Mach kk zz cc pp g nff vff) /\ (!y. kk y < WORD) /\ kk 31 = k 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ fd_kind kk = k 0 /\ fd_safe B kk"
    { apply fd_dispatch "within p e (fetch h0)" "R" "W" "p" "off" "B" "k" "z1" "w1" "g" "nf1" "vf1" >> { assumption | arith } }
  have dispatched "runs R W (Mach k z1 w1 (p + 52) g nf1 vf1) (Mach kk zz cc pp g nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply cg; assumption } }
  have flow "!a v st1. fd_turn E (r 1) x (fd_state B h) a v st1 ==> fd_flow E t a v st1" { assumption }
  have kind "fd_kind kk = k 0" { assumption }
  apply fd_later "R" "W" "fd_at p B sp E W h0" "Mach r z c (p + 260) h nf vf" "Mach k z1 w1 (p + 52) g nf1 vf1" { assumption }
  apply fd_land "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "Mach k z1 w1 (p + 52) g nf1 vf1" "t" "kk" "zz" "cc" "pp" "g" "nff" "vff" >> { assumption | arith | { unfold [fine_def]; split >> assumption } | { rewrite [kind]; apply flow; assumption } }
qed

theorem fd_call: !B r (h:num -> num).
  fd_safe B r /\ ~(r 8 = 93) ==>
  2 <= fd_kind r /\ ((fd_kind r = 2 \/ fd_kind r = 3) ==> r 8 = 63 /\ r 1 = B) /\
  (r 8 = 63 ==> r 1 = B) /\
  fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))
proof
  intro
  have ne "~(r 8 = 93)" { assumption }
  cases "r 8 = 63"
  { have rr "r 8 = 63" { assumption }
    simp_at h1 [fd_safe_def, rr]
    cases "r 0 = 0" >> { simp [fd_sent_def, fd_kind_def, rr]; conjs >> { assumption | arith | { intro; assumption } } } }
  { have nr "~(r 8 = 63)" { assumption }
    cases "r 8 = 64"
    { have ww "r 8 = 64" { assumption }
      simp_at h1 [fd_safe_def, ww]
      have addr "r 1 = B + 1048576" { assumption }
      cases "r 0 = 1" >> { simp [fd_sent_def, fd_kind_def, ww, addr] } }
    { have nw "~(r 8 = 64)" { assumption }
      simp_at h1 [fd_safe_def, ne, nr, nw]
      cases h1 >> { simp [fd_sent_def, fd_kind_def, ne, nr, nw]; conjs >> { arith | { intro; arith } | { ifs >> { simp | arith } } } } } }
qed

theorem fd_return: !B r. fd_safe B r /\ r 8 = 93 ==> fd_kind r <= 1 /\ r 0 = 2 * fd_kind r
proof
  intro; have ex "r 8 = 93" { assumption }
  simp_at h1 [fd_safe_def, ex]; cases h1 >> { simp [fd_kind_def, ex]; arith }
qed

theorem fd_effect: !B r h n x g.
  fd_safe B r /\ ~(r 8 = 93) /\ fine r h /\ x < 256 /\ g = fd_update r h n x ==>
  fine r g /\ (!q. ~(q = B) ==> g q = h q) /\ fd_state B g = fd_state B h /\
  fd_got (fd_kind r) n x = fd_got (fd_kind r) n (g B)
proof
  intro
  have call "2 <= fd_kind r /\ ((fd_kind r = 2 \/ fd_kind r = 3) ==> r 8 = 63 /\ r 1 = B) /\ (r 8 = 63 ==> r 1 = B) /\ fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))" { apply fd_call >> assumption }
  unfold_at call []
  have a1 "r 8 = 63 ==> r 1 = B" { assumption }
  have a2 "(fd_kind r = 2 \/ fd_kind r = 3) ==> r 8 = 63 /\ r 1 = B" { assumption }
  have eg "g = fd_update r h n x" { assumption }
  cases "r 8 = 63 /\ n = 1"
  { have read "r 8 = 63 /\ n = 1" { split >> assumption }
    have addr "r 1 = B" { apply a1; assumption }
    have ge "g = UPDATE h B x" { rewrite [eg]; simp [fd_update_def, read, addr] }
    rewrite [ge]
    conjs
    { apply fine_byte >> assumption }
    { intro; simp [UPDATE_def] }
    { unfold [fd_state_def]; apply sq_of_cong; intro
      have ne "~(B + 2097152 + i = B)" { arith }; simp [UPDATE_def, ne] }
    { simp [update_same] } }
  { have nr "~(r 8 = 63 /\ n = 1)" { assumption }
    have ge "g = h" { rewrite [eg]; simp [fd_update_def, nr] }
    rewrite [ge]
    have no "~((fd_kind r = 2 \/ fd_kind r = 3) /\ n = 1)"
      { intro; have k "r 8 = 63 /\ r 1 = B" { apply a2; assumption }; unfold_at k []; apply nr >> assumption }
    simp [fd_got_def, no]; assumption }
qed

theorem fd_first: !R W p e off B sp E h0 r z c h nf vf.
  fd_env R W p e off B sp E h0 /\ (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\
  fd_state B h = sq_of 1048576 (\i. 0) ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach r z c (p) h nf vf) Opened
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def]
  have f "fine r h" { assumption }
  unfold_at f [fine_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576"
    { apply fd_boot "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p) h nf vf) (Mach kk zz cc pp h nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have address "pp = p + 260" { assumption }
  unfold_at ru [address]
  have count "kk 1 = 0" { assumption }
  apply fd_later "R" "W" "fd_at p B sp E W h0" "Mach r z c (p) h nf vf" "Mach kk zz cc (p + 260) h nff vff" { assumption }
  have zero "fd_state B h = sq_of 1048576 (\i. 0)" { assumption }
  apply fd_main "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "kk" "zz" "cc" "h" "nff" "vff" "0" >>
    { assumption | arith | { unfold [fine_def]; split >> assumption } | { intro; arith } | { rewrite [count, zero]; intro; apply fd_flow_rule1; assumption } }
qed

theorem fd_resume: !R W p e off B sp E h0 r z c h nf vf t.
  fd_env R W p e off B sp E h0 /\ (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ r 0 <= 1 /\
  (!a v st1. fd_turn E (r 0) (h B) (fd_state B h) a v st1 ==> fd_flow E t a v st1) ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach r z c (p + 240) h nf vf) t
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def]
  have f "fine r h" { assumption }
  unfold_at f [fine_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 260 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 30 = p + 52 /\ kk 0 = B /\ kk 1 = r 0 /\ kk 2 = B + 1048576 /\ kk 3 = 1 /\ kk 4 = B + 2097152 /\ kk 5 = 1048576"
    { apply fd_again "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have address "pp = p + 260" { assumption }
  unfold_at ru [address]
  have count "kk 1 = r 0" { assumption }
  apply fd_later "R" "W" "fd_at p B sp E W h0" "Mach r z c (p + 240) h nf vf" "Mach kk zz cc (p + 260) h nff vff" { assumption }
  apply fd_main "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "kk" "zz" "cc" "h" "nff" "vff" "h B" >>
    { assumption | arith | { unfold [fine_def]; split >> assumption } | { intro; simp } | { rewrite [count]; assumption } }
qed

theorem fd_err: !R W p e off B sp E h0 r z c h nf vf t.
  fd_env R W p e off B sp E h0 /\ (!q. ~W q ==> h q = h0 q) /\ fine r h /\ r 31 = sp /\
  r 19 = B /\ r 21 = 1048576 /\ r 24 = B + 1048576 /\ r 25 = B + 2097152 /\ 1 < r 0 /\ fd_flow E t 1 (h (B + 1048576)) (fd_state B h) ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach r z c (p + 240) h nf vf) t
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def]
  have f "fine r h" { assumption }
  unfold_at f [fine_def]
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  obtain "?kk zz cc pp nff vff. reaches (within p e (fetch h0)) R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff) /\ (!y. kk y < WORD) /\ kk 31 = r 31 /\ pp = p + 236 /\ kk 19 = B /\ kk 21 = 1048576 /\ kk 24 = B + 1048576 /\ kk 25 = B + 2097152 /\ kk 8 = 93 /\ kk 0 = 2"
    { apply fd_bad "within p e (fetch h0)" "R" "W" "p" "off" "B" "r" "z" "c" "h" "nf" "vf" >> { assumption | arith } }
  have ru "runs R W (Mach r z c (p + 240) h nf vf) (Mach kk zz cc pp h nff vff)"
    { apply start_conv "R" "W" "p" "e" "h0" { assumption } { assumption } { intro; simp [memory_def]; apply same; assumption } }
  have code "kk 8 = 93" { assumption }
  have result "kk 0 = 2" { assumption }
  apply fd_land "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "Mach r z c (p + 240) h nf vf" "t" "kk" "zz" "cc" "pp" "h" "nff" "vff" >>
    { assumption | arith | { unfold [fine_def]; split >> assumption } | { simp [fd_safe_def, fd_kind_def, code, result]; assumption } }
qed

theorem fd_success: !R W p e off B sp E h0 r z c pc h t nf vf n x g.
  fd_env R W p e off B sp E h0 /\ fd_at p B sp E W h0 (Mach r z c pc h nf vf) t /\
  ~fd_done t /\ ~(r 8 = 93) /\ fd_count (fd_kind r) n /\ x < 256 /\ g = fd_update r h n x ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach (UPDATE r 0 n) z c (pc + 4) g nf vf)
    (Transfer (fd_kind r) (fd_sent (fd_kind r) (h (r 1))) n (fd_got (fd_kind r) n x) t)
proof
  intro
  have env "fd_env R W p e off B sp E h0" { assumption }
  unfold_at env [fd_env_def]
  have st "fd_at p B sp E W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at st [fd_at_def, at_def]
  have call "2 <= fd_kind r /\ ((fd_kind r = 2 \/ fd_kind r = 3) ==> r 8 = 63 /\ r 1 = B) /\ (r 8 = 63 ==> r 1 = B) /\ fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))" { apply fd_call >> assumption }
  unfold_at call []
  have effects "fine r g /\ (!q. ~(q = B) ==> g q = h q) /\ fd_state B g = fd_state B h /\ fd_got (fd_kind r) n x = fd_got (fd_kind r) n (g B)"
    { apply fd_effect "B" "r" "h" "n" "x" "g" >> assumption }
  unfold_at effects []
  clear h7
  have pc1 "pc + 4 = p + 240" { arith }
  have sent "fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))" { assumption }
  have seen "fd_got (fd_kind r) n x = fd_got (fd_kind r) n (g B)" { assumption }
  have kept "fd_state B g = fd_state B h" { assumption }
  have nt "fd_count (fd_kind r) n" { assumption }
  unfold_at nt [fd_count_def]
  have prev "!q. ~W q ==> h q = h0 q" { assumption }
  have fixed "!q. ~(q = B) ==> g q = h q" { assumption }
  have same "!q. ~W q ==> g q = h0 q"
    { intro
      have ne "~(q = B)" { intro; have eq "q = B" { assumption }; have w "W q" { rewrite [eq]; assumption }; absurd }
      have eq "g q = h q" { apply fixed; assumption }; rewrite [eq]; apply prev; assumption }
  have valid "fine r g" { assumption }
  unfold_at valid [fine_def]
  have byte "!q. g q < 256" { assumption }
  have big "1 < WORD" { arith [WORD_def] }
  rewrite [pc1, sent, seen]
  apply fd_resume "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "UPDATE r 0 n" "z" "c" "g" "nf" "vf" >>
    { assumption | { apply fine_update >> { assumption | arith } } | { simp [update_at, update_same]; assumption } |
      { simp [update_at, update_same, kept]; intro
        apply fd_flow_rule2 "E" "t" "fd_kind r" "h (B + 1048576)" "fd_state B h" "n" "g B" >> { assumption | { apply byte } } } }
qed

theorem fd_failure: !R W p e off B sp E h0 r z c pc h t nf vf err.
  fd_env R W p e off B sp E h0 /\ fd_at p B sp E W h0 (Mach r z c pc h nf vf) t /\
  ~fd_done t /\ ~(r 8 = 93) /\ WORD <= err + 4095 /\ err < WORD ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach (UPDATE r 0 err) z c (pc + 4) h nf vf)
    (Failed (fd_kind r) (fd_sent (fd_kind r) (h (r 1))) err t)
proof
  intro
  have st "fd_at p B sp E W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at st [fd_at_def, at_def]
  have call "2 <= fd_kind r /\ ((fd_kind r = 2 \/ fd_kind r = 3) ==> r 8 = 63 /\ r 1 = B) /\ (r 8 = 63 ==> r 1 = B) /\ fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))" { apply fd_call >> assumption }
  unfold_at call []
  have pc1 "pc + 4 = p + 240" { arith }
  have sent "fd_sent (fd_kind r) (h (r 1)) = fd_sent (fd_kind r) (h (B + 1048576))" { assumption }
  have bad "1 < err" { arith [WORD_def] }
  rewrite [pc1, sent]
  apply fd_err "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "UPDATE r 0 err" "z" "c" "h" "nf" "vf" >>
    { assumption | { apply fine_update >> assumption } | { simp [update_at, update_same]; assumption } |
      { apply fd_flow_rule3 "E" "t" "fd_kind r" "h (B + 1048576)" "fd_state B h" "err" >> assumption } }
qed

theorem fd_exit: !R W p B sp E h0 r z c pc h t nf vf.
  fd_at p B sp E W h0 (Mach r z c pc h nf vf) t /\ ~fd_done t /\ r 8 = 93 ==>
  fd_waits R W (fd_at p B sp E W h0) (Mach r z c pc h nf vf) (Halt (r 0) t)
proof
  intro
  have st "fd_at p B sp E W h0 (Mach r z c pc h nf vf) t" { assumption }
  unfold_at st [fd_at_def, at_def]
  have ret "fd_kind r <= 1 /\ r 0 = 2 * fd_kind r" { apply fd_return "B" "r" >> assumption }
  unfold_at ret []
  have status "r 0 = 2 * fd_kind r" { assumption }
  rewrite [status]; unfold [fd_waits_def]; exists "Mach r z c pc h nf vf"; split { apply runs_rule1 }
  unfold [fd_at_def, at_def]; conjs >> { assumption | { apply fd_flow_rule4 >> assumption } }
qed

theorem fd_move: !R W p e off B sp E h0. fd_env R W p e off B sp E h0 ==>
  !s t s1 t1. fd_at p B sp E W h0 s t /\ fd_next s R W t s1 t1 ==> fd_waits R W (fd_at p B sp E W h0) s1 t1
proof
  intro
  use mach_cases "s"
  have st "fd_at p B sp E W h0 s t" { assumption }
  have next "fd_next s R W t s1 t1" { assumption }
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  unfold_at st [se]
  have sv "svc x4 x3" { apply fd_halts "p" "B" "sp" "E" "W" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6"; assumption }
  unfold_at next [se, fd_next_def]
  cases h6
  { absurd }
  { have neq "s1 = Mach (UPDATE x0 0 n) x1 x2 (x3 + 4) (fd_update x0 x4 n x) x5 x6" { assumption }
    have teq "t1 = Transfer (fd_kind x0) (fd_sent (fd_kind x0) (x4 (x0 1))) n (fd_got (fd_kind x0) n x) t" { assumption }
    rewrite [neq, teq]
    apply fd_success "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" "n" "x" >> { assumption | simp } }
  { have neq "s1 = Mach (UPDATE x0 0 v) x1 x2 (x3 + 4) x4 x5 x6" { assumption }
    have teq "t1 = Failed (fd_kind x0) (fd_sent (fd_kind x0) (x4 (x0 1))) v t" { assumption }
    rewrite [neq, teq]
    apply fd_failure "R" "W" "p" "e" "off" "B" "sp" "E" "h0" "x0" "x1" "x2" "x3" "x4" "t" "x5" "x6" "v" >> assumption }
  { have neq "s1 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have teq "t1 = Halt (x0 0) t" { assumption }
    rewrite [neq, teq]
    apply fd_exit >> assumption }
qed

define fd_obeys B E s t =
  (?a v st. fd_flow E t a v st /\
    (!r z c pc h nf vf. s = Mach r z c pc h nf vf /\ svc h pc ==>
      fd_safe B r /\ fd_kind r = a /\ h (B + 1048576) = v /\ fd_state B h = st));

theorem fd_trace: !R W p e off B sp E h0 r z c nf vf.
  fd_env R W p e off B sp E h0 /\ fine r h0 /\ r 31 = sp /\ fd_state B h0 = sq_of 1048576 (\i. 0) ==>
  !s t. fd_reaches R W (Mach r z c p h0 nf vf) Opened s t ==> fd_obeys B E s t
proof
  intro
  have start "fd_waits R W (fd_at p B sp E W h0) (Mach r z c p h0 nf vf) Opened"
    { apply fd_first "R" "W" "p" "e" "off" "B" "sp" "E" "h0" >> { assumption | { intro; simp } } }
  have move "!s0 t0 s1 t1. fd_at p B sp E W h0 s0 t0 /\ fd_next s0 R W t0 s1 t1 ==> fd_waits R W (fd_at p B sp E W h0) s1 t1"
    { apply fd_move "R" "W" "p" "e" "off" "B" "sp" "E" "h0"; assumption }
  have kept "!s0 t0 s1 t1. fd_reaches R W s0 t0 s1 t1 ==> fd_waits R W (fd_at p B sp E W h0) s0 t0 ==> fd_waits R W (fd_at p B sp E W h0) s1 t1"
    { apply fd_stations >> { assumption | { apply fd_halts } } }
  have later "fd_waits R W (fd_at p B sp E W h0) s t"
    { apply kept "Mach r z c p h0 nf vf" "Opened" "s" "t" >> assumption }
  unfold_at later [fd_waits_def]
  have sta "fd_at p B sp E W h0 u t" { assumption }
  use mach_cases "u"
  have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  unfold_at sta [ue, fd_at_def, at_def]
  unfold [fd_obeys_def]
  exists "fd_kind x0" "x4 (B + 1048576)" "fd_state B x4"; split { assumption }
  intro
  have ru "runs R W s u" { assumption }
  have se "s = Mach r' z' c' pc h nf' vf'" { assumption }
  unfold_at ru [se]
  have stopped "u = Mach r' z' c' pc h nf' vf'" { apply runs_stuck "R" "W" { assumption } { apply svc_stuck; assumption } }
  have re "regs u = x0" { rewrite [ue, regs_def] }
  have he "memory u = x4" { rewrite [ue, memory_def] }
  unfold_at re [stopped, regs_def]
  unfold_at he [stopped, memory_def]
  simp; assumption
qed
