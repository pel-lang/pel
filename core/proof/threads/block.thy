define nothing = \q:num. F;

define called keeps back w s u =
  ((!d. keeps d ==> bank u d = bank s d) /\
   counter u = (if back then bank s 30 else WADD (counter s) 4) /\
   (!q. ~below w (bank s 31) q ==> memory u q = memory s q) /\
   (!q. memory u q = memory s q \/ memory u q < 256));

datatype pool = Pool num (num -> num) (num -> num) (num -> num) (num -> num -> bool) (num -> num -> bool) (num -> mach) (num -> bool) (num -> bool);

primrec parts: (!c start done num R W entry RP WP. parts (Pool c start done num R W entry RP WP) = c);
primrec start_at: (!c start done num R W entry RP WP. start_at (Pool c start done num R W entry RP WP) = start);
primrec done_at: (!c start done num R W entry RP WP. done_at (Pool c start done num R W entry RP WP) = done);
primrec number: (!c start done num R W entry RP WP. number (Pool c start done num R W entry RP WP) = num);
primrec part_reads: (!c start done num R W entry RP WP. part_reads (Pool c start done num R W entry RP WP) = R);
primrec part_writes: (!c start done num R W entry RP WP. part_writes (Pool c start done num R W entry RP WP) = W);
primrec part_entry: (!c start done num R W entry RP WP. part_entry (Pool c start done num R W entry RP WP) = entry);
primrec all_reads: (!c start done num R W entry RP WP. all_reads (Pool c start done num R W entry RP WP) = RP);
primrec all_writes: (!c start done num R W entry RP WP. all_writes (Pool c start done num R W entry RP WP) = WP);

define child B j = (0 < j /\ j < parts B);

define part_owns B j = own (part_reads B j) (part_writes B j);

define word_byte B q = ?j. child B j /\ (cell 8 (start_at B j) q \/ cell 8 (done_at B j) q);

define may_see B out = \q. all_reads B q /\ (!j. out j ==> ~part_writes B j q);

define may_set B out = \q. all_writes B q /\ (!j. out j ==> ~part_owns B j q);

define asks_word act s x t = ?d. act (counter s) = First 8 d t x /\ ~(d = 0);

define tells_word act s a v =
  ?t x. act (counter s) = Last 8 T t x /\ bank s x = a /\ aget 1 (bank s) t = v;

define waits f act B j (P:mach -> bool) =
  !s. P s ==>
    act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ P (step s f nothing nothing) \/
    (?keeps back. act (counter s) = Call keeps back 0 /\ (!u. called keeps back 0 s u ==> P u)) \/
    (?t x. asks_word act s x t /\ bank s x = start_at B j /\
      (!v. v < WORD ==> ~(v = number B j) ==> P (gain s t v)) /\ gain s t (number B j) = part_entry B j);

define leaves_alone f act (Q:mach -> bool) =
  !s. Q s ==>
    act (counter s) = Rest \/
    act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ Q (step s f nothing nothing) \/
    (?keeps back. act (counter s) = Call keeps back 0 /\ (!u. called keeps back 0 s u ==> Q u));

define part_run f act B j m u =
  (reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) u /\
   tells_word act u (done_at B j) (number B j));

define part_sound f act B j (Q:mach -> bool) m =
  !u. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) u ==>
    act (counter u) = Quiet /\ ~(step u f (part_reads B j) (part_writes B j) = u) \/
    tells_word act u (done_at B j) (number B j) /\ Q (pass (shed u));

define blank = \j:num. F;

define word_ok B =
  ((!j. child B j ==> cell_ok 8 (start_at B j) /\ cell_ok 8 (done_at B j) /\ number B j < WORD) /\
   (!i j. child B i ==> child B j ==> number B i = number B j ==>
     (start_at B i = start_at B j ==> i = j) /\ (done_at B i = done_at B j ==> i = j) /\ ~(start_at B i = done_at B j)) /\
   (!q. word_byte B q ==> ~all_reads B q /\ ~all_writes B q));

define unused M (n:num) (h:num -> num) x v =
  (~(MOD (load 8 h x) WORD = v) /\
   (!t. t <= n ==> (?q. cell 8 x q /\ spans (M t) q) ==>
     (!q. cell 8 x q ==> spans (M t) q) /\ ~(MOD (load 8 (carries (M t)) x) WORD = v)));

define settled_at B M n z a =
  (z <= n /\ z <= rfloor a /\ z <= wfloor a /\
   (!q. own (all_reads B) (all_writes B) q ==> seen a q <= z) /\
   (!t. owed a t ==> z < t /\ t <= n) /\
   (!t. z < t ==> t <= n ==> writer (M t) = 0 /\ owed a t));

define opening act B (P:num -> mach -> bool) h M n z (X:num -> self) s =
  (settled_at B M n z (X 0) /\ shed s = shed (core (X 0)) /\ memory s = newest M h z /\
   (!i q. i < parts B ==> seen (X i) q <= n) /\
   (!j. child B j ==> (!t. ~owed (X j) t) /\ P j (shed (core (X j))) /\
     unused M n h (start_at B j) (number B j) /\ unused M n h (done_at B j) (number B j)));

theorem blank_is: !j. ~blank j
proof intro; unfold_at h1 [blank_def]; absurd qed
