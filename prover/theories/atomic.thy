define lse_insn h p = word (h p) (h (p + 1)) (h (p + 2)) (h (p + 3));

define lse_rt w = MOD w 32;
define lse_rn w = MOD (DIV w 32) 32;
define lse_rs w = MOD (DIV w 65536) 32;

define is_ldar w = (DIV w 1024 = 3291135 /\ lse_rn w < 31 /\ lse_rt w < 31);

define is_casal w =
  (DIV w 2097152 = 1607 /\ MOD (DIV w 1024) 64 = 63 /\
   lse_rn w < 31 /\ lse_rt w < 31 /\ lse_rs w < 31 /\
   ~(lse_rs w = lse_rn w) /\ ~(lse_rs w = lse_rt w));

define lse_cell (R:num -> bool) (W:num -> bool) a =
  (MOD a 8 = 0 /\ a + 8 < WORD /\ (!q. a <= q /\ q < a + 8 ==> R q /\ W q));

define lse_local (U:num -> bool) a = \q. U q /\ ~(a <= q /\ q < a + 8);

primrec lse_observe:
  (!a r z c p h nf vf x u. lse_observe (Mach r z c p h nf vf) a x u <=>
    aligned p /\ is_ldar (lse_insn h p) /\ r (lse_rn (lse_insn h p)) = a /\
    x = load 8 h a /\
    u = Mach (UPDATE r (lse_rt (lse_insn h p)) x) z c (WADD p 4) h nf vf);

primrec lse_commit:
  (!a r z c p h nf vf x v y u. lse_commit (Mach r z c p h nf vf) a x v y u <=>
    aligned p /\ is_casal (lse_insn h p) /\ r (lse_rn (lse_insn h p)) = a /\
    x = r (lse_rs (lse_insn h p)) /\ v = r (lse_rt (lse_insn h p)) /\
    y = load 8 h a /\
    u = Mach (UPDATE r (lse_rs (lse_insn h p)) y) z c (WADD p 4) (if y = x then store 8 h a v else h) nf vf);

primrec lse_store:
  (!a v r z c p h nf vf. lse_store (Mach r z c p h nf vf) a v = Mach r z c p (store 8 h a v) nf vf);

define lse_write a v s = lse_store s a v;

define lse_try R W a s (interfere:mach -> mach) x v y t =
  (lse_cell R W a /\
   ?u i j. lse_observe s a x u /\ runs (lse_local R a) (lse_local W a) u i /\
           lse_commit (interfere i) a x v y j /\ runs (lse_local R a) (lse_local W a) j t);

datatype interference = Quiet | Race num num interference;

primrec lse_schedule:
  (lse_schedule Quiet <=> T) /\
  (!y w rest. lse_schedule (Race y w rest) <=> y < WORD /\ w < WORD /\ lse_schedule rest);

define lse_success R W a s interfere (P:num -> num -> mach -> bool) =
  (?x v t. lse_try R W a s interfere x v x t /\ P x v t);

primrec lse_runs:
  (!R W a s P. lse_runs Quiet R W a s P <=> lse_success R W a s (\i. i) P) /\
  (!y w rest R W a s P. lse_runs (Race y w rest) R W a s P <=>
    lse_success R W a s (lse_write a y) P \/
    (?x v t. ~(y = x) /\ lse_try R W a s (lse_write a y) x v y t /\
             lse_runs rest R W a (lse_write a w t) P));

define lse_frame sp need a (h:num -> num) (g:num -> num) =
  (!q. ~(sp <= q + need /\ q < sp) /\ ~(a <= q /\ q < a + 8) ==> g q = h q);

define lse_owner R W a sp need =
  (lse_cell R W a /\ (!q. a <= q /\ q < a + 8 ==> ~(sp <= q + need /\ q < sp)));

define lse_post need (E:num -> num -> num -> num -> bool) (r:num -> num) h x v t =
  at t (\k z c q g.
    q = r 30 /\ abi k r /\ k 0 = x /\ x < WORD /\ v < WORD /\ load 8 g (r 0) = v /\
    E x (r 1) (r 2) v /\ lse_frame (r 31) need (r 0) h g);
