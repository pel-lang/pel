inductive confined:
  (!(lo:num) (hi:num) (R:num -> bool) (W:num -> bool) (s:mach).
    confined lo hi R W s s) /\
  (!lo hi R W s t. lo <= place_of s ==> place_of s + 4 <= hi ==>
    confined lo hi R W (dstep s R W) t ==> confined lo hi R W s t);

define call_kept (r:num -> num) (u:num -> num) =
  !i. 16 <= i ==> ~(i = 30) ==> ~scratch i ==> u i = r i;

define called image entry pc R W r z c h nf vf post =
  (?delta. fetch h pc = Ext (Bl delta) /\ WADD pc delta = entry) /\
  pc + 4 < WORD /\ (pc + 4 < entry \/ entry + extent image <= pc + 4) /\
  dstep (Mach r z c pc h nf vf) R W = Mach (UPDATE r 30 (pc + 4)) z c entry h nf vf /\
  (?u z1 c1 m nf1 vf1.
    confined entry (entry + extent image) R W
      (Mach (UPDATE r 30 (pc + 4)) z c entry h nf vf)
      (Mach u z1 c1 (pc + 4) m nf1 vf1) /\
    call_kept r u /\ post u z1 c1 m nf1 vf1);

define to_next lo hi R W s post =
  ?u z c m nf vf. confined lo hi R W s (Mach u z c hi m nf vf) /\ post u z c m nf vf;

define ready_prefix R W p n m test =
  ordinary p n m /\ permits R p n /\ permits W p n /\
  (!j. j < n ==> test (m (p + j)));

define traversal a x pc b y next test (effect:(num -> num) -> (num -> num) -> num -> (num -> num) -> bool) R W r z c h nf vf =
  called a x pc R W r z c h nf vf (\u z1 c1 m nf1 vf1.
    u 0 <= r 1 /\ ready_prefix R W (r 0) (u 0) m test /\
    to_next (pc + 4) next R W (Mach u z1 c1 (pc + 4) m nf1 vf1) (\v z2 c2 n nf2 vf2.
      v 0 = r 0 /\ v 1 = u 0 /\ n = m /\ call_kept u v /\
      called b y next R W v z2 c2 n nf2 vf2 (\w z3 c3 t nf3 vf3.
        w 0 = u 0 /\ call_kept r w /\ effect r h (w 0) t)));

primrec regions_join:
  (!y. regions_join End y = y) /\
  (!b x y. regions_join (Byte b x) y = Byte b (regions_join x y));
