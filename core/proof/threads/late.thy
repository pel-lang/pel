datatype note = Note num (num -> bool) (num -> num);

primrec writer: (!i (D:num -> bool) (m:num -> num). writer (Note i D m) = i);
primrec spans: (!i (D:num -> bool) (m:num -> num). spans (Note i D m) = D);
primrec carries: (!i (D:num -> bool) (m:num -> num). carries (Note i D m) = m);

datatype self = Self mach (num -> num) num num num num num (num -> bool);

primrec core: (!s e rf wf rp wp g o. core (Self s e rf wf rp wp g o) = s);
primrec seen: (!s e rf wf rp wp g o. seen (Self s e rf wf rp wp g o) = e);
primrec rfloor: (!s e rf wf rp wp g o. rfloor (Self s e rf wf rp wp g o) = rf);
primrec wfloor: (!s e rf wf rp wp g o. wfloor (Self s e rf wf rp wp g o) = wf);
primrec rpast: (!s e rf wf rp wp g o. rpast (Self s e rf wf rp wp g o) = rp);
primrec wpast: (!s e rf wf rp wp g o. wpast (Self s e rf wf rp wp g o) = wp);
primrec strong: (!s e rf wf rp wp g o. strong (Self s e rf wf rp wp g o) = g);
primrec owed: (!s e rf wf rp wp g o. owed (Self s e rf wf rp wp g o) = o);

primrec bank: (!r z c p h nf vf. bank (Mach r z c p h nf vf) = r);
primrec counter: (!r z c p h nf vf. counter (Mach r z c p h nf vf) = p);

define anywhere = \q:num. T;

define spare q = \x:num. ~(x = q);

define asks_read f s q = ~(step s f (spare q) anywhere = step s f anywhere anywhere);

define asks_write f s q = ~(step s f anywhere (spare q) = step s f anywhere anywhere);

define sight M (h:num -> num) (at:num -> num) = \q. if at q = 0 then h q else carries (M (at q)) q;

define may_read M n floor old (at:num -> num) q =
  ((at q = 0 \/ at q <= n /\ spans (M (at q)) q) /\
   (!t. at q < t /\ t <= n /\ (t <= floor \/ t <= old q) ==> ~spans (M t) q));

define foreign M (i:num) t = (~(t = 0) /\ ~(writer (M t) = i));

define rises a b =
  (rfloor a <= rfloor b /\ wfloor a <= wfloor b /\ rpast a <= rpast b /\ wpast a <= wpast b /\ strong a <= strong b);

define plain f h i M n a b =
  ?at to.
    core b = shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) /\
    (!q. asks_read f (core a) q ==>
      may_read M n (rfloor a) (seen a) at q /\ (foreign M i (at q) ==> at q <= rpast b) /\
      seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)) /\
    (!q. asks_write f (core a) q ==>
      owed a (to q) /\ spans (M (to q)) = (\x. x = q) /\
      carries (M (to q)) q = memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q /\
      wfloor a < to q /\ seen a q < to q /\ to q <= wpast b /\ seen b q = to q) /\
    (!q. ~asks_read f (core a) q /\ ~asks_write f (core a) q ==> seen b q = seen a q) /\
    rises a b /\
    owed b = (\t. owed a t /\ ~(?q. asks_write f (core a) q /\ to q = t));

define cell w a q = (a <= q /\ q < a + w);

define cell_ok w a = ((w = 4 \/ w = 8) /\ MOD a w = 0 /\ a + w <= WORD);

define whole M w a (at:num -> num) =
  !p q. cell w a p /\ cell w a q /\ ~(at p = 0) /\ spans (M (at p)) q ==> at p <= at q;

primrec gain: (!d x r z c p h nf vf. gain (Mach r z c p h nf vf) d x = Mach (aput 1 r d x) z c (WADD p 4) h nf vf);

primrec pass: (!r z c p h nf vf. pass (Mach r z c p h nf vf) = Mach r z c (WADD p 4) h nf vf);

define spot w a q x y = if cell w a q then x else y;

define looks w g d h i M n a b p at =
  (cell_ok w p /\ whole M w p at /\
   (!q. cell w p q ==>
     may_read M n (rfloor a) (seen a) at q /\ (g ==> may_read M n (strong a) (seen a) at q) /\
     (foreign M i (at q) /\ d ==> at q <= rpast b)));

define bars w M i b p (at:num -> num) =
  !q. cell w p q /\ foreign M i (at q) ==> at q <= rfloor b /\ at q <= wfloor b;

define sees w p a b (at:num -> num) =
  !q. (cell w p q ==> seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)) /\
      (~cell w p q ==> seen b q = seen a q);

define load_first w k t n h i M len a b =
  ?at. looks w (k = 2) T h i M len a b (bank (core a) n) at /\
    (~(k = 0) ==> bars w M i b (bank (core a) n) at) /\
    (k = 2 ==> strong a <= rfloor b /\ strong a <= wfloor b) /\
    core b = gain (core a) t (load w (sight M h at) (bank (core a) n)) /\
    sees w (bank (core a) n) a b at /\ rises a b /\ owed b = owed a;

define puts w p (v:num) m = !q. cell w p q ==> m q = store w (\x. 0) p v q;

define lands w l p a b to =
  (wfloor a < to /\ (!q. cell w p q ==> seen a q < to) /\ to <= wpast b /\
   (!q. seen b q = spot w p q to (seen a q)) /\
   (l ==> rpast a < to /\ wpast a < to /\ to <= strong b));

define leaves w l i p v M n a b to N k =
  if l then ?m. puts w p v m /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note i (cell w p) m) /\ k = n + 1 /\ owed b = owed a
  else owed a to /\ spans (M to) = cell w p /\ puts w p v (carries (M to)) /\ N = M /\ k = n /\
       owed b = (\t. owed a t /\ ~(t = to));

define store_last w l t n i M len a b N k =
  ?to. cell_ok w (bank (core a) n) /\ lands w l (bank (core a) n) a b to /\
    leaves w l i (bank (core a) n) (aget 1 (bank (core a)) t) M len a b to N k /\
    core b = pass (core a) /\ rises a b;

define fence d a b =
  (core b = pass (core a) /\ seen b = seen a /\ rises a b /\ owed b = owed a /\
   (d = 0 \/ d = 1 ==> rpast a <= rfloor b /\ rpast a <= wfloor b) /\
   (d = 0 ==> wpast a <= rfloor b /\ wpast a <= wfloor b) /\
   (d = 2 ==> wpast a <= wfloor b));

define change k old s (v:num) = if k = 0 then v else if k = 1 then old + v else v;

define swap w k g l s t n h i M len a b N e =
  ?at to. looks w (g /\ ~(t = 31)) (~(t = 31)) h i M len a b (bank (core a) n) at /\
    (g /\ ~(t = 31) ==> bars w M i b (bank (core a) n) at /\ strong a <= rfloor b /\ strong a <= wfloor b) /\
    (g /\ l /\ ~(t = 31) ==> to <= rfloor b /\ to <= wfloor b) /\
    (!q u. cell w (bank (core a) n) q /\ at q < u /\ u < to ==> ~spans (M u) q) /\
    (!q. cell w (bank (core a) n) q ==> at q < to) /\
    (k = 2 ==> load w (sight M h at) (bank (core a) n) = MOD (aget 1 (bank (core a)) t) (pow2 (8 * w))) /\
    lands w l (bank (core a) n) a b to /\
    leaves w l i (bank (core a) n)
      (change k (load w (sight M h at) (bank (core a) n)) s (aget 1 (bank (core a)) s)) M len a b to N e /\
    core b = gain (core a) t (load w (sight M h at) (bank (core a) n)) /\ rises a b;

define refused solo w g t n h i M len a b =
  ?at. looks w (g /\ ~(t = 31)) (~(t = 31)) h i M len a b (bank (core a) n) at /\
    (g /\ ~(t = 31) ==> bars w M i b (bank (core a) n) at /\ strong a <= rfloor b /\ strong a <= wfloor b) /\
    (solo \/ ~(load w (sight M h at) (bank (core a) n) = MOD (aget 1 (bank (core a)) t) (pow2 (8 * w)))) /\
    core b = gain (core a) t (load w (sight M h at) (bank (core a) n)) /\
    sees w (bank (core a) n) a b at /\ rises a b /\ owed b = owed a;

define below w a q = (q < a /\ a <= q + w);

define call keeps back w M a b =
  ?to.
    core b = shed (core b) /\ (!d. keeps d ==> bank (core b) d = bank (core a) d) /\
    counter (core b) = (if back then bank (core a) 30 else WADD (counter (core a)) 4) /\
    (!q. seen b q = seen a q \/
      below w (bank (core a) 31) q /\ owed a (to q) /\ spans (M (to q)) = (\x. x = q) /\ carries (M (to q)) q < 256 /\
      wfloor a < to q /\ seen a q < to q /\ to q <= wpast b /\ seen b q = to q) /\
    rises a b /\
    owed b = (\t. owed a t /\ ~(?q. ~(seen b q = seen a q) /\ to q = t));

datatype act = Rest | Quiet | Call (num -> bool) bool num | First num num num num | Last num bool num num | Fence num |
  Swap num num bool bool num num num;

primrec does:
  (!o f h i M n a b N k. does Rest o f h i M n a b N k <=> F) /\
  (!o f h i M n a b N k. does Quiet o f h i M n a b N k <=> plain f h i M n a b /\ N = M /\ k = n) /\
  (!keeps back w o f h i M n a b N k. does (Call keeps back w) o f h i M n a b N k <=>
    call keeps back w M a b /\ N = M /\ k = n) /\
  (!w d t x o f h i M n a b N k. does (First w d t x) o f h i M n a b N k <=>
    load_first w d t x h i M n a b /\ N = M /\ k = n) /\
  (!w l t x o f h i M n a b N k. does (Last w l t x) o f h i M n a b N k <=> store_last w l t x i M n a b N k) /\
  (!d o f h i M n a b N k. does (Fence d) o f h i M n a b N k <=> fence d a b /\ N = M /\ k = n) /\
  (!w d g l s t x o f h i M n a b N k. does (Swap w d g l s t x) o f h i M n a b N k <=>
    swap w d g l s t x h i M n a b N k \/ d = 2 /\ refused o w g t x h i M n a b /\ N = M /\ k = n);

define moves solo f (act:num -> act) h i M n a b N k = does (act (counter (core a))) solo f h i M n a b N k;

define intends i a M (n:num) b N =
  ?D m. N = UPDATE M (n + 1) (Note i D m) /\
    core b = core a /\ seen b = seen a /\ rfloor b = rfloor a /\ wfloor b = wfloor a /\
    rpast b = rpast a /\ wpast b = wpast a /\ strong b = strong a /\
    owed b = (\t. owed a t \/ t = n + 1);

inductive alone:
  (!(f:num -> instr) (act:num -> act) (h:num -> num) (i:num) (a:self) (M:num -> note) (n:num).
    alone f act h i a M n a M n) /\
  (!f act h i a M n b L l c N k. moves T f act h i M n a b L l ==>
    alone f act h i b L l c N k ==> alone f act h i a M n c N k) /\
  (!f act h i a M n b L c N k. intends i a M n b L ==>
    alone f act h i b L (n + 1) c N k ==> alone f act h i a M n c N k);

define honest f act h i a M n = ?b N k. alone f act h i a M n b N k /\ (!t. ~owed b t);

inductive late:
  (!(f:num -> instr) (act:num -> act) (h:num -> num) (c:num) (X:num -> self) (M:num -> note) (n:num).
    late f act h c X M n X M n) /\
  (!f act h c X M n i b L l Y N k. i < c ==> moves F f act h i M n (X i) b L l ==> honest f act h i b L l ==>
    late f act h c (UPDATE X i b) L l Y N k ==> late f act h c X M n Y N k) /\
  (!f act h c X M n i b L Y N k. i < c ==> intends i (X i) M n b L ==> honest f act h i b L (n + 1) ==>
    late f act h c (UPDATE X i b) L (n + 1) Y N k ==> late f act h c X M n Y N k);
