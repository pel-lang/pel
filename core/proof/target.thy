define scratch i = 64 <= i /\ (i < 192 \/ 320 <= i /\ i < 576);

primrec observed:
  (!r z c p h nf vf preserve_from (entry:num -> num) v (result:num -> num).
    observed (Mach r z c p h nf vf) preserve_from entry v result <=>
      p = entry 30 /\ r 0 = v /\ h = result /\
      (!i. preserve_from <= i ==> ~scratch i ==> r i = entry i));

primrec extent: extent End = 0 /\ (!n xs. extent (Byte n xs) = extent xs + 1);

define conforms (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    ?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
        runs R W (Mach r z c p h nf vf) t /\ effect r h t;

define permits R base count = !i. i < count ==> R (base + i);

define ordinary base count (h:num -> num) =
  base + count < WORD /\ (!i. i < count ==> h (base + i) < 256);

define separate p n q m = n = 0 \/ m = 0 \/ p + n <= q \/ q + m <= p;

define promises preserve_from laws r h t =
  ?v m. observed t preserve_from r v m /\ laws r h v m;

define invocation image R W (r:num -> num) z c p (h:num -> num) nf vf t =
  aligned p /\ loaded image h p /\ p + extent image < WORD /\
  untouched W p (p + extent image) /\ (r 30 < p \/ p + extent image <= r 30) /\
  reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
  step t (within p (p + extent image) (fetch h)) R W = t;

define certified preserve_from inputs effects laws image =
  conforms inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image /\
  (!R W r z c p h nf vf t.
    invocation image R W r z c p h nf vf t ==> inputs R W r h ==>
    runs R W (Mach r z c p h nf vf) t /\ effects r h t /\ promises preserve_from laws r h t);

define framed (writable:num -> bool) (before:num -> num) (after:num -> num) =
  !x. ~writable x ==> after x = before x;

define viable (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) =
  ?r h. inputs (\i. T) (\i. T) r h;

define complete preserve_from inputs laws image =
  viable inputs /\
  certified preserve_from inputs (\r h t. T) laws image;

define readable_image R p image = permits R p (extent image);

define conforms_data (allowed:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool)
    (effect:(num -> num) -> (num -> num) -> mach -> bool) image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    allowed R W r h ==>
    ?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) t /\
        runs R W (Mach r z c p h nf vf) t /\ effect r h t;

define certified_data preserve_from inputs effects laws image =
  conforms_data inputs (\r h t. effects r h t /\ promises preserve_from laws r h t) image /\
  (!R W r z c p h nf vf t.
    invocation image R W r z c p h nf vf t ==> readable_image R p image ==> inputs R W r h ==>
    runs R W (Mach r z c p h nf vf) t /\ effects r h t /\ promises preserve_from laws r h t);

define complete_data preserve_from inputs effects laws image =
  viable inputs /\
  certified_data preserve_from inputs effects laws image;

primrec place_of: (!(r:num -> num) z c p (h:num -> num) nf vf. place_of (Mach r z c p h nf vf) = p);

primrec stack_top: (!(r:num -> num) z c p (h:num -> num) nf vf. stack_top (Mach r z c p h nf vf) = r 31);

primrec stirred: (!(r:num -> num) z c p (h:num -> num) (lo:num) (g:num -> num) nf vf.
  stirred (Mach r z c p h nf vf) lo g = Mach r z c p (\x. if lo <= x /\ x < r 31 then g x else h x) nf vf);

define disturbed R W lo (g:num -> num -> num) (k:num -> mach) =
  !n. k (SUC n) = dstep (stirred (k n) lo (g n)) R W;

define agrees lo top s t =
  ?r z c p h g nf vf. s = Mach r z c p h nf vf /\ t = Mach r z c p g nf vf /\ (!q. ~(lo <= q /\ q < top) ==> g q = h q);

define covered preserve_from (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) effects laws room image =
  !R W (r:num -> num) z c p (h:num -> num) nf vf lo g k.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    inputs R W r h ==>
    lo + room <= r 31 ==> (!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q) ==>
    (!n q. g n q < 256) ==>
    k 0 = Mach r z c p h nf vf ==> disturbed R W lo g k ==>
    ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
      (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\
      agrees lo (r 31) t (k n) /\ effects r h t /\ promises preserve_from laws r h t;

define covered_at p preserve_from (inputs:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> bool) effects laws room image =
  !R W (r:num -> num) z c (h:num -> num) nf vf lo g k.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    inputs R W r h ==>
    lo + room <= r 31 ==> (!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q) ==>
    (!n q. g n q < 256) ==>
    k 0 = Mach r z c p h nf vf ==> disturbed R W lo g k ==>
    ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
      (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\
      agrees lo (r 31) t (k n) /\ effects r h t /\ promises preserve_from laws r h t;

define constant_at a bytes (R:num -> bool) (W:num -> bool) (h:num -> num) =
  a + extent bytes < WORD /\ loaded bytes h a /\ permits R a (extent bytes) /\ untouched W a (a + extent bytes);

define byte_in base length x = base <= x /\ x < base + length;

define same_bytes (a:num -> num) x n (b:num -> num) y m =
  if n = m /\ (!k. k < n ==> a (x + k) = b (y + k)) then 1 else 0;

define visited (seed:num -> (num -> num) -> (num -> num) -> bool)
    (edge:num -> (num -> num) -> (num -> num) -> num -> (num -> num) -> (num -> num) -> bool) i a m =
  !P. (!k u h. seed k u h ==> P k u h) ==>
    (!k u h j b n. P k u h ==> edge k u h j b n ==> P j b n) ==> P i a m;

define tracked seed edge inv i a m = visited seed edge i a m /\ inv i a m;

define live allowed h m =
  framed allowed h m /\ (!x. m x = h x \/ m x < 256);
