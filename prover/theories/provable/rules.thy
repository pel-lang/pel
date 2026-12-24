datatype hol =
    Prim num | Made num hol hol
  | Tnil | Tcons hol hol
  | Tyvar num | Tyapp hol hol | Arrow hol hol
  | Bound num hol | Free num hol | Con num hol hol | Comb hol hol | Lam hol hol;

define Bool = Tyapp (Prim 0) Tnil;

define Ind = Tyapp (Prim 1) Tnil;

primrec domain:
  (!n. domain (Prim n) = Tnil) /\
  (!n p v. domain (Made n p v) = Tnil) /\
  (domain Tnil = Tnil) /\
  (!a l. domain (Tcons a l) = Tnil) /\
  (!n. domain (Tyvar n) = Tnil) /\
  (!c l. domain (Tyapp c l) = Tnil) /\
  (!a b. domain (Arrow a b) = a) /\
  (!i a. domain (Bound i a) = Tnil) /\
  (!n a. domain (Free n a) = Tnil) /\
  (!r c a. domain (Con r c a) = Tnil) /\
  (!f x. domain (Comb f x) = Tnil) /\
  (!a b. domain (Lam a b) = Tnil);

primrec range:
  (!n. range (Prim n) = Tnil) /\
  (!n p v. range (Made n p v) = Tnil) /\
  (range Tnil = Tnil) /\
  (!a l. range (Tcons a l) = Tnil) /\
  (!n. range (Tyvar n) = Tnil) /\
  (!c l. range (Tyapp c l) = Tnil) /\
  (!a b. range (Arrow a b) = b) /\
  (!i a. range (Bound i a) = Tnil) /\
  (!n a. range (Free n a) = Tnil) /\
  (!r c a. range (Con r c a) = Tnil) /\
  (!f x. range (Comb f x) = Tnil) /\
  (!a b. range (Lam a b) = Tnil);

primrec typeof:
  (!n. typeof (Prim n) = Tnil) /\
  (!n p v. typeof (Made n p v) = Tnil) /\
  (typeof Tnil = Tnil) /\
  (!a l. typeof (Tcons a l) = Tnil) /\
  (!n. typeof (Tyvar n) = Tnil) /\
  (!c l. typeof (Tyapp c l) = Tnil) /\
  (!a b. typeof (Arrow a b) = Tnil) /\
  (!i a. typeof (Bound i a) = a) /\
  (!n a. typeof (Free n a) = a) /\
  (!r c a. typeof (Con r c a) = a) /\
  (!f x. typeof (Comb f x) = range (typeof f)) /\
  (!a b. typeof (Lam a b) = Arrow a (typeof b));

primrec bounds:
  (!n d t. bounds (Prim n) d t <=> T) /\
  (!n p v d t. bounds (Made n p v) d t <=> T) /\
  (!d t. bounds Tnil d t <=> T) /\
  (!a l d t. bounds (Tcons a l) d t <=> T) /\
  (!n d t. bounds (Tyvar n) d t <=> T) /\
  (!c l d t. bounds (Tyapp c l) d t <=> T) /\
  (!a b d t. bounds (Arrow a b) d t <=> T) /\
  (!i a d t. bounds (Bound i a) d t <=> (i = d ==> a = t)) /\
  (!n a d t. bounds (Free n a) d t <=> T) /\
  (!r c a d t. bounds (Con r c a) d t <=> T) /\
  (!f x d t. bounds (Comb f x) d t <=> bounds f d t /\ bounds x d t) /\
  (!a b d t. bounds (Lam a b) d t <=> bounds b (d + 1) t);

primrec sorted:
  (!n s. sorted (Prim n) s <=> F) /\
  (!n p v s. sorted (Made n p v) s <=> F) /\
  (!s. sorted Tnil s <=> s = 1) /\
  (!a l s. sorted (Tcons a l) s <=> s = 1 /\ sorted a 0 /\ sorted l 1) /\
  (!n s. sorted (Tyvar n) s <=> s = 0) /\
  (!c l s. sorted (Tyapp c l) s <=> s = 0 /\ sorted l 1) /\
  (!a b s. sorted (Arrow a b) s <=> s = 0 /\ sorted a 0 /\ sorted b 0) /\
  (!i a s. sorted (Bound i a) s <=> s = 2 /\ sorted a 0) /\
  (!n a s. sorted (Free n a) s <=> s = 2 /\ sorted a 0) /\
  (!r c a s. sorted (Con r c a) s <=> s = 2 /\ sorted a 0) /\
  (!f x s. sorted (Comb f x) s <=> s = 2 /\ sorted f 2 /\ sorted x 2 /\ typeof f = Arrow (typeof x) (range (typeof f))) /\
  (!a b s. sorted (Lam a b) s <=> s = 2 /\ sorted a 0 /\ sorted b 2 /\ bounds b 0 a);

primrec below:
  (!n d. below (Prim n) d <=> T) /\
  (!n p v d. below (Made n p v) d <=> T) /\
  (!d. below Tnil d <=> T) /\
  (!a l d. below (Tcons a l) d <=> T) /\
  (!n d. below (Tyvar n) d <=> T) /\
  (!c l d. below (Tyapp c l) d <=> T) /\
  (!a b d. below (Arrow a b) d <=> T) /\
  (!i a d. below (Bound i a) d <=> i < d) /\
  (!n a d. below (Free n a) d <=> T) /\
  (!r c a d. below (Con r c a) d <=> T) /\
  (!f x d. below (Comb f x) d <=> below f d /\ below x d) /\
  (!a b d. below (Lam a b) d <=> below b (d + 1));

define term t = (sorted t 2 /\ below t 0);

define prop p = (term p /\ typeof p = Bool);

primrec bind:
  (!n x d. bind (Prim n) x d = Prim n) /\
  (!n p v x d. bind (Made n p v) x d = Made n p v) /\
  (!x d. bind Tnil x d = Tnil) /\
  (!a l x d. bind (Tcons a l) x d = Tcons a l) /\
  (!n x d. bind (Tyvar n) x d = Tyvar n) /\
  (!c l x d. bind (Tyapp c l) x d = Tyapp c l) /\
  (!a b x d. bind (Arrow a b) x d = Arrow a b) /\
  (!i a x d. bind (Bound i a) x d = Bound i a) /\
  (!n a x d. bind (Free n a) x d = (if Free n a = x then Bound d a else Free n a)) /\
  (!r c a x d. bind (Con r c a) x d = Con r c a) /\
  (!f s x d. bind (Comb f s) x d = Comb (bind f x d) (bind s x d)) /\
  (!a b x d. bind (Lam a b) x d = Lam a (bind b x (d + 1)));

primrec fill:
  (!n s d. fill (Prim n) s d = Prim n) /\
  (!n p v s d. fill (Made n p v) s d = Made n p v) /\
  (!s d. fill Tnil s d = Tnil) /\
  (!a l s d. fill (Tcons a l) s d = Tcons a l) /\
  (!n s d. fill (Tyvar n) s d = Tyvar n) /\
  (!c l s d. fill (Tyapp c l) s d = Tyapp c l) /\
  (!a b s d. fill (Arrow a b) s d = Arrow a b) /\
  (!i a s d. fill (Bound i a) s d = (if i = d then s else Bound i a)) /\
  (!n a s d. fill (Free n a) s d = Free n a) /\
  (!r c a s d. fill (Con r c a) s d = Con r c a) /\
  (!f x s d. fill (Comb f x) s d = Comb (fill f s d) (fill x s d)) /\
  (!a b s d. fill (Lam a b) s d = Lam a (fill b s (d + 1)));

primrec free:
  (!n x. free (Prim n) x <=> F) /\
  (!n p v x. free (Made n p v) x <=> F) /\
  (!x. free Tnil x <=> F) /\
  (!a l x. free (Tcons a l) x <=> F) /\
  (!n x. free (Tyvar n) x <=> F) /\
  (!c l x. free (Tyapp c l) x <=> F) /\
  (!a b x. free (Arrow a b) x <=> F) /\
  (!i a x. free (Bound i a) x <=> F) /\
  (!n a x. free (Free n a) x <=> Free n a = x) /\
  (!r c a x. free (Con r c a) x <=> F) /\
  (!f s x. free (Comb f s) x <=> free f x \/ free s x) /\
  (!a b x. free (Lam a b) x <=> free b x);

primrec tyfree:
  (!n x. tyfree (Prim n) x <=> F) /\
  (!n p v x. tyfree (Made n p v) x <=> F) /\
  (!x. tyfree Tnil x <=> F) /\
  (!a l x. tyfree (Tcons a l) x <=> tyfree a x \/ tyfree l x) /\
  (!n x. tyfree (Tyvar n) x <=> n = x) /\
  (!c l x. tyfree (Tyapp c l) x <=> tyfree l x) /\
  (!a b x. tyfree (Arrow a b) x <=> tyfree a x \/ tyfree b x) /\
  (!i a x. tyfree (Bound i a) x <=> tyfree a x) /\
  (!n a x. tyfree (Free n a) x <=> tyfree a x) /\
  (!r c a x. tyfree (Con r c a) x <=> tyfree a x) /\
  (!f s x. tyfree (Comb f s) x <=> tyfree f x \/ tyfree s x) /\
  (!a b x. tyfree (Lam a b) x <=> tyfree a x \/ tyfree b x);

primrec inst:
  (!n (m:hol -> hol). inst (Prim n) m = Prim n) /\
  (!n p v (m:hol -> hol). inst (Made n p v) m = Made n p v) /\
  (!(m:hol -> hol). inst Tnil m = Tnil) /\
  (!a l (m:hol -> hol). inst (Tcons a l) m = Tcons a l) /\
  (!n (m:hol -> hol). inst (Tyvar n) m = Tyvar n) /\
  (!c l (m:hol -> hol). inst (Tyapp c l) m = Tyapp c l) /\
  (!a b (m:hol -> hol). inst (Arrow a b) m = Arrow a b) /\
  (!i a (m:hol -> hol). inst (Bound i a) m = Bound i a) /\
  (!n a (m:hol -> hol). inst (Free n a) m = m (Free n a)) /\
  (!r c a (m:hol -> hol). inst (Con r c a) m = Con r c a) /\
  (!f s (m:hol -> hol). inst (Comb f s) m = Comb (inst f m) (inst s m)) /\
  (!a b (m:hol -> hol). inst (Lam a b) m = Lam a (inst b m));

primrec retype:
  (!n (m:hol -> hol). retype (Prim n) m = Prim n) /\
  (!n p v (m:hol -> hol). retype (Made n p v) m = Made n p v) /\
  (!(m:hol -> hol). retype Tnil m = Tnil) /\
  (!a l (m:hol -> hol). retype (Tcons a l) m = Tcons (retype a m) (retype l m)) /\
  (!n (m:hol -> hol). retype (Tyvar n) m = m (Tyvar n)) /\
  (!c l (m:hol -> hol). retype (Tyapp c l) m = Tyapp c (retype l m)) /\
  (!a b (m:hol -> hol). retype (Arrow a b) m = Arrow (retype a m) (retype b m)) /\
  (!i a (m:hol -> hol). retype (Bound i a) m = Bound i (retype a m)) /\
  (!n a (m:hol -> hol). retype (Free n a) m = Free n (retype a m)) /\
  (!r c a (m:hol -> hol). retype (Con r c a) m = Con r c (retype a m)) /\
  (!f s (m:hol -> hol). retype (Comb f s) m = Comb (retype f m) (retype s m)) /\
  (!a b (m:hol -> hol). retype (Lam a b) m = Lam (retype a m) (retype b m));

define eq a b = Comb (Comb (Con 0 (Prim 0) (Arrow (typeof a) (Arrow (typeof a) Bool))) a) b;

define select p = Comb (Con 0 (Prim 1) (Arrow (typeof p) (domain (typeof p)))) p;

define Suc = Con 0 (Prim 2) (Arrow Ind Ind);

define Zero = Con 0 (Prim 3) Ind;

define absof n p w v = Con 2 (Made n (Comb p w) v) (Arrow (typeof w) (Tyapp (Made n (Comb p w) v) v));

define repof n p w v = Con 3 (Made n (Comb p w) v) (Arrow (Tyapp (Made n (Comb p w) v) v) (typeof w));

inductive provable:
  (!(G:hol -> bool) p. G p /\ prop p ==> provable G p) /\
  (!(G:hol -> bool) (H:hol -> bool) p. provable G p /\ (!h. G h ==> H h) ==> provable H p) /\
  (!(G:hol -> bool) a. prop (eq a a) ==> provable G (eq a a)) /\
  (!(G:hol -> bool) a b c. provable G (eq a b) /\ provable G (eq b c) ==> provable G (eq a c)) /\
  (!(G:hol -> bool) f g a b. provable G (eq f g) /\ provable G (eq a b) /\ prop (eq (Comb f a) (Comb g b)) ==>
    provable G (eq (Comb f a) (Comb g b))) /\
  (!(G:hol -> bool) n t a b. provable G (eq a b) /\ sorted t 0 /\ (!h. G h ==> ~free h (Free n t)) ==>
    provable G (eq (Lam t (bind a (Free n t) 0)) (Lam t (bind b (Free n t) 0)))) /\
  (!(G:hol -> bool) t a b. prop (eq (Comb (Lam t a) b) (fill a b 0)) ==> provable G (eq (Comb (Lam t a) b) (fill a b 0))) /\
  (!(G:hol -> bool) p q. provable G (eq p q) /\ provable G p ==> provable G q) /\
  (!(G:hol -> bool) p q. provable (\h. G h \/ h = q) p /\ provable (\h. G h \/ h = p) q ==> provable G (eq p q)) /\
  (!(G:hol -> bool) (H:hol -> bool) p (m:hol -> hol). provable G p /\ (!h. G h ==> H (inst h m)) /\
    (!n t. sorted t 0 ==> term (m (Free n t)) /\ typeof (m (Free n t)) = t) ==> provable H (inst p m)) /\
  (!(G:hol -> bool) (H:hol -> bool) p (m:hol -> hol). provable G p /\ (!h. G h ==> H (retype h m)) /\
    (!n. sorted (m (Tyvar n)) 0) ==> provable H (retype p m)) /\
  (!(G:hol -> bool) t. prop (eq (Con 1 t (typeof t)) t) /\ (!x. ~free t x) /\ (!x. tyfree t x ==> tyfree (typeof t) x) ==>
    provable G (eq (Con 1 t (typeof t)) t)) /\
  (!(G:hol -> bool) n p w v a. provable (\h. F) (Comb p w) /\ (!x. ~free p x) /\ (!x. tyfree p x ==> tyfree v x) /\
    prop (eq (Comb (absof n p w v) (Comb (repof n p w v) a)) a) ==>
    provable G (eq (Comb (absof n p w v) (Comb (repof n p w v) a)) a)) /\
  (!(G:hol -> bool) n p w v a. provable (\h. F) (Comb p w) /\ (!x. ~free p x) /\ (!x. tyfree p x ==> tyfree v x) /\
    prop (eq (Comb p a) (eq (Comb (repof n p w v) (Comb (absof n p w v) a)) a)) ==>
    provable G (eq (Comb p a) (eq (Comb (repof n p w v) (Comb (absof n p w v) a)) a))) /\
  (!(G:hol -> bool) t f. prop (eq (Lam t (Comb f (Bound 0 t))) f) ==> provable G (eq (Lam t (Comb f (Bound 0 t))) f)) /\
  (!(G:hol -> bool) p a. provable G (Comb p a) ==> provable G (Comb p (select p))) /\
  (!(G:hol -> bool) a b. provable G (eq (Comb Suc a) (Comb Suc b)) ==> provable G (eq a b)) /\
  (!(G:hol -> bool) a p. provable G (eq (Comb Suc a) Zero) /\ prop p ==> provable G p);
