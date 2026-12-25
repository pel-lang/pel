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

define starts (s:num -> num) x = (x = 0 \/ ?y. x = y + 1 /\ s y = 10);

define wide (s:num -> num) p n = ((!i. i < n ==> 32 < s (p + i)) /\ ~(32 < s (p + n)));

primrec says:
  (!(s:num -> num) p. says End s p <=> ~(32 < s p)) /\
  (!c w (s:num -> num) p. says (Byte c w) s p <=> s p = c /\ says w s (p + 1));

define same_word (s:num -> num) p q = (?n. wide s p n /\ wide s q n /\ !i. i < n ==> s (p + i) = s (q + i));

theorem place_exists: ?f. (!(s:num -> num) (x:num) p. f 0 s x p <=> p = x) /\
  (!k s x p. f (SUC k) s x p <=> ?q n. f k s x q /\ wide s q n /\ s (q + n) = 32 /\ p = q + n + 1 /\ 32 < s p)
proof
  use num_rec "\(s:num -> num) (x:num) (p:num). p = x" "\(g:(num -> num) -> num -> num -> bool) (k:num) (s:num -> num) x p. ?q n. g s x q /\ wide s q n /\ s (q + n) = 32 /\ p = q + n + 1 /\ 32 < s p"
  exists "g"; simp
qed

specify place_def place place_exists;

define closes_at (s:num -> num) x k = (?p n. place k s x p /\ wide s p n /\ s (p + n) = 10);

theorem decimal_exists: ?f. (!(s:num -> num) (p:num). f 0 s p = 0) /\ (!n s p. f (SUC n) s p = f n s p * 10 + DIFF (s (p + n)) 48)
proof
  use num_rec "\(s:num -> num) (p:num). 0" "\(g:(num -> num) -> num -> num) (n:num) (s:num -> num) p. g s p * 10 + DIFF (s (p + n)) 48"
  exists "g"; simp
qed

specify decimal_def decimal decimal_exists;

define number_at (s:num -> num) x k v = (?p n. place k s x p /\ wide s p n /\ (!i. i < n ==> 48 <= s (p + i) /\ s (p + i) <= 57) /\ v = decimal n s p);

define is_type (s:num -> num) x = (says (Byte 116 (Byte 118 End)) s x \/ says (Byte 116 (Byte 97 End)) s x);

define is_term (s:num -> num) x = (says (Byte 118 End) s x \/ says (Byte 99 End) s x \/ says (Byte 98 End) s x \/ says (Byte 97 End) s x \/ says (Byte 108 End) s x);

define opens (s:num -> num) x =
  (starts s x /\ (says (Byte 98 (Byte 101 (Byte 103 (Byte 105 (Byte 110 End))))) s x \/
    says (Byte 112 (Byte 101 (Byte 108 (Byte 45 (Byte 104 (Byte 111 (Byte 108 (Byte 45 (Byte 52 End))))))))) s x));

theorem before_exists: ?f. (!(c:(num -> num) -> num -> bool) (s:num -> num). f 0 c s = 0) /\
  (!x c s. f (SUC x) c s = (if opens s x then 0 else if starts s x /\ c s x then f x c s + 1 else f x c s))
proof
  use num_rec "\(c:(num -> num) -> num -> bool) (s:num -> num). 0" "\(g:((num -> num) -> num -> bool) -> (num -> num) -> num) (x:num) (c:(num -> num) -> num -> bool) (s:num -> num). if opens s x then 0 else if starts s x /\ c s x then g c s + 1 else g c s"
  exists "g"; simp
qed

specify before_def before before_exists;

define refers c (s:num -> num) x k q =
  (?v. number_at s x k v /\ q < x /\ starts s q /\ c s q /\ before q c s = v /\ !y. q < y /\ y < x ==> ~opens s y);

define naming (s:num -> num) (m:num -> num) = (!p q. m p = m q <=> same_word s p q);

define named_by (s:num -> num) x k y j = (?p q. place k s x p /\ place j s y q /\ same_word s p q);

define earlier (s:num -> num) p q =
  (?n. (!i. i < n ==> 32 < s (p + i) /\ s (p + i) = s (q + i)) /\ (~(32 < s (p + n)) /\ 32 < s (q + n) \/ 32 < s (p + n) /\ s (p + n) < s (q + n)));

inductive ordered:
  (!(s:num -> num) (m:num -> num). ordered s m Tnil) /\
  (!(s:num -> num) (m:num -> num) p. ordered s m (Tcons (Tyvar (m p)) Tnil)) /\
  (!(s:num -> num) (m:num -> num) p q l. ordered s m (Tcons (Tyvar (m q)) l) /\ earlier s p q ==> ordered s m (Tcons (Tyvar (m p)) (Tcons (Tyvar (m q)) l)));

define line_of_kind w (s:num -> num) x = (starts s x /\ says w s x);

define parameters (s:num -> num) (m:num -> num) f v = (ordered s m v /\ !n. tyfree f n <=> tyfree v n);

inductive writes:
  (!s m l x k. closes_at s x k ==> writes s m l x (SUC k) Tnil) /\
  (!s m l x y k a r. refers is_type s x (SUC k) y /\ writes s m l y 0 a /\ writes s m l x (SUC (SUC k)) r ==> writes s m l x (SUC k) (Tcons a r)) /\
  (!s m l x p. line_of_kind (Byte 116 (Byte 118 End)) s x /\ place 1 s x p /\ closes_at s x 1 ==> writes s m l x 0 (Tyvar (m p))) /\
  (!s m l x p. line_of_kind (Byte 116 (Byte 97 End)) s x /\ place 1 s x p /\ says (Byte 98 (Byte 111 (Byte 111 (Byte 108 End)))) s p /\ closes_at s x 1 ==> writes s m l x 0 Bool) /\
  (!s m l x p. line_of_kind (Byte 116 (Byte 97 End)) s x /\ place 1 s x p /\ says (Byte 105 (Byte 110 (Byte 100 End))) s p /\ closes_at s x 1 ==> writes s m l x 0 Ind) /\
  (!s m l x y z p a b. line_of_kind (Byte 116 (Byte 97 End)) s x /\ place 1 s x p /\ says (Byte 102 (Byte 117 (Byte 110 End))) s p /\ closes_at s x 3 /\ refers is_type s x 2 y /\ refers is_type s x 3 z /\ writes s m l y 0 a /\ writes s m l z 0 b ==> writes s m l x 0 (Arrow a b)) /\
  (!s m l x y t r. line_of_kind (Byte 116 (Byte 97 End)) s x /\ line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s y /\ y < x /\ named_by s x 1 y 1 /\ writes s m l y 0 t /\ writes s m l x 2 r ==> writes s m l x 0 (Tyapp t r)) /\
  (!s m l x y p a f v. line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s x /\ place 1 s x p /\ refers is_term s x 5 y /\ writes s m l y 0 (Comb f a) /\ parameters s m f v /\ closes_at s x 5 ==> writes s m l x 0 (Made (m p) (Comb f a) v)) /\
  (!s m l x y p t. line_of_kind (Byte 118 End) s x /\ place 1 s x p /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Free (m p) t)) /\
  (!s m l x y i t. line_of_kind (Byte 98 End) s x /\ number_at s x 1 i /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Bound i t)) /\
  (!s m l x y z a f. line_of_kind (Byte 97 End) s x /\ refers is_term s x 1 y /\ refers is_term s x 2 z /\ writes s m l y 0 f /\ writes s m l z 0 a /\ closes_at s x 2 ==> writes s m l x 0 (Comb f a)) /\
  (!s m l x y z a b f. line_of_kind (Byte 108 End) s x /\ refers is_type s x 1 y /\ refers is_term s x 2 z /\ writes s m l y 0 (Arrow a b) /\ writes s m l z 0 f /\ typeof f = b /\ closes_at s x 2 ==> writes s m l x 0 (Lam a f)) /\
  (!s m l x y p t. line_of_kind (Byte 99 End) s x /\ place 1 s x p /\ says (Byte 61 End) s p /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 0 (Prim 0) t)) /\
  (!s m l x y p t. line_of_kind (Byte 99 End) s x /\ place 1 s x p /\ says (Byte 64 End) s p /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 0 (Prim 1) t)) /\
  (!s m l x y p t. x < l /\ line_of_kind (Byte 99 End) s x /\ place 1 s x p /\ says (Byte 37 (Byte 83 End)) s p /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 0 (Prim 2) t)) /\
  (!s m l x y p t. x < l /\ line_of_kind (Byte 99 End) s x /\ place 1 s x p /\ says (Byte 37 (Byte 90 End)) s p /\ refers is_type s x 2 y /\ writes s m l y 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 0 (Prim 3) t)) /\
  (!s m l x y z q f t. line_of_kind (Byte 99 End) s x /\ line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 105 (Byte 110 (Byte 101 End)))))) s y /\ y < x /\ named_by s x 1 y 1 /\ closes_at s y 2 /\ refers is_term s y 2 z /\ writes s m l z 0 f /\ refers is_type s x 2 q /\ writes s m l q 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 1 f t)) /\
  (!s m l x y q f t. line_of_kind (Byte 99 End) s x /\ line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s y /\ y < x /\ named_by s x 1 y 2 /\ writes s m l y 0 f /\ refers is_type s x 2 q /\ writes s m l q 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 2 f t)) /\
  (!s m l x y q f t. line_of_kind (Byte 99 End) s x /\ line_of_kind (Byte 100 (Byte 101 (Byte 102 (Byte 116 (Byte 121 (Byte 112 (Byte 101 End))))))) s y /\ y < x /\ named_by s x 1 y 3 /\ writes s m l y 0 f /\ refers is_type s x 2 q /\ writes s m l q 0 t /\ closes_at s x 2 ==> writes s m l x 0 (Con 3 f t));

define theorem_line (s:num -> num) x = (line_of_kind (Byte 116 (Byte 104 (Byte 101 (Byte 111 (Byte 114 (Byte 101 (Byte 109 End))))))) s x \/ line_of_kind (Byte 108 (Byte 101 (Byte 109 (Byte 109 (Byte 97 End))))) s x);

define line_holds (s:num -> num) l x =
  (?m y. naming s m /\ closes_at s x 3 /\ refers is_term s x 3 y /\ (?t. writes s m l y 0 t) /\ !t. writes s m l y 0 t ==> provable (\h. F) t);

primrec item:
  (!i. item End i = 0) /\
  (!w rest i. item (Byte w rest) i = (if i = 0 then w else item rest (DIFF i 1)));
define first_words = item (Byte 1779033703 (Byte 3144134277 (Byte 1013904242 (Byte 2773480762 (Byte 1359893119 (Byte 2600822924 (Byte 528734635 (Byte 1541459225 End))))))));
define round_words = item
  (Byte 1116352408 (Byte 1899447441 (Byte 3049323471 (Byte 3921009573 (Byte 961987163 (Byte 1508970993 (Byte 2453635748 (Byte 2870763221
  (Byte 3624381080 (Byte 310598401 (Byte 607225278 (Byte 1426881987 (Byte 1925078388 (Byte 2162078206 (Byte 2614888103 (Byte 3248222580
  (Byte 3835390401 (Byte 4022224774 (Byte 264347078 (Byte 604807628 (Byte 770255983 (Byte 1249150122 (Byte 1555081692 (Byte 1996064986
  (Byte 2554220882 (Byte 2821834349 (Byte 2952996808 (Byte 3210313671 (Byte 3336571891 (Byte 3584528711 (Byte 113926993 (Byte 338241895
  (Byte 666307205 (Byte 773529912 (Byte 1294757372 (Byte 1396182291 (Byte 1695183700 (Byte 1986661051 (Byte 2177026350 (Byte 2456956037
  (Byte 2730485921 (Byte 2820302411 (Byte 3259730800 (Byte 3345764771 (Byte 3516065817 (Byte 3600352804 (Byte 4094571909 (Byte 275423344
  (Byte 430227734 (Byte 506948616 (Byte 659060556 (Byte 883997877 (Byte 958139571 (Byte 1322822218 (Byte 1537002063 (Byte 1747873779
  (Byte 1955562222 (Byte 2024104815 (Byte 2227730452 (Byte 2361852424 (Byte 2428436474 (Byte 2756734187 (Byte 3204031479 (Byte 3329325298 End))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
define logic_words = item (Byte 1756624474 (Byte 2222065586 (Byte 3015526114 (Byte 225943155 (Byte 1417538146 (Byte 1146845708 (Byte 3551697563 (Byte 394730507 End))))))));
define low x = MOD x 4294967296;
define turned_by n x = low (BOR (DIV x (pow2 n)) (MOD (x * pow2 (DIFF 32 n)) WORD));
define large_a x = BXOR (BXOR (turned_by 2 x) (turned_by 13 x)) (turned_by 22 x);
define large_e x = BXOR (BXOR (turned_by 6 x) (turned_by 11 x)) (turned_by 25 x);
define small_far x = BXOR (BXOR (turned_by 7 x) (turned_by 18 x)) (DIV x 8);
define small_near x = BXOR (BXOR (turned_by 17 x) (turned_by 19 x)) (DIV x 1024);
define choice e f g = BXOR g (BAND e (BXOR f g));
define majority a b c = BOR (BAND a b) (BAND c (BOR a b));
define blocks n = DIV (n + 8) 64 + 1;
define padded (f:num -> num) n i =
  (if i < n then f i else if i = n then 128 else if i + 8 < blocks n * 64 then 0
    else MOD (DIV (n * 8) (pow2 (DIFF (DIFF (blocks n * 64) 1) i * 8))) 256);
define word_of (f:num -> num) i = f i * 16777216 + f (i + 1) * 65536 + f (i + 2) * 256 + f (i + 3);
define first_sum (s:num -> num) k w = s 7 + large_e (s 4) + choice (s 4) (s 5) (s 6) + k + w;
define second_sum (s:num -> num) = large_a (s 0) + majority (s 0) (s 1) (s 2);
define sha256 (f:num -> num) n (hash:num -> num) =
  (?(w:num -> num -> num) (s:num -> num -> num -> num) (c:num -> num -> num).
    (!b i. i < 16 ==> w b i = word_of (padded f n) (b * 64 + i * 4)) /\
    (!b i. 16 <= i ==> i < 64 ==>
      w b i = low (w b (DIFF i 16) + small_far (w b (DIFF i 15)) + w b (DIFF i 7) + small_near (w b (DIFF i 2)))) /\
    (!j. j < 8 ==> c 0 j = first_words j) /\
    (!b j. j < 8 ==> s b 0 j = c b j) /\
    (!b t j. t < 64 ==> j < 8 ==>
      s b (t + 1) j = (if j = 0 then low (first_sum (s b t) (round_words t) (w b t) + second_sum (s b t))
        else if j = 4 then low (s b t 3 + first_sum (s b t) (round_words t) (w b t)) else s b t (DIFF j 1))) /\
    (!b j. j < 8 ==> c (b + 1) j = low (c b j + s b 64 j)) /\
    (!j. j < 8 ==> hash j = c (blocks n) j));

define result = 0;
define call_number = 8;
define stack_end = 31;
define bytes_read = 41;
define input_ended = 42;
define bytes_written = 43;
define failures = 44;
define error_channel = 45;
define error_written = 46;
define names_opened = 47;
define file_open = 48;
define rooms_made = 49;
define input_at = 50;
define input_size = 51;
define output_at = 52;
define output_size = 53;
define names_at = 54;
define names_size = 55;
define read_out = 8589934592;
define lost_track = 4294967297;

define buffer p n (h:num -> num) = (ordinary p n h /\ n < 9223372036854775808);
define files (r:num -> num) h = (buffer (r input_at) (r input_size) h /\ buffer (r output_at) (r output_size) h /\ buffer (r names_at) (r names_size) h);
define others_kept (r:num -> num) (w:num -> num) a b c =
  (!i. bytes_read <= i ==> i <= rooms_made ==> ~(i = a) ==> ~(i = b) ==> ~(i = c) ==> ~(i = failures) ==> w i = r i);
define failures_counted (r:num -> num) (w:num -> num) e = (w failures = (if e = 0 \/ e = 4 then r failures else r failures + 1));

define read_asked (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  (r call_number = 63 /\ r 0 < WORD /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ permits W (r 1) (r 2) /\ files r h /\
    separate (r 1) (r 2) (r input_at) (r input_size) /\ separate (r 1) (r 2) (r output_at) (r output_size) /\
    separate (r 1) (r 2) (r names_at) (r names_size));
define open_after_read (r:num -> num) v e =
  (if 4294967296 <= r 0 \/ ~(r file_open = r 0 + 1) /\ ~(r file_open = r 0 + 1 + read_out) then lost_track
    else if e = 4 then r file_open else if ~(e = 0) then lost_track
    else if 0 < v then r 0 + 1 else if 0 < r 2 then r 0 + 1 + read_out else r file_open);
define read_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_read = r bytes_read + v /\ (0 < v ==> w bytes_read <= r input_size) /\
    (!i. i < v ==> m (r 1 + i) = h (r input_at + (r bytes_read + i))) /\
    (!i. v <= i ==> i < r 2 ==> m (r 1 + i) = h (r 1 + i)) /\
    live (byte_in (r 1) (r 2)) h m /\
    w input_ended = (if 0 < v then 0 else if e = 0 /\ 0 < r 2 then 1 else r input_ended) /\
    w file_open = open_after_read r v e /\
    failures_counted r w e /\ others_kept r w bytes_read input_ended file_open);

define write_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 64 /\ r 0 < 4294967296 /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ files r h);
define write_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_written = (if r 0 = 1 then r bytes_written + v else r bytes_written) /\
    (r 0 = 1 ==> 0 < v ==> w bytes_written <= r output_size) /\
    (!i. i < v ==> r 0 = 1 ==> h (r output_at + (r bytes_written + i)) = h (r 1 + i)) /\
    (if e = 0 /\ v = 0 /\ 0 < r 2 then w failures = r failures + 1 else failures_counted r w e) /\
    w error_written = (if r 0 = r error_channel then 1 else r error_written) /\
    others_kept r w bytes_written error_written error_written /\ m = h);

define open_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 56 /\ r 0 = 18446744073709551516 /\ r 2 = 524288 /\ r 3 = 0 /\ files r h /\
    ?n. r 4 = n + 1 /\ buffer (r 1) (n + 1) h /\ permits R (r 1) (n + 1) /\ h (r 1 + n) = 0);
define opened_next (r:num -> num) h p n =
  (r file_open = 0 /\ (!i. i < n ==> r names_opened + i < r names_size /\ h (r names_at + (r names_opened + i)) = h (p + i)) /\
    (!i. i + 1 < n ==> ~(h (p + i) = 0)));
define open_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v < 4294967296 /\ failures_counted r w e /\ others_kept r w names_opened file_open file_open /\ m = h /\
    (if e = 0 then w names_opened = r names_opened + r 4 /\ w file_open = (if opened_next r h (r 1) (r 4) then v + 1 else lost_track)
    else w names_opened = r names_opened /\ w file_open = r file_open));

define close_asked (r:num -> num) h = (r call_number = 57 /\ r 0 < WORD /\ files r h);
define close_answer (r:num -> num) (h:num -> num) (w:num -> num) e m =
  (failures_counted r w e /\ others_kept r w file_open file_open file_open /\ m = h /\
    w file_open = (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track
      else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open));

define map_asked (r:num -> num) =
  (r call_number = 222 /\ r 0 = 0 /\ 0 < r 1 /\ r 2 = 3 /\ r 3 = 16418 /\ r 4 = 18446744073709551615 /\ r 5 = 0);
define map_answer (room:num -> num) (room_size:num -> num) (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (others_kept r w rooms_made rooms_made rooms_made /\ w failures = r failures /\
    (if e = 0 then v = room (r rooms_made) /\ r 1 = room_size (r rooms_made) /\ w rooms_made = r rooms_made + 1 /\
      (!i. i < r 1 ==> m (v + i) = 0) /\ framed (byte_in v (r 1)) h m
    else w rooms_made = r rooms_made /\ m = h));

define calls_allowed R W (r:num -> num) h =
  (read_asked R W r h \/ write_asked R r h \/ open_asked R r h \/ close_asked r h \/ map_asked r);
define system_answers room room_size R W r h w v e m =
  ((read_asked R W r h ==> read_answer r h w v e m) /\
    (write_asked R r h ==> write_answer r h w v e m) /\
    (open_asked R r h ==> open_answer r h w v e m) /\
    (close_asked r h ==> close_answer r h w e m) /\
    (map_asked r ==> map_answer room room_size r h w v e m));

define arguments_right (r:num -> num) h n =
  (8 * (load 8 h (r stack_end) + 1) <= n /\ h (r stack_end + DIFF n 1) = 0 /\
    !i. i < load 8 h (r stack_end) ==> r stack_end <= load 8 h (r stack_end + 8 * (i + 1)) /\ load 8 h (r stack_end + 8 * (i + 1)) < r stack_end + n);
define area_at (room:num -> num) (r:num -> num) i =
  (if i < 4 then room i else if i = 4 then DIFF (r stack_end) 4096 else if i = 5 then r stack_end else if i = 6 then r input_at else if i = 7 then r output_at else r names_at);
define area_size (room_size:num -> num) (r:num -> num) n i =
  (if i < 4 then room_size i else if i = 4 then 4096 else if i = 5 then n else if i = 6 then r input_size else if i = 7 then r output_size else r names_size);
define well_started (room:num -> num) (room_size:num -> num) n (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  ((!i. i < 9 ==> buffer (area_at room r i) (area_size room_size r n i) h) /\
    (!i j. i < j ==> j < 9 ==> separate (area_at room r i) (area_size room_size r n i) (area_at room r j) (area_size room_size r n j)) /\
    (!i. i < 6 ==> permits R (area_at room r i) (area_size room_size r n i)) /\
    (!i. i < 5 ==> permits W (area_at room r i) (area_size room_size r n i)) /\
    MOD (r stack_end) 16 = 0 /\ 4096 <= r stack_end /\ arguments_right r h n /\ r bytes_read = 0 /\ r rooms_made = 0 /\ r names_opened = 0 /\ r file_open = 0);

define input (r:num -> num) (h:num -> num) = (\i:num. if i < r input_size then h (r input_at + i) else 0);
define logic_word = Byte 45 (Byte 45 (Byte 108 (Byte 111 (Byte 103 (Byte 105 (Byte 99 (Byte 0 End)))))));
define hide_word = Byte 45 (Byte 45 (Byte 104 (Byte 105 (Byte 100 (Byte 101 (Byte 0 End))))));
define argument (r:num -> num) h i = load 8 h (r stack_end + 8 * (i + 1));
define names_are_arguments (r:num -> num) h =
  (?k e. load 8 h (r stack_end) = k + 3 /\ loaded logic_word h (argument r h 1) /\
    (!i. i < k + 3 ==> argument r h i <= e i /\ h (e i) = 0 /\ (!x. argument r h i <= x ==> x < e i ==> ~(h x = 0))) /\
    (!i. i < k + 2 ==> argument r h (i + 1) = e i + 1) /\
    (!i. 2 <= i ==> i < k + 3 ==> ~(loaded hide_word h (argument r h i))) /\
    argument r h 2 + r names_size = e (k + 2) + 1 /\
    (!j. j < r names_size ==> h (r names_at + j) = h (argument r h 2 + j)));
primrec ends_well:
  (!u z c q (g:num -> num) nf vf (r:num -> num) (h:num -> num).
    ends_well (Mach u z c q g nf vf) r h <=>
      rings 0 g q /\ u call_number = 94 /\
      (MOD (u result) 256 = 0 ==> 17008 <= u bytes_read /\ u bytes_read <= r input_size /\ sha256 (input r h) 17008 logic_words /\
        (!x. 17008 <= x ==> x < u bytes_read ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\
        (names_are_arguments r h ==> u file_open = 0 /\ u names_opened = r names_size)));

define a_room_fits (room:num -> num) (room_size:num -> num) R W (r:num -> num) h =
  (calls_allowed R W r h /\ (map_asked r ==> r 1 = room_size (r rooms_made) /\ room (r rooms_made) < 18446744073709547521 /\ permits W (room (r rooms_made)) (r 1)));

define process image =
  ((!room room_size n R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==> readable_image R p image ==>
    well_started room room_size n R W r h ==>
    obeys 0 calls_allowed (system_answers room room_size) linux_answer R W (Mach r z c p h nf vf) (\t. ends_well t r h)) /\
  (?room room_size n r h. well_started room room_size n (\i. T) (\i. T) r h /\ names_are_arguments r h) /\
  (!room room_size. answerable (a_room_fits room room_size) (system_answers room room_size) linux_answer));

define start_code_bytes (rest:bytes) = (Byte 243 (Byte 3 (Byte 64 (Byte 249 (Byte 244 (Byte 35 (Byte 0 (Byte 145 (Byte 0 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 128 (Byte 130 (Byte 210 (Byte 1 (Byte 224 (Byte 175 (Byte 242 (Byte 33 (Byte 0 (Byte 192 (Byte 242 (Byte 98 (Byte 0 (Byte 128 (Byte 210 (Byte 4 (Byte 0 (Byte 128 (Byte 146 (Byte 5 (Byte 0 (Byte 128 (Byte 210 (Byte 67 (Byte 4 (Byte 136 (Byte 210 (Byte 200 (Byte 27 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 31 (Byte 252 (Byte 63 (Byte 177 (Byte 226 (Byte 7 (Byte 0 (Byte 84 (Byte 245 (Byte 3 (Byte 0 (Byte 170 (Byte 0 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 128 (Byte 160 (Byte 242 (Byte 98 (Byte 0 (Byte 128 (Byte 210 (Byte 4 (Byte 0 (Byte 128 (Byte 146 (Byte 5 (Byte 0 (Byte 128 (Byte 210 (Byte 67 (Byte 4 (Byte 136 (Byte 210 (Byte 200 (Byte 27 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 31 (Byte 252 (Byte 63 (Byte 177 (Byte 194 (Byte 6 (Byte 0 (Byte 84 (Byte 246 (Byte 3 (Byte 0 (Byte 170 (Byte 0 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 32 (Byte 160 (Byte 242 (Byte 98 (Byte 0 (Byte 128 (Byte 210 (Byte 4 (Byte 0 (Byte 128 (Byte 146 (Byte 5 (Byte 0 (Byte 128 (Byte 210 (Byte 67 (Byte 4 (Byte 136 (Byte 210 (Byte 200 (Byte 27 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 31 (Byte 252 (Byte 63 (Byte 177 (Byte 162 (Byte 5 (Byte 0 (Byte 84 (Byte 247 (Byte 3 (Byte 0 (Byte 170 (Byte 0 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 130 (Byte 210 (Byte 1 (Byte 44 (Byte 160 (Byte 242 (Byte 98 (Byte 0 (Byte 128 (Byte 210 (Byte 4 (Byte 0 (Byte 128 (Byte 146 (Byte 5 (Byte 0 (Byte 128 (Byte 210 (Byte 67 (Byte 4 (Byte 136 (Byte 210 (Byte 200 (Byte 27 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 31 (Byte 252 (Byte 63 (Byte 177 (Byte 130 (Byte 4 (Byte 0 (Byte 84 (Byte 248 (Byte 3 (Byte 0 (Byte 170 (Byte 0 (Byte 0 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 128 (Byte 210 (Byte 19 (Byte 1 (Byte 0 (Byte 180 (Byte 128 (Byte 2 (Byte 64 (Byte 249 (Byte 104 (Byte 6 (Byte 0 (Byte 209 (Byte 136 (Byte 122 (Byte 104 (Byte 248 (Byte 9 (Byte 21 (Byte 64 (Byte 56 (Byte 233 (Byte 255 (Byte 255 (Byte 53 (Byte 1 (Byte 1 (Byte 0 (Byte 203 (Byte 129 (Byte 3 (Byte 248 (Byte 183 (Byte 226 (Byte 3 (Byte 21 (Byte 170 (Byte 3 (Byte 160 (Byte 128 (Byte 210 (Byte 3 (Byte 248 (Byte 171 (Byte 242 (Byte 228 (Byte 3 (Byte 22 (Byte 170 (Byte 5 (Byte 0 (Byte 128 (Byte 210 (Byte 5 (Byte 128 (Byte 160 (Byte 242 (Byte 230 (Byte 3 (Byte 23 (Byte 170 (Byte 7 (Byte 0 (Byte 128 (Byte 210 (Byte 7 (Byte 32 (Byte 160 (Byte 242 (Byte 232 (Byte 3 (Byte 24 (Byte 170 (Byte 9 (Byte 128 (Byte 128 (Byte 210 (Byte 9 (Byte 11 (Byte 160 (Byte 242 (Byte 147 (Byte 0 (Byte 0 (Byte 148 (Byte 200 (Byte 11 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 129 (Byte 2 (Byte 0 (Byte 16 (Byte 2 (Byte 14 (Byte 128 (Byte 210 (Byte 13 (Byte 0 (Byte 0 (Byte 20 (Byte 161 (Byte 5 (Byte 0 (Byte 16 (Byte 130 (Byte 14 (Byte 128 (Byte 210 (Byte 10 (Byte 0 (Byte 0 (Byte 20 (Byte 225 (Byte 8 (Byte 0 (Byte 16 (Byte 66 (Byte 14 (Byte 128 (Byte 210 (Byte 7 (Byte 0 (Byte 0 (Byte 20 (Byte 1 (Byte 12 (Byte 0 (Byte 80 (Byte 130 (Byte 14 (Byte 128 (Byte 210 (Byte 4 (Byte 0 (Byte 0 (Byte 20 (Byte 65 (Byte 15 (Byte 0 (Byte 80 (Byte 66 (Byte 4 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 20 (Byte 64 (Byte 0 (Byte 128 (Byte 210 (Byte 8 (Byte 8 (Byte 128 (Byte 210 (Byte 1 (Byte 0 (Byte 0 (Byte 212 (Byte 160 (Byte 15 (Byte 128 (Byte 210 (Byte 235 (Byte 255 (Byte 255 (Byte 23 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
define start_text_bytes (rest:bytes) = (Byte 99 (Byte 97 (Byte 110 (Byte 110 (Byte 111 (Byte 116 (Byte 32 (Byte 114 (Byte 101 (Byte 115 (Byte 101 (Byte 114 (Byte 118 (Byte 101 (Byte 32 (Byte 54 (Byte 52 (Byte 50 (Byte 53 (Byte 54 (Byte 55 (Byte 56 (Byte 56 (Byte 52 (Byte 56 (Byte 32 (Byte 98 (Byte 121 (Byte 116 (Byte 101 (Byte 115 (Byte 32 (Byte 102 (Byte 111 (Byte 114 (Byte 32 (Byte 116 (Byte 104 (Byte 101 (Byte 32 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 109 (Byte 58 (Byte 32 (Byte 97 (Byte 108 (Byte 108 (Byte 111 (Byte 119 (Byte 32 (Byte 109 (Byte 111 (Byte 114 (Byte 101 (Byte 32 (Byte 97 (Byte 100 (Byte 100 (Byte 114 (Byte 101 (Byte 115 (Byte 115 (Byte 32 (Byte 115 (Byte 112 (Byte 97 (Byte 99 (Byte 101 (Byte 32 (Byte 111 (Byte 114 (Byte 32 (Byte 98 (Byte 117 (Byte 105 (Byte 108 (Byte 100 (Byte 32 (Byte 119 (Byte 105 (Byte 116 (Byte 104 (Byte 32 (Byte 97 (Byte 32 (Byte 115 (Byte 109 (Byte 97 (Byte 108 (Byte 108 (Byte 101 (Byte 114 (Byte 32 (Byte 45 (Byte 45 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 109 (Byte 61 (Byte 66 (Byte 89 (Byte 84 (Byte 69 (Byte 83 (Byte 10 (Byte 99 (Byte 97 (Byte 110 (Byte 110 (Byte 111 (Byte 116 (Byte 32 (Byte 114 (Byte 101 (Byte 115 (Byte 101 (Byte 114 (Byte 118 (Byte 101 (Byte 32 (Byte 54 (Byte 55 (Byte 49 (Byte 48 (Byte 56 (Byte 56 (Byte 54 (Byte 52 (Byte 32 (Byte 98 (Byte 121 (Byte 116 (Byte 101 (Byte 115 (Byte 32 (Byte 102 (Byte 111 (Byte 114 (Byte 32 (Byte 116 (Byte 104 (Byte 101 (Byte 32 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 116 (Byte 101 (Byte 120 (Byte 116 (Byte 58 (Byte 32 (Byte 97 (Byte 108 (Byte 108 (Byte 111 (Byte 119 (Byte 32 (Byte 109 (Byte 111 (Byte 114 (Byte 101 (Byte 32 (Byte 97 (Byte 100 (Byte 100 (Byte 114 (Byte 101 (Byte 115 (Byte 115 (Byte 32 (Byte 115 (Byte 112 (Byte 97 (Byte 99 (Byte 101 (Byte 32 (Byte 111 (Byte 114 (Byte 32 (Byte 98 (Byte 117 (Byte 105 (Byte 108 (Byte 100 (Byte 32 (Byte 119 (Byte 105 (Byte 116 (Byte 104 (Byte 32 (Byte 97 (Byte 32 (Byte 115 (Byte 109 (Byte 97 (Byte 108 (Byte 108 (Byte 101 (Byte 114 (Byte 32 (Byte 45 (Byte 45 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 116 (Byte 101 (Byte 120 (Byte 116 (Byte 61 (Byte 66 (Byte 89 (Byte 84 (Byte 69 (Byte 83 (Byte 10 (Byte 99 (Byte 97 (Byte 110 (Byte 110 (Byte 111 (Byte 116 (Byte 32 (Byte 114 (Byte 101 (Byte 115 (Byte 101 (Byte 114 (Byte 118 (Byte 101 (Byte 32 (Byte 49 (Byte 54 (Byte 55 (Byte 55 (Byte 55 (Byte 50 (Byte 49 (Byte 54 (Byte 32 (Byte 98 (Byte 121 (Byte 116 (Byte 101 (Byte 115 (Byte 32 (Byte 102 (Byte 111 (Byte 114 (Byte 32 (Byte 116 (Byte 104 (Byte 101 (Byte 32 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 111 (Byte 117 (Byte 116 (Byte 58 (Byte 32 (Byte 97 (Byte 108 (Byte 108 (Byte 111 (Byte 119 (Byte 32 (Byte 109 (Byte 111 (Byte 114 (Byte 101 (Byte 32 (Byte 97 (Byte 100 (Byte 100 (Byte 114 (Byte 101 (Byte 115 (Byte 115 (Byte 32 (Byte 115 (Byte 112 (Byte 97 (Byte 99 (Byte 101 (Byte 32 (Byte 111 (Byte 114 (Byte 32 (Byte 98 (Byte 117 (Byte 105 (Byte 108 (Byte 100 (Byte 32 (Byte 119 (Byte 105 (Byte 116 (Byte 104 (Byte 32 (Byte 97 (Byte 32 (Byte 115 (Byte 109 (Byte 97 (Byte 108 (Byte 108 (Byte 101 (Byte 114 (Byte 32 (Byte 45 (Byte 45 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 111 (Byte 117 (Byte 116 (Byte 61 (Byte 66 (Byte 89 (Byte 84 (Byte 69 (Byte 83 (Byte 10 (Byte 99 (Byte 97 (Byte 110 (Byte 110 (Byte 111 (Byte 116 (Byte 32 (Byte 114 (Byte 101 (Byte 115 (Byte 101 (Byte 114 (Byte 118 (Byte 101 (Byte 32 (Byte 50 (Byte 51 (Byte 48 (Byte 55 (Byte 50 (Byte 55 (Byte 54 (Byte 56 (Byte 32 (Byte 98 (Byte 121 (Byte 116 (Byte 101 (Byte 115 (Byte 32 (Byte 102 (Byte 111 (Byte 114 (Byte 32 (Byte 116 (Byte 104 (Byte 101 (Byte 32 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 116 (Byte 111 (Byte 108 (Byte 100 (Byte 58 (Byte 32 (Byte 97 (Byte 108 (Byte 108 (Byte 111 (Byte 119 (Byte 32 (Byte 109 (Byte 111 (Byte 114 (Byte 101 (Byte 32 (Byte 97 (Byte 100 (Byte 100 (Byte 114 (Byte 101 (Byte 115 (Byte 115 (Byte 32 (Byte 115 (Byte 112 (Byte 97 (Byte 99 (Byte 101 (Byte 32 (Byte 111 (Byte 114 (Byte 32 (Byte 98 (Byte 117 (Byte 105 (Byte 108 (Byte 100 (Byte 32 (Byte 119 (Byte 105 (Byte 116 (Byte 104 (Byte 32 (Byte 97 (Byte 32 (Byte 115 (Byte 109 (Byte 97 (Byte 108 (Byte 108 (Byte 101 (Byte 114 (Byte 32 (Byte 45 (Byte 45 (Byte 114 (Byte 111 (Byte 111 (Byte 109 (Byte 32 (Byte 116 (Byte 111 (Byte 108 (Byte 100 (Byte 61 (Byte 66 (Byte 89 (Byte 84 (Byte 69 (Byte 83 (Byte 10 (Byte 116 (Byte 104 (Byte 101 (Byte 32 (Byte 97 (Byte 114 (Byte 103 (Byte 117 (Byte 109 (Byte 101 (Byte 110 (Byte 116 (Byte 115 (Byte 32 (Byte 100 (Byte 111 (Byte 32 (Byte 110 (Byte 111 (Byte 116 (Byte 32 (Byte 108 (Byte 105 (Byte 101 (Byte 32 (Byte 105 (Byte 110 (Byte 32 (Byte 111 (Byte 114 (Byte 100 (Byte 101 (Byte 114 (Byte 10 (Byte 31 (Byte 32 (Byte 3 (Byte 213 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
define start (rest:bytes) = start_code_bytes (start_text_bytes rest);
define policy image = process (start image);
