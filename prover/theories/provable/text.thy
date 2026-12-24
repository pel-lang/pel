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
