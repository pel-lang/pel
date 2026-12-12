theorem xpair_reverse: !b n s l.
  (!i j. i < n ==> j < l ==> ~(b + i = s + j)) ==>
  !i j. i < l ==> j < n ==> ~(s + i = b + j)
proof
  intro; have diff "~(b + j = s + i)" { apply h1 >> assumption }; arith
qed

theorem xpair_read: !(g:num -> num) h b n d k s l a.
  (!j. ~(b <= j /\ j < b + n) ==> ~(d <= j /\ j < d + k) ==> g j = h j) /\
  (!i j. i < n ==> j < l ==> ~(b + i = s + j)) /\
  (!i j. i < k ==> j < l ==> ~(d + i = s + j)) /\
  s <= a /\ a < s + l ==> g a = h a
proof
  intro; apply h1
  { intro; have neq "~(b + DIFF a b = s + DIFF a s)" { apply h2 >> { diffs; arith } }; diffs; arith }
  { intro; have neq "~(d + DIFF a d = s + DIFF a s)" { apply h3 >> { diffs; arith } }; diffs; arith }
qed

theorem xpair_frame: !(h:num -> num) g m b n d k.
  (!j. ~(b <= j /\ j < b + n) ==> ~(d <= j /\ j < d + k) ==> g j = h j) /\
  (!j. ~(b <= j /\ j < b + n) ==> ~(d <= j /\ j < d + k) ==> m j = g j) ==>
  !j. ~(b <= j /\ j < b + n) ==> ~(d <= j /\ j < d + k) ==> m j = h j
proof
  intro; have one "m j = g j" { apply h2 >> assumption }; rewrite [one]; apply h1 >> assumption
qed

define xpair_bytes (r:num -> num) m b n = sq_of (r n) (view r m b);
define xpair_words (r:num -> num) m b n = sq_of (r n) (\i. load 8 m (r b + 8 * i));
