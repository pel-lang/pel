datatype perm = Dead | Locked | Shared | Unique;

define readable (p:num -> perm) x = p x = Shared \/ p x = Unique;

define view (b:num -> num) (m:num -> num) = \x i. m (b x + i);

define matches p (l:num -> num) (a:num -> num -> num) b m =
  !x i. readable p x /\ i < l x ==> a x i = m (b x + i);

define apart p (l:num -> num) (b:num -> num) =
  !x y i j. p x = Unique /\ readable p y /\ ~(x = y) /\ i < l x /\ j < l y ==>
    ~(b x + i = b y + j);

define allowed R W p (l:num -> num) b =
  (!x. ~(p x = Dead) ==> b x + l x < WORD) /\
  (!x i. readable p x /\ i < l x ==> R (b x + i)) /\
  (!x i. p x = Unique /\ i < l x ==> W (b x + i));

define owned p (l:num -> num) b q = ?x i. p x = Unique /\ i < l x /\ q = b x + i;

theorem update_same: !(r:num -> 'a) k v y. ~(y = k) ==> UPDATE r k v y = r y
proof intro; simp [UPDATE_def] qed

theorem update_at [simp]: !(r:num -> 'a) k v. UPDATE r k v k = v
proof intro; simp [UPDATE_def] qed

theorem arith_update: !(f:num -> num) a v x. UPDATE f a v x = (if x = a then v else f x)
proof intro; simp [UPDATE_def] qed

theorem splice_in: !f e n g i. e <= i /\ i < e + n ==> splice f e n g i = g (DIFF i e)
proof intro; simp [splice_def] qed

theorem splice_out: !f e n g i. ~(e <= i /\ i < e + n) ==> splice f e n g i = f i
proof intro; unfold [splice_def]; rewrite [h1, cond_false] qed

theorem diff_add: !a k. DIFF (a + k) a = k
proof
  intro
  have le "a <= a + k" { arith [arith_zero_le] }
  note d diff_spec "a + k" "a"
  arith
qed

theorem splice_at: !f e n g k. k < n ==> splice f e n g (e + k) = g k
proof
  intro
  have lo "e <= e + k" { arith [arith_zero_le] }
  have hi "e + k < e + n" { arith }
  note s splice_in "f" "e" "n" "g" "e + k"
  rewrite [s, diff_add]
qed
