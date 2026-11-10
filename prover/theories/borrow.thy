datatype perm = Dead | Locked | Shared | Unique;

define readable (p:num -> perm) x = p x = Shared \/ p x = Unique;

define lend (p:num -> perm) x y = UPDATE (UPDATE p x Locked) y Unique;

define share (p:num -> perm) x y = UPDATE (UPDATE p x Shared) y Shared;

primrec acheck:
  (!n (p:num -> perm). acheck (Lit n) p <=> T) /\
  (!x p. acheck (Var x) p <=> T) /\
  (!x p. acheck (Len x) p <=> ~(p x = Dead)) /\
  (!d e p. acheck (Plus d e) p <=> acheck d p /\ acheck e p) /\
  (!e p. acheck (Shr8 e) p <=> acheck e p) /\
  (!x e p. acheck (Read x e) p <=> acheck e p /\ readable p x) /\
  (!d e p. acheck (Times d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Minus d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Quot d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Rem d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Band d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Bor d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. acheck (Bxor d e) p <=> acheck d p /\ acheck e p);

primrec bcheck:
  (!d e p. bcheck (Less d e) p <=> acheck d p /\ acheck e p) /\
  (!d e p. bcheck (Equal d e) p <=> acheck d p /\ acheck e p) /\
  (!b p. bcheck (Not b) p <=> bcheck b p) /\
  (!b d p. bcheck (And b d) p <=> bcheck b p /\ bcheck d p);

primrec ccheck:
  (!p. ccheck Skip p <=> T) /\
  (!x e p. ccheck (Assign x e) p <=> acheck e p) /\
  (!x i e p. ccheck (Write x i e) p <=> acheck i p /\ acheck e p /\ p x = Unique) /\
  (!c d p. ccheck (Seq c d) p <=> ccheck c p /\ ccheck d p) /\
  (!b c d p. ccheck (If b c d) p <=> bcheck b p /\ ccheck c p /\ ccheck d p) /\
  (!b inv m c p. ccheck (While b inv m c) p <=> bcheck b p /\ ccheck c p) /\
  (!y x e n c p. ccheck (BorrowMut y x e n c) p <=>
    acheck e p /\ acheck n p /\ p x = Unique /\ p y = Dead /\
    ccheck c (lend p x y)) /\
  (!y x e n c p. ccheck (BorrowShared y x e n c) p <=>
    acheck e p /\ acheck n p /\ readable p x /\ p y = Dead /\
    ccheck c (share p x y)) /\
  (!P p. ccheck (Assert P) p <=> T);

define view (b:num -> num) (m:num -> num) = \x i. m (b x + i);

primrec amem:
  (!n R (s:num -> num) (l:num -> num) (b:num -> num) (m:num -> num).
    amem (Lit n) R s l b m <=> n < WORD) /\
  (!x R s l b m. amem (Var x) R s l b m <=> T) /\
  (!x R s l b m. amem (Len x) R s l b m <=> T) /\
  (!d e R s l b m. amem (Plus d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m /\
    aval d s l (view b m) + aval e s l (view b m) < WORD) /\
  (!e R s l b m. amem (Shr8 e) R s l b m <=> amem e R s l b m) /\
  (!x e R s l b m. amem (Read x e) R s l b m <=> amem e R s l b m /\
    b x + aval e s l (view b m) < WORD /\ R (b x + aval e s l (view b m))) /\
  (!d e R s l b m. amem (Times d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m /\
    aval d s l (view b m) * aval e s l (view b m) < WORD) /\
  (!d e R s l b m. amem (Minus d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m /\
    aval e s l (view b m) <= aval d s l (view b m) /\ aval d s l (view b m) < WORD) /\
  (!d e R s l b m. amem (Quot d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m /\
    0 < aval e s l (view b m) /\ aval d s l (view b m) < WORD /\ aval e s l (view b m) < WORD) /\
  (!d e R s l b m. amem (Rem d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m /\
    0 < aval e s l (view b m) /\ aval d s l (view b m) < WORD /\ aval e s l (view b m) < WORD) /\
  (!d e R s l b m. amem (Band d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m) /\
  (!d e R s l b m. amem (Bor d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m) /\
  (!d e R s l b m. amem (Bxor d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m);

primrec bmem:
  (!d e R s l b m. bmem (Less d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m) /\
  (!d e R s l b m. bmem (Equal d e) R s l b m <=> amem d R s l b m /\ amem e R s l b m) /\
  (!d R s l b m. bmem (Not d) R s l b m <=> bmem d R s l b m) /\
  (!d e R s l b m. bmem (And d e) R s l b m <=> bmem d R s l b m /\ bmem e R s l b m);

inductive mexec:
  (!R W s l b m. mexec R W Skip s l b m s l b m) /\
  (!R W x e s l b m. amem e R s l b m ==>
    mexec R W (Assign x e) s l b m (UPDATE s x (aval e s l (view b m))) l b m) /\
  (!R W x i e s l b m. amem i R s l b m /\ amem e R s l b m /\
    b x + aval i s l (view b m) < WORD /\ W (b x + aval i s l (view b m)) ==>
    mexec R W (Write x i e) s l b m s l b
      (UPDATE m (b x + aval i s l (view b m)) (MOD (aval e s l (view b m)) 256))) /\
  (!R W c d s l b m s1 l1 b1 m1 s2 l2 b2 m2.
    mexec R W c s l b m s1 l1 b1 m1 /\ mexec R W d s1 l1 b1 m1 s2 l2 b2 m2 ==>
    mexec R W (Seq c d) s l b m s2 l2 b2 m2) /\
  (!R W g c d s l b m s1 l1 b1 m1. bmem g R s l b m /\ bval g s l (view b m) /\
    mexec R W c s l b m s1 l1 b1 m1 ==> mexec R W (If g c d) s l b m s1 l1 b1 m1) /\
  (!R W g c d s l b m s1 l1 b1 m1. bmem g R s l b m /\ ~bval g s l (view b m) /\
    mexec R W d s l b m s1 l1 b1 m1 ==> mexec R W (If g c d) s l b m s1 l1 b1 m1) /\
  (!R W g inv v c s l b m. bmem g R s l b m /\ ~bval g s l (view b m) ==>
    mexec R W (While g inv v c) s l b m s l b m) /\
  (!R W g inv v c s l b m s1 l1 b1 m1 s2 l2 b2 m2.
    bmem g R s l b m /\ bval g s l (view b m) /\
    mexec R W c s l b m s1 l1 b1 m1 /\
    mexec R W (While g inv v c) s1 l1 b1 m1 s2 l2 b2 m2 ==>
    mexec R W (While g inv v c) s l b m s2 l2 b2 m2) /\
  (!R W y x e n c s l b m s1 l1 b1 m1. amem e R s l b m /\ amem n R s l b m /\
    b x + aval e s l (view b m) < WORD /\
    mexec R W c s (UPDATE l y (aval n s l (view b m)))
      (UPDATE b y (b x + aval e s l (view b m))) m s1 l1 b1 m1 ==>
    mexec R W (BorrowMut y x e n c) s l b m s1 l1 b1 m1) /\
  (!R W y x e n c s l b m s1 l1 b1 m1. amem e R s l b m /\ amem n R s l b m /\
    b x + aval e s l (view b m) < WORD /\
    mexec R W c s (UPDATE l y (aval n s l (view b m)))
      (UPDATE b y (b x + aval e s l (view b m))) m s1 l1 b1 m1 ==>
    mexec R W (BorrowShared y x e n c) s l b m s1 l1 b1 m1) /\
  (!R W P s l b m. mexec R W (Assert P) s l b m s l b m);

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

define kept p (l:num -> num) (b:num -> num) l1 b1 = !x. ~(p x = Dead) ==> l1 x = l x /\ b1 x = b x;

theorem readable_live: !p x. readable p x ==> ~(p x = Dead)
proof intro; unfold_at h1 [readable_def]; cases h1 >> simp_at h2 >> simp qed

theorem unique_readable: !p x. p x = Unique ==> readable p x
proof intro; simp [readable_def] qed

theorem acheck_sound: !e p s l a b m R W.
  acheck e p /\ asafe e s l a /\ matches p l a b m /\ allowed R W p l b ==>
  aval e s l (view b m) = aval e s l a /\ amem e R s l b m
proof
  apply aexp_induct
  { intro; unfold_at h2 [asafe_def]; simp }
  { intro; simp }
  { intro; simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h2 [acheck_def]; unfold_at h3 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h2 [acheck_def]; unfold_at h3 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    unfold_at h4 [matches_def]
    note eq h4 "x0" "aval x1 s l a"
    unfold_at h5 [allowed_def]
    note live readable_live "p" "x0"; note room h5 "x0"
    note r h8 "x0" "aval x1 s l a"
    have w "b x0 + aval x1 s l a < WORD" { arith }
    unfold [aval_def, amem_def, view_def]; unfold_at one [view_def]
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [acheck_def]; unfold_at h4 [asafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
qed

theorem bcheck_sound: !e p s l a b m R W.
  bcheck e p /\ bsafe e s l a /\ matches p l a b m /\ allowed R W p l b ==>
  (bval e s l (view b m) <=> bval e s l a) /\ bmem e R s l b m
proof
  apply bexp_induct
  { intro; unfold_at h1 [bcheck_def]; unfold_at h2 [bsafe_def]
    note one acheck_sound "x0" "p" "s" "l" "a" "b" "m" "R" "W"
    note two acheck_sound "x1" "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h1 [bcheck_def]; unfold_at h2 [bsafe_def]
    note one acheck_sound "x0" "p" "s" "l" "a" "b" "m" "R" "W"
    note two acheck_sound "x1" "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h2 [bcheck_def]; unfold_at h3 [bsafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
  { intro; unfold_at h3 [bcheck_def]; unfold_at h4 [bsafe_def]
    note one h1 "p" "s" "l" "a" "b" "m" "R" "W"
    note two h2 "p" "s" "l" "a" "b" "m" "R" "W"
    simp }
qed

define narrows p q x y =
  readable p x /\
  (!z. ~(q z = Dead) /\ ~(z = y) ==> ~(p z = Dead)) /\
  (!z. readable q z /\ ~(z = y) ==> readable p z) /\
  (!z. q z = Unique /\ ~(z = y) ==> p z = Unique /\ ~(z = x)) /\
  (q y = Unique ==> p x = Unique /\ ~readable q x);

theorem update_same: !(r:num -> 'a) k v y. ~(y = k) ==> UPDATE r k v y = r y
proof intro; simp [UPDATE_def] qed

theorem update_at [simp]: !(r:num -> 'a) k v. UPDATE r k v k = v
proof intro; simp [UPDATE_def] qed

theorem update_self: !(r:num -> 'a) k. UPDATE r k (r k) = r
proof intro; ext; cases "x = (k:num)" { have e "x = (k:num)" { assumption }; rewrite [e, update_at] } { have ne "~(x = (k:num))" { assumption }; simp [UPDATE_def, ne] } qed

theorem frame_update: !(a:num -> 'a) d n. (!y. ~(y = n) ==> d y = a y) ==> UPDATE a n (d n) = d
proof
  intro; ext
  cases "x = (n:num)"
  { have e "x = (n:num)" { assumption }; rewrite [e, update_at] }
  { have ne "~(x = (n:num))" { assumption }; note o h1 "x"; simp [UPDATE_def, ne]; rewrite [o]; apply o; assumption }
qed

theorem matches_enter: !p q x y e n l a b m.
  narrows p q x y /\ e + n <= l x /\ matches p l a b m ==>
  matches q (UPDATE l y n) (UPDATE a y (slice (a x) e)) (UPDATE b y (b x + e)) m
proof
  intro; unfold_at h1 [narrows_def]; unfold_at h3 [matches_def]
  unfold [matches_def]; intro
  cases "(x':num) = y"
  { unfold_at h9 [h10, update_at]
    have k "e + i < l x" { arith }
    note eq h3 "x" "e + i"
    rewrite [h10, update_at, slice_def, eq, add_assoc] }
  { note f1 update_same "l" "y" "n" "x'"
    unfold_at h9 [f1]
    note r h5 "x'"
    note eq h3 "x'" "i"
    note f2 update_same "a" "y" "slice (a x) e" "x'"
    note f3 update_same "b" "y" "b x + e" "x'"
    rewrite [f2, f3, eq] }
qed

theorem apart_enter: !p q x y e n l b.
  narrows p q x y /\ e + n <= l x /\ apart p l b ==>
  apart q (UPDATE l y n) (UPDATE b y (b x + e))
proof
  intro; unfold_at h1 [narrows_def]; unfold_at h3 [apart_def]
  unfold [apart_def]; intro1; intro1; intro1; intro1; intro1
  have ui "q x' = Unique" { assumption }
  have rd "readable q y'" { assumption }
  have ne "~(x' = (y':num))" { assumption }
  have li "i < UPDATE l y n x'" { assumption }
  have lj "j < UPDATE l y n y'" { assumption }
  cases "(x':num) = y"
  { have other "~(y' = (y:num))" { intro; have e "x' = (y':num)" { rewrite [h13, h14] }; absurd }
    have top "q y = Unique" { unfold_at ui [h13]; assumption }
    have px "p x = Unique" { note t h7; simp }
    have nr "~readable q x" { note t h7; simp }
    note rp h5 "y'"
    have nx "~(x = (y':num))" { intro; have e "readable q x" { rewrite [h14]; assumption }; absurd }
    note f1 update_same "l" "y" "n" "y'"
    note f2 update_same "b" "y" "b x + e" "y'"
    unfold_at li [h13, update_at]; unfold_at lj [f1]
    have k "e + i < l x" { arith }
    note no h3 "x" "y'" "e + i" "j"
    rewrite [h13, f2, update_at, add_assoc]; assumption }
  { note f1 update_same "l" "y" "n" "x'"
    note f2 update_same "b" "y" "b x + e" "x'"
    unfold_at li [f1]
    have pu "p x' = Unique" { note t h6 "x'"; simp }
    have nx "~(x' = (x:num))" { note t h6 "x'"; simp }
    cases "(y':num) = y"
    { unfold_at lj [h15, update_at]
      have k "e + j < l x" { arith }
      note no h3 "x'" "x" "i" "e + j"
      rewrite [h15, f2, update_at, add_assoc]; assumption }
    { note f3 update_same "l" "y" "n" "y'"
      note f4 update_same "b" "y" "b x + e" "y'"
      unfold_at lj [f3]
      note rp h5 "y'"
      note no h3 "x'" "y'" "i" "j"
      rewrite [f2, f4]; assumption } }
qed

theorem allowed_enter: !R W p q x y e n l b.
  narrows p q x y /\ e + n <= l x /\ allowed R W p l b ==>
  allowed R W q (UPDATE l y n) (UPDATE b y (b x + e))
proof
  intro; unfold_at h1 [narrows_def]; unfold_at h3 [allowed_def]
  note live readable_live "p" "x"
  note room h3 "x"
  unfold [allowed_def]; conjs >> intro1 >> intro1
  { cases "(x':num) = y"
    { rewrite [h11, update_at]; arith }
    { note f1 update_same "l" "y" "n" "x'"
      note f2 update_same "b" "y" "b x + e" "x'"
      note a h4 "x'"
      note c h3 "x'"
      rewrite [f1, f2]; assumption } }
  { intro
    have rd "readable q x'" { assumption }
    have li "i < UPDATE l y n x'" { assumption }
    cases "(x':num) = y"
    { unfold_at li [h12, update_at]
      have k "e + i < l x" { arith }
      rewrite [h12, update_at, add_assoc]; apply h8 >> assumption }
    { note f1 update_same "l" "y" "n" "x'"
      note f2 update_same "b" "y" "b x + e" "x'"
      unfold_at li [f1]
      note rp h5 "x'"
      rewrite [f2]; apply h8 >> assumption } }
  { intro
    have ui "q x' = Unique" { assumption }
    have li "i < UPDATE l y n x'" { assumption }
    cases "(x':num) = y"
    { unfold_at li [h12, update_at]; unfold_at ui [h12]
      have px "p x = Unique" { note t h7; simp }
      have k "e + i < l x" { arith }
      rewrite [h12, update_at, add_assoc]; apply h9 >> assumption }
    { note f1 update_same "l" "y" "n" "x'"
      note f2 update_same "b" "y" "b x + e" "x'"
      unfold_at li [f1]
      have pu "p x' = Unique" { note t h6 "x'"; simp }
      rewrite [f2]; apply h9 >> assumption } }
qed

theorem perm_apart: !(p:num -> perm) x y. readable p x /\ p y = Dead ==> ~(x = y)
proof
  intro; note live readable_live "p" "x"
  unfold_at live [h3]; absurd
qed

theorem lend_at: !p x y. lend p x y y = Unique /\
  (~(x = y) ==> lend p x y x = Locked) /\
  (!z. ~(z = x) /\ ~(z = y) ==> lend p x y z = p z)
proof intro; unfold [lend_def]; conjs >> intro >> simp [UPDATE_def] qed

theorem share_at: !p x y. share p x y y = Shared /\
  (~(x = y) ==> share p x y x = Shared) /\
  (!z. ~(z = x) /\ ~(z = y) ==> share p x y z = p z)
proof intro; unfold [share_def]; conjs >> intro >> simp [UPDATE_def] qed

theorem lend_other: !p x y z. ~(z = y) ==> lend p x y z = (if z = x then Locked else p z)
proof intro; simp [lend_def, UPDATE_def] qed

theorem share_other: !p x y z. ~(z = y) ==> share p x y z = (if z = x then Shared else p z)
proof intro; simp [share_def, UPDATE_def] qed

theorem readable_lend: !p x y z. ~(z = y) /\ readable (lend p x y) z ==> ~(z = x) /\ readable p z
proof
  intro; note e lend_other "p" "x" "y" "z"
  unfold_at h2 [readable_def, e]
  unfold [readable_def]
  cases "(z:num) = x"
  { simp_at h2 }
  { simp_at h2; split { assumption } { assumption } }
qed

theorem lend_narrows: !p x y. p x = Unique /\ p y = Dead ==> narrows p (lend p x y) x y
proof
  intro
  note rx unique_readable "p" "x"
  note ne perm_apart "p" "x" "y"
  note at lend_at "p" "x" "y"
  unfold [narrows_def]; conjs >> intro1
  { assumption }
  { intro; note e lend_other "p" "x" "y" "z"
    cases "(z:num) = x"
    { unfold_at h5 [h6, h1]; simp_at h5 }
    { unfold_at h3 [e]; simp_at h3 } }
  { intro; note r readable_lend "p" "x" "y" "z"; simp }
  { intro; note e lend_other "p" "x" "y" "z"
    unfold_at h3 [e]
    cases "(z:num) = x" { simp_at h3 } { simp_at h3; split >> assumption } }
  { intro; split { assumption }
    { intro; unfold_at h4 [readable_def]
      note lx lend_other "p" "x" "y" "x"
      simp_at h4 } }
qed

theorem share_narrows: !p x y. readable p x /\ p y = Dead ==> narrows p (share p x y) x y
proof
  intro
  note live readable_live "p" "x"
  note ne perm_apart "p" "x" "y"
  note at share_at "p" "x" "y"
  unfold [narrows_def]; conjs >> intro1
  { assumption }
  { intro; note e share_other "p" "x" "y" "z"
    cases "(z:num) = x"
    { unfold_at h5 [h6]; absurd }
    { unfold_at h3 [e]; simp_at h3 } }
  { intro; note e share_other "p" "x" "y" "z"
    unfold_at h3 [readable_def, e]
    cases "(z:num) = x"
    { rewrite [h5]; assumption }
    { unfold [readable_def]; simp_at h3; assumption } }
  { intro; note e share_other "p" "x" "y" "z"
    unfold_at h3 [e]
    cases "(z:num) = x" { simp_at h3 } { simp_at h3; split >> assumption } }
  { simp_at h3 }
qed

theorem kept_trans: !p l b l1 b1 l2 b2. kept p l b l1 b1 /\ kept p l1 b1 l2 b2 ==> kept p l b l2 b2
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [kept_def]
  unfold [kept_def]; intro1; intro1
  note one h1 "x"; note two h2 "x"; simp
qed

theorem kept_refl: !p l b. kept p l b l b
proof intro; unfold [kept_def]; intro; simp qed

theorem apart_kept: !p l b l1 b1. apart p l b /\ kept p l b l1 b1 ==> apart p l1 b1
proof
  intro; unfold_at h1 [apart_def]; unfold_at h2 [kept_def]
  unfold [apart_def]; intro1; intro1; intro1; intro1; intro1
  note rx unique_readable "p" "x"
  note lx readable_live "p" "x"
  note ly readable_live "p" "y"
  note kx h2 "x"; note ky h2 "y"
  have li "i < l x" { have t "i < l1 x" { assumption }; unfold_at t [kx]; assumption }
  have lj "j < l y" { have t "j < l1 y" { assumption }; unfold_at t [ky]; assumption }
  rewrite [kx, ky]; apply h1 >> assumption
qed

theorem allowed_kept: !R W p l b l1 b1. allowed R W p l b /\ kept p l b l1 b1 ==> allowed R W p l1 b1
proof
  intro; unfold_at h1 [allowed_def]; unfold_at h2 [kept_def]
  unfold [allowed_def]; conjs >> intro1 >> intro1
  { note k h2 "x"; note t h1 "x"; rewrite [k]; assumption }
  { intro
    note lx readable_live "p" "x"; note k h2 "x"
    have li "i < l x" { have t "i < l1 x" { assumption }; unfold_at t [k]; assumption }
    rewrite [k]; apply h3 >> assumption }
  { intro
    note rx unique_readable "p" "x"
    note lx readable_live "p" "x"; note k h2 "x"
    have li "i < l x" { have t "i < l1 x" { assumption }; unfold_at t [k]; assumption }
    rewrite [k]; apply h4 >> assumption }
qed

theorem owned_kept: !p l b l1 b1 q. kept p l b l1 b1 /\ owned p l1 b1 q ==> owned p l b q
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [owned_def]
  note rx unique_readable "p" "x"
  note lx readable_live "p" "x"; note k h1 "x"
  unfold [owned_def]; exists "x" "i"; conjs
  { assumption }
  { have t "i < l1 x" { assumption }; unfold_at t [k]; assumption }
  { have t "q = b1 x + i" { assumption }; unfold_at t [k]; assumption }
qed

theorem owned_enter: !p q x y e n l b z.
  narrows p q x y /\ e + n <= l x /\
  owned q (UPDATE l y n) (UPDATE b y (b x + e)) z ==> owned p l b z
proof
  intro; unfold_at h1 [narrows_def]; unfold_at h3 [owned_def]
  have ui "q x' = Unique" { assumption }
  have li "i < UPDATE l y n x'" { assumption }
  have at "z = UPDATE b y (b x + e) x' + i" { assumption }
  unfold [owned_def]
  cases "(x':num) = y"
  { unfold_at ui [h10]; note t h7
    unfold_at li [h10, update_at]; unfold_at at [h10, update_at]
    exists "x" "e + i"; conjs { simp } { arith } { arith } }
  { note f1 update_same "l" "y" "n" "x'"
    note f2 update_same "b" "y" "b x + e" "x'"
    unfold_at li [f1]; unfold_at at [f2]
    note t h6 "x'"
    exists "x'" "i"; conjs { simp } { assumption } { assumption } }
qed

theorem outside_loan: !p x y e n l b i.
  p x = Unique /\ p y = Dead /\ apart p l b /\ i < l x /\ ~(e <= i /\ i < e + n) ==>
  ~owned (lend p x y) (UPDATE l y n) (UPDATE b y (b x + e)) (b x + i)
proof
  intro
  have nr "narrows p (lend p x y) x y" { apply lend_narrows >> assumption }
  note rx unique_readable "p" "x"
  have out "~(e <= i /\ i < e + n)" { assumption }
  have ap "apart p l b" { assumption }
  unfold_at nr [narrows_def]; unfold_at h6 [owned_def]
  have li "i' < UPDATE l y n x'" { assumption }
  have at "b x + i = UPDATE b y (b x + e) x' + i'" { assumption }
  cases "(x':num) = y"
  { unfold_at li [h13, update_at]; unfold_at at [h13, update_at]
    have e "e <= i /\ i < e + n" { split >> arith }
    absurd }
  { note f1 update_same "l" "y" "n" "x'"
    note f2 update_same "b" "y" "b x + e" "x'"
    unfold_at li [f1]; unfold_at at [f2]
    note t h9 "x'"
    have u "p x' = Unique" { simp }
    have ne "~(x' = (x:num))" { simp }
    unfold_at ap [apart_def]
    note no h16 "x'" "x" "i'" "i"
    have eq "b x' + i' = b x + i" { arith }
    absurd }
qed

theorem splice_in: !f e n g i. e <= i /\ i < e + n ==> splice f e n g i = g (DIFF i e)
proof intro; simp [splice_def] qed

theorem splice_out: !f e n g i. ~(e <= i /\ i < e + n) ==> splice f e n g i = f i
proof intro; unfold [splice_def]; rewrite [h1, cond_false] qed

theorem kept_exit: !p q y n c l b l1 b1.
  p y = Dead /\ (!z. ~(z = y) /\ ~(p z = Dead) ==> ~(q z = Dead)) /\
  kept q (UPDATE l y n) (UPDATE b y c) l1 b1 ==> kept p l b l1 b1
proof
  intro; unfold_at h3 [kept_def]
  unfold [kept_def]; intro1; intro1
  have live "~(p x = Dead)" { assumption }
  have ne "~(x = (y:num))" { intro; unfold_at live [h5]; absurd }
  note lq h2 "x"
  note k h3 "x"
  note f1 update_same "l" "y" "n" "x"
  note f2 update_same "b" "y" "c" "x"
  unfold_at k [f1, f2]
  split >> assumption
qed

theorem lend_live: !p x y z. ~(z = y) /\ ~(p z = Dead) ==> ~(lend p x y z = Dead)
proof
  intro1; intro1; intro1; intro1; intro1
  note e lend_other "p" "x" "y" "z"
  rewrite [e]
  cases "(z:num) = x" >> simp
qed

theorem share_live: !p x y z. ~(z = y) /\ ~(p z = Dead) ==> ~(share p x y z = Dead)
proof
  intro1; intro1; intro1; intro1; intro1
  note e share_other "p" "x" "y" "z"
  rewrite [e]
  cases "(z:num) = x" >> simp
qed

theorem matches_return: !p x y e n l b a m l1 b1 a1 m1.
  p x = Unique /\ p y = Dead /\ e + n <= l x /\ apart p l b /\ matches p l a b m /\
  matches (lend p x y) l1 a1 b1 m1 /\
  kept (lend p x y) (UPDATE l y n) (UPDATE b y (b x + e)) l1 b1 /\
  (!z. ~owned (lend p x y) (UPDATE l y n) (UPDATE b y (b x + e)) z ==> m1 z = m z) ==>
  matches p l1 (UPDATE a1 x (splice (a x) e n (a1 y))) b1 m1 /\ kept p l b l1 b1
proof
  intro
  note rx unique_readable "p" "x"
  note ne perm_apart "p" "x" "y"
  note at lend_at "p" "x" "y"
  have kp "kept p l b l1 b1"
    { apply kept_exit "p" "lend p x y" "y" "n" "b x + e"
      { assumption }
      { intro1; intro1; apply lend_live >> assumption }
      { assumption } }
  split
  { unfold_at h7 [kept_def]
    have uy "lend p x y y = Unique" { simp }
    have ly "~(lend p x y y = Dead)" { rewrite [uy]; simp }
    note ky h7 "y"
    have ll "l1 y = n" { rewrite [ky, update_at] }
    have bb "b1 y = b x + e" { rewrite [ky, update_at] }
    note ry unique_readable "lend p x y" "y"
    have inner "!i. i < n ==> a1 y i = m1 (b x + (e + i))"
      { intro; unfold_at h6 [matches_def]
        note t h6 "y" "i"
        unfold_at t [ll, bb, add_assoc]
        apply h10 >> assumption }
    have keep "!z. ~(p z = Dead) ==> l1 z = l z /\ b1 z = b z" { unfold_at kp [kept_def]; assumption }
    unfold [matches_def]; intro1; intro1; intro1
    have rd "readable p x'" { assumption }
    note lx readable_live "p" "x'"
    note kx keep "x'"
    have li "i < l x'" { have t "i < l1 x'" { assumption }; unfold_at t [kx]; assumption }
    rewrite [kx]
    cases "(x':num) = x"
    { have xx "x' = (x:num)" { assumption }
      have lx2 "i < l x" { unfold_at li [xx]; assumption }
      rewrite [xx, update_at]
      cases "e <= i /\ i < e + n"
      { note sp splice_in "a x" "e" "n" "a1 y" "i"
        note d diff_spec "i" "e"
        have small "DIFF i e < n" { arith }
        note v inner "DIFF i e"
        have dd "e + DIFF i e = i" { arith }
        rewrite [sp, v, dd] }
      { note sp splice_out "a x" "e" "n" "a1 y" "i"
        note same outside_loan "p" "x" "y" "e" "n" "l" "b" "i"
        note fr h8 "b x + i"
        unfold_at h5 [matches_def]
        note old h5 "x" "i"
        rewrite [sp, fr]; assumption } }
    { note f1 update_same "a1" "x" "splice (a x) e n (a1 y)" "x'"
      have ny "~(x' = (y:num))" { intro; have t "~(p x' = Dead)" { assumption }; unfold_at t [h12]; absurd }
      have lo "lend p x y x' = p x'" { simp }
      have rq "readable (lend p x y) x'" { unfold [readable_def]; rewrite [lo]; unfold_at rd [readable_def]; assumption }
      unfold_at h6 [matches_def]
      have lj "i < l1 x'" { rewrite [kx]; assumption }
      note v h6 "x'" "i"
      rewrite [f1, v, kx] } }
  { assumption }
qed

theorem matches_share: !p x y l a b m.
  p y = Dead /\ matches (share p x y) l a b m ==> matches p l a b m
proof
  intro; unfold_at h2 [matches_def]
  unfold [matches_def]; intro1; intro1; intro1
  have rd "readable p x'" { assumption }
  note lx readable_live "p" "x'"
  have ny "~(x' = (y:num))" { intro; unfold_at lx [h5]; absurd }
  note e share_other "p" "x" "y" "x'"
  have rq "readable (share p x y) x'"
    { unfold [readable_def]; rewrite [e]
      cases "(x':num) = x" { simp } { unfold_at rd [readable_def]; simp } }
  apply h2 >> assumption
qed

theorem matches_write: !p x i v l a b m.
  p x = Unique /\ i < l x /\ apart p l b /\ matches p l a b m ==>
  matches p l (UPDATE a x (UPDATE (a x) i v)) b (UPDATE m (b x + i) v)
proof
  intro; unfold_at h3 [apart_def]; unfold_at h4 [matches_def]
  unfold [matches_def]; intro1; intro1; intro1
  have rd "readable p x'" { assumption }
  have lj "i' < l x'" { assumption }
  note old h4 "x'" "i'"
  cases "(x':num) = x"
  { have xx "x' = (x:num)" { assumption }
    rewrite [xx, update_at]
    cases "(i':num) = i"
    { have ii "i' = (i:num)" { assumption }
      rewrite [ii, update_at] }
    { note f1 update_same "(a:num -> num -> num) x" "i" "v" "i'"
      have ne "~(b x + i' = b x + i)" { simp }
      note f2 update_same "m" "b x + i" "v" "b x + i'"
      unfold_at old [xx]
      rewrite [f1, f2]; assumption } }
  { note f1 update_same "a" "x" "UPDATE (a x) i v" "x'"
    have ne "~(x = (x':num))" { intro; have t "x' = (x:num)" { simp }; absurd }
    note no h3 "x" "x'" "i" "i'"
    have no2 "~(b x' + i' = b x + i)" { intro; have t "b x + i = b x' + i'" { simp }; absurd }
    note f2 update_same "m" "b x + i" "v" "b x' + i'"
    rewrite [f1, f2]; assumption }
qed

theorem borrow_sound: !c s l a s1 l1 a1. exec c s l a s1 l1 a1 ==> !p b m R W.
  ccheck c p /\ matches p l a b m /\ apart p l b /\ allowed R W p l b ==>
  ?b1 m1. mexec R W c s l b m s1 l1 b1 m1 /\ matches p l1 a1 b1 m1 /\
    kept p l b l1 b1 /\ (!q. ~owned p l b q ==> m1 q = m q)
proof
  apply exec_induct
  { intro; exists "b" "m"; conjs
    { apply mexec_rule1 } { assumption } { apply kept_refl } { intro; simp } }
  { intro; unfold_at h2 [ccheck_def]
    note v acheck_sound "e" "p" "s" "l" "a" "b" "m" "R" "W"
    have vv "aval e s l (view b m) = aval e s l a" { simp }
    have vm "amem e R s l b m" { simp }
    exists "b" "m"; conjs
    { note r mexec_rule2 "R" "W" "x" "e" "s" "l" "b" "m"
      unfold_at r [vv]; assumption }
    { assumption } { apply kept_refl } { intro; simp } }
  { intro; unfold_at h4 [ccheck_def]
    note v acheck_sound "i" "p" "s" "l" "a" "b" "m" "R" "W"
    note w acheck_sound "e" "p" "s" "l" "a" "b" "m" "R" "W"
    have iv "aval i s l (view b m) = aval i s l a" { simp }
    have ev "aval e s l (view b m) = aval e s l a" { simp }
    have im "amem i R s l b m" { simp }
    have em "amem e R s l b m" { simp }
    note rx unique_readable "p" "x"
    note lx readable_live "p" "x"
    have ok "allowed R W p l b" { assumption }
    unfold_at h7 [allowed_def]
    note rm h7 "x"
    have small "b x + aval i s l (view b m) < WORD" { rewrite [iv]; arith }
    have wr "W (b x + aval i s l (view b m))" { rewrite [iv]; apply h11 >> assumption }
    note r mexec_rule3 "R" "W" "x" "i" "e" "s" "l" "b" "m"
    unfold_at r [iv, ev]
    exists "b" "UPDATE m (b x + aval i s l a) (MOD (aval e s l a) 256)"; conjs
    { assumption }
    { apply matches_write >> assumption }
    { apply kept_refl }
    { intro1; intro1
      have no "~owned p l b q" { assumption }
      have ne "~(q = b x + aval i s l a)"
        { intro; have o "owned p l b q" { unfold [owned_def]; exists "x" "aval i s l a"; conjs >> assumption }; absurd }
      apply update_same; assumption } }
  { intro; unfold_at h3 [ccheck_def]
    obtain "?b1 m1. mexec R W c s l b m s1 l1 b1 m1 /\ matches p l1 a1 b1 m1 /\ kept p l b l1 b1 /\ (!q. ~owned p l b q ==> m1 q = m q)"
      { apply h1 >> assumption }
    have ap "apart p l1 b1" { apply apart_kept "p" "l" "b" >> assumption }
    have al "allowed R W p l1 b1" { apply allowed_kept "R" "W" "p" "l" "b" >> assumption }
    have k1 "kept p l b l1 b1" { assumption }
    have f1 "!q. ~owned p l b q ==> m1 q = m q" { assumption }
    obtain "?b2 m2. mexec R W d s1 l1 b1 m1 s2 l2 b2 m2 /\ matches p l2 a2 b2 m2 /\ kept p l1 b1 l2 b2 /\ (!q. ~owned p l1 b1 q ==> m2 q = m1 q)"
      { apply h2 >> assumption }
    have f2 "!q. ~owned p l1 b1 q ==> m2 q = m1 q" { assumption }
    exists "b2" "m2"; conjs
    { apply mexec_rule4 "R" "W" "c" "d" "s" "l" "b" "m" "s1" "l1" "b1" "m1" >> assumption }
    { assumption }
    { apply kept_trans "p" "l" "b" "l1" "b1" >> assumption }
    { intro1; intro1
      have no "~owned p l b q" { assumption }
      have no1 "~owned p l1 b1 q" { intro; note o owned_kept "p" "l" "b" "l1" "b1" "q"; absurd }
      note e1 f1 "q"; note e2 f2 "q"
      rewrite [e2, e1] } }
  { intro; unfold_at h4 [ccheck_def]
    note g bcheck_sound "b" "p" "s" "l" "a" "b'" "m" "R" "W"
    have gm "bmem b R s l b' m" { simp }
    have gv "bval b s l (view b' m)" { simp }
    obtain "?b1 m1. mexec R W c s l b' m s1 l1 b1 m1 /\ matches p l1 a1 b1 m1 /\ kept p l b' l1 b1 /\ (!q. ~owned p l b' q ==> m1 q = m q)"
      { apply h3 >> assumption }
    exists "b1" "m1"; conjs
    { apply mexec_rule5 >> assumption } { assumption } { assumption } { assumption } }
  { intro; unfold_at h4 [ccheck_def]
    note g bcheck_sound "b" "p" "s" "l" "a" "b'" "m" "R" "W"
    have gm "bmem b R s l b' m" { simp }
    have gv "~bval b s l (view b' m)" { simp }
    obtain "?b1 m1. mexec R W d s l b' m s1 l1 b1 m1 /\ matches p l1 a1 b1 m1 /\ kept p l b' l1 b1 /\ (!q. ~owned p l b' q ==> m1 q = m q)"
      { apply h3 >> assumption }
    exists "b1" "m1"; conjs
    { apply mexec_rule6 >> assumption } { assumption } { assumption } { assumption } }
  { intro; unfold_at h3 [ccheck_def]
    note g bcheck_sound "b" "p" "s" "l" "a" "b'" "m'" "R" "W"
    have gm "bmem b R s l b' m'" { simp }
    have gv "~bval b s l (view b' m')" { simp }
    exists "b'" "m'"; conjs
    { apply mexec_rule7 >> assumption } { assumption } { apply kept_refl } { intro; simp } }
  { intro; have whole "ccheck (While b inv m c) p" { assumption }
    have body "ccheck c p" { unfold_at whole [ccheck_def]; assumption }
    have guard "bcheck b p" { unfold_at whole [ccheck_def]; assumption }
    note g bcheck_sound "b" "p" "s" "l" "a" "b'" "m'" "R" "W"
    have gm "bmem b R s l b' m'" { simp }
    have gv "bval b s l (view b' m')" { simp }
    obtain "?b1 m1. mexec R W c s l b' m' s1 l1 b1 m1 /\ matches p l1 a1 b1 m1 /\ kept p l b' l1 b1 /\ (!q. ~owned p l b' q ==> m1 q = m' q)"
      { apply h3 >> assumption }
    have ap "apart p l1 b1" { apply apart_kept "p" "l" "b'" >> assumption }
    have al "allowed R W p l1 b1" { apply allowed_kept "R" "W" "p" "l" "b'" >> assumption }
    have k1 "kept p l b' l1 b1" { assumption }
    have f1 "!q. ~owned p l b' q ==> m1 q = m' q" { assumption }
    obtain "?b2 m2. mexec R W (While b inv m c) s1 l1 b1 m1 s2 l2 b2 m2 /\ matches p l2 a2 b2 m2 /\ kept p l1 b1 l2 b2 /\ (!q. ~owned p l1 b1 q ==> m2 q = m1 q)"
      { apply h4 >> assumption }
    have f2 "!q. ~owned p l1 b1 q ==> m2 q = m1 q" { assumption }
    exists "b2" "m2"; conjs
    { apply mexec_rule8 "R" "W" "b" "inv" "m" "c" "s" "l" "b'" "m'" "s1" "l1" "b1" "m1" >> assumption }
    { assumption }
    { apply kept_trans "p" "l" "b'" "l1" "b1" >> assumption }
    { intro1; intro1
      have no "~owned p l b' q" { assumption }
      have no1 "~owned p l1 b1 q" { intro; note o owned_kept "p" "l" "b'" "l1" "b1" "q"; absurd }
      note e1 f1 "q"; note e2 f2 "q"
      rewrite [e2, e1] } }
  { intro; unfold_at h1 [fits_def]; unfold_at h3 [ccheck_def]
    note v acheck_sound "e" "p" "s" "l" "a" "b" "m" "R" "W"
    note w acheck_sound "n" "p" "s" "l" "a" "b" "m" "R" "W"
    have ev "aval e s l (view b m) = aval e s l a" { simp }
    have nv "aval n s l (view b m) = aval n s l a" { simp }
    have em "amem e R s l b m" { simp }
    have nm "amem n R s l b m" { simp }
    have nr "narrows p (lend p x y) x y" { apply lend_narrows >> assumption }
    have fit "aval e s l a + aval n s l a <= l x" { assumption }
    note rx unique_readable "p" "x"
    note lx readable_live "p" "x"
    have rooms "!x. ~(p x = Dead) ==> b x + l x < WORD"
      { have t "allowed R W p l b" { assumption }; unfold_at t [allowed_def]; assumption }
    note rm rooms "x"
    have small "b x + aval e s l (view b m) < WORD" { rewrite [ev]; arith }
    obtain "?b1 m1. mexec R W c s (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) m s1 l1 b1 m1 /\ matches (lend p x y) l1 a1 b1 m1 /\ kept (lend p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) l1 b1 /\ (!q. ~owned (lend p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q ==> m1 q = m q)"
      { apply h2
        { assumption }
        { apply matches_enter "p" >> assumption }
        { apply apart_enter "p" >> assumption }
        { apply allowed_enter "R" "W" "p" >> assumption } }
    have run "mexec R W c s (UPDATE l y (aval n s l (view b m))) (UPDATE b y (b x + aval e s l (view b m))) m s1 l1 b1 m1"
      { rewrite [ev, nv]; assumption }
    have fr "!q. ~owned (lend p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q ==> m1 q = m q" { assumption }
    note back matches_return "p" "x" "y" "aval e s l a" "aval n s l a" "l" "b" "a" "m" "l1" "b1" "a1" "m1"
    exists "b1" "m1"; conjs
    { apply mexec_rule9 >> assumption }
    { simp }
    { simp }
    { intro1; intro1
      have no "~owned p l b q" { assumption }
      have no1 "~owned (lend p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q"
        { intro; note o owned_enter "p" "lend p x y" "x" "y" "aval e s l a" "aval n s l a" "l" "b" "q"; absurd }
      apply fr; assumption } }
  { intro; unfold_at h1 [fits_def]; unfold_at h3 [ccheck_def]
    note v acheck_sound "e" "p" "s" "l" "a" "b" "m" "R" "W"
    note w acheck_sound "n" "p" "s" "l" "a" "b" "m" "R" "W"
    have ev "aval e s l (view b m) = aval e s l a" { simp }
    have nv "aval n s l (view b m) = aval n s l a" { simp }
    have em "amem e R s l b m" { simp }
    have nm "amem n R s l b m" { simp }
    have nr "narrows p (share p x y) x y" { apply share_narrows >> assumption }
    have fit "aval e s l a + aval n s l a <= l x" { assumption }
    have rx "readable p x" { assumption }
    note lx readable_live "p" "x"
    have rooms "!x. ~(p x = Dead) ==> b x + l x < WORD"
      { have t "allowed R W p l b" { assumption }; unfold_at t [allowed_def]; assumption }
    note rm rooms "x"
    have small "b x + aval e s l (view b m) < WORD" { rewrite [ev]; arith }
    obtain "?b1 m1. mexec R W c s (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) m s1 l1 b1 m1 /\ matches (share p x y) l1 a1 b1 m1 /\ kept (share p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) l1 b1 /\ (!q. ~owned (share p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q ==> m1 q = m q)"
      { apply h2
        { assumption }
        { apply matches_enter "p" >> assumption }
        { apply apart_enter "p" >> assumption }
        { apply allowed_enter "R" "W" "p" >> assumption } }
    have run "mexec R W c s (UPDATE l y (aval n s l (view b m))) (UPDATE b y (b x + aval e s l (view b m))) m s1 l1 b1 m1"
      { rewrite [ev, nv]; assumption }
    have fr "!q. ~owned (share p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q ==> m1 q = m q" { assumption }
    have kp "kept p l b l1 b1"
      { apply kept_exit "p" "share p x y" "y" "aval n s l a" "b x + aval e s l a"
        { assumption }
        { intro1; intro1; apply share_live >> assumption }
        { assumption } }
    exists "b1" "m1"; conjs
    { apply mexec_rule10 >> assumption }
    { apply matches_share "p" "x" "y" >> assumption }
    { assumption }
    { intro1; intro1
      have no "~owned p l b q" { assumption }
      have no1 "~owned (share p x y) (UPDATE l y (aval n s l a)) (UPDATE b y (b x + aval e s l a)) q"
        { intro; note o owned_enter "p" "share p x y" "x" "y" "aval e s l a" "aval n s l a" "l" "b" "q"; absurd }
      apply fr; assumption } }
  { intro; exists "b" "m"; conjs
    { apply mexec_rule11 } { assumption } { apply kept_refl } { intro; simp } }
qed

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
