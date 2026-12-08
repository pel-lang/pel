define stack R W (r:num -> num) n =
  MOD (r 31) 16 = 0 /\ n <= r 31 /\ (!q. r 31 <= q + n /\ q < r 31 ==> R q /\ W q);

define safe R (r:num -> num) n = \q. R q /\ ~(r 31 <= q + n /\ q < r 31);

define reads U (h:num -> num) b n (g:num -> num) =
  b + n < WORD /\ (!i. i < n ==> U (b + i) /\ h (b + i) = g i);

define readq U (h:num -> num) b n (g:num -> num) =
  b + 8 * n < WORD /\ (!p. b <= p /\ p < b + 8 * n ==> U p) /\ (!i. i < n ==> load 8 h (b + 8 * i) = g i);

define meets f q n (M:(num -> num) -> num -> bool) Z = !R W r z c h (Q:num -> (num -> num) -> bool) nf vf.
  fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==>
  ?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\
    abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p);

define views U V (b:num -> num) (l:num -> num) (h:num -> num) E (a:num -> num -> num) =
  allowed U V E l b /\ matches E l a b h /\ apart E l b;

theorem only_one: !u y. UPDATE (\y:num. Dead) u Unique y = Unique ==> y = u
proof
  intro1; intro1; intro; have t "UPDATE (\y:num. Dead) u Unique y = Unique" { assumption }
  cases "y = (u:num)" { assumption } { have ne "~(y = (u:num))" { assumption }; have ny "~(u = (y:num))" { intro; have q "y = (u:num)" { arith }; absurd }; simp_at t [UPDATE_def, ne, ny] }
qed

theorem only_add: !E n u. (!y. E y = Unique ==> y = u) ==> !y. UPDATE E n Shared y = Unique ==> y = u
proof
  intro1; intro1; intro1; intro1; intro1; intro
  have only "!y. E y = Unique ==> y = u" { assumption }
  have t "UPDATE E n Shared y = Unique" { assumption }
  cases "y = (n:num)"
  { have e "y = (n:num)" { assumption }; simp_at t [e, update_at] }
  { have ne "~(y = (n:num))" { assumption }; have o "UPDATE E n Shared y = E y" { apply update_same; assumption }; simp_at t [o]; apply only; assumption }
qed

theorem only_more: !(E:num -> perm) u (P:num -> bool). (!y. E y = Unique ==> P y) ==> !y. UPDATE E u Unique y = Unique ==> y = u \/ P y
proof
  intro1; intro1; intro1; intro1; intro1; intro
  cases "y = (u:num)"
  { left; assumption }
  { right; have ne "~(y = (u:num))" { assumption }
    have o "UPDATE E u Unique y = E y" { apply update_same; assumption }
    have t "UPDATE E u Unique y = Unique" { assumption }
    simp_at t [o]; apply h1; assumption }
qed

theorem only_keep: !(E:num -> perm) n (P:num -> bool). (!y. E y = Unique ==> P y) ==> !y. UPDATE E n Shared y = Unique ==> P y
proof
  intro1; intro1; intro1; intro1; intro1; intro
  have t "UPDATE E n Shared y = Unique" { assumption }
  cases "y = (n:num)"
  { have e "y = (n:num)" { assumption }; simp_at t [e, update_at] }
  { have ne "~(y = (n:num))" { assumption }
    have o "UPDATE E n Shared y = E y" { apply update_same; assumption }
    simp_at t [o]; apply h1; assumption }
qed

datatype moves = Stay | Move num num moves;

primrec mcode:
  (!rest. mcode Stay rest = rest) /\
  (!d n m rest. mcode (Move d n m) rest = Cons (Mov d n) (mcode m rest));

primrec mlen: mlen Stay = 0 /\ (!d n m. mlen (Move d n m) = mlen m + 4);

primrec moved:
  (!(r:num -> num). moved Stay r = r) /\
  (!d n m r. moved (Move d n m) r = moved m (UPDATE r d (r n)));

theorem moves_run: !m f R W rest p r z c h nf vf.
  installed (mcode m rest) f p /\ p + mlen m < WORD ==>
  reaches f R W (Mach r z c p h nf vf) (Mach (moved m r) z c (p + mlen m) h nf vf) /\
    installed rest f (p + mlen m)
proof
  apply moves_induct
  { intro; unfold_at h1 [mcode_def]; rewrite [moved_def, mlen_def]
    have e "p + 0 = p" { simp }
    rewrite [e]; split { apply reaches_rule1 } { assumption } }
  { intro; unfold_at h2 [mcode_def, installed_def]; unfold_at h3 [mlen_def]
    rewrite [moved_def, mlen_def]
    have i1 "f p = Mov x0 x1" { assumption }
    have w "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
    have e "p + (mlen x2 + 4) = p + 4 + mlen x2" { arith }
    note t h1 "f" "R" "W" "rest" "p + 4" "UPDATE r x0 (r x1)" "z" "c" "h"
    have both "reaches f R W (Mach (UPDATE r x0 (r x1)) z c (p + 4) h nf vf) (Mach (moved x2 (UPDATE r x0 (r x1))) z c (p + 4 + mlen x2) h nf vf) /\ installed rest f (p + 4 + mlen x2)"
      { apply h1 >> assumption | arith }
    rewrite [e]; split
    { apply reaches_rule2; rewrite [step_def, i1, go_def, w]; simp }
    { simp } }
qed

datatype spills = Kept | Spill num spills;

primrec slen: slen Kept = 0 /\ (!t m. slen (Spill t m) = slen m + 8);

primrec clen: clen Kept = 0 /\ (!t m. clen (Spill t m) = clen m + 4);

primrec has: (!(y:num). has Kept y <=> F) /\ (!t m y. has (Spill t m) y <=> y = t \/ has m y);

primrec scode:
  (!(i:num) rest. scode Kept i rest = rest) /\
  (!t m i rest. scode (Spill t m) i rest = Cons (Strx t i) (scode m (i + 8) rest));

primrec lcode:
  (!(i:num) rest. lcode Kept i rest = rest) /\
  (!t m i rest. lcode (Spill t m) i rest = Cons (Ldrx t i) (lcode m (i + 8) rest));

primrec pushed:
  (!(i:num) (r:num -> num) (h:num -> num). pushed Kept i r h = h) /\
  (!t m i r h. pushed (Spill t m) i r h = pushed m (i + 8) r (store 8 h (r 31 + i) (r t)));

primrec popped:
  (!(i:num) (r:num -> num) (h:num -> num). popped Kept i r h = r) /\
  (!t m i r h. popped (Spill t m) i r h = popped m (i + 8) (UPDATE r t (load 8 h (r 31 + i))) h);

primrec slots:
  (!(i:num) (v:num -> num) (h:num -> num) (a:num). slots Kept i v h a <=> T) /\
  (!t m i v h a. slots (Spill t m) i v h a <=> load 8 h (a + i) = v t /\ slots m (i + 8) v h a);

theorem pushed_outside: !m i r h q. q < r 31 + i \/ r 31 + i + slen m <= q ==>
  pushed m i r h q = h q
proof
  apply spills_induct
  { intro; rewrite [pushed_def] }
  { intro; unfold_at h2 [slen_def]; rewrite [pushed_def]
    have e "pushed x1 (i + 8) r (store 8 h (r 31 + i) (r x0)) q = store 8 h (r 31 + i) (r x0) q"
      { apply h1; cases h2 { left; arith } { right; arith } }
    have o "store 8 h (r 31 + i) (r x0) q = h q"
      { apply store_outside; cases h2 { left; assumption } { right; arith } }
    rewrite [e, o] }
qed

theorem slots_pushed: !m i r h. (!y. r y < WORD) ==> slots m i r (pushed m i r h) (r 31)
proof
  apply spills_induct
  { intro; simp }
  { intro; rewrite [slots_def, pushed_def]; split
    { have e "load 8 (pushed x1 (i + 8) r (store 8 h (r 31 + i) (r x0))) (r 31 + i) = load 8 (store 8 h (r 31 + i) (r x0)) (r 31 + i)"
        { apply load_same; intro1; intro1; apply pushed_outside; left; arith }
      rewrite [e]; apply load_store; rewrite [room_word]; apply h2 }
    { apply h1; assumption } }
qed

theorem slots_same: !m i v g h a. slots m i v h a /\
  (!q. a + i <= q /\ q < a + i + slen m ==> g q = h q) ==> slots m i v g a
proof
  apply spills_induct
  { intro; simp }
  { intro; unfold_at h2 [slots_def]; unfold_at h3 [slen_def]
    have same "!q. a + i <= q /\ q < a + i + (slen x1 + 8) ==> (g:num -> num) q = h q" { assumption }
    rewrite [slots_def]; split
    { have e "load 8 g (a + i) = load 8 h (a + i)"
        { apply load_same; intro1; intro1; apply same { assumption } { arith } }
      rewrite [e]; assumption }
    { apply h1 "i + 8" "v" "g" "h" "a" { assumption }
      { intro1; intro1; apply same >> arith } } }
qed

theorem popped_at: !m i r v h y. slots m i v h (r 31) /\ ~has m 31 ==>
  popped m i r h y = (if has m y then v y else r y)
proof
  apply spills_induct
  { intro; simp }
  { intro; unfold_at h2 [slots_def]; unfold_at h3 [has_def, nnf_not_or]
    have ne "~(31 = (x0:num))" { assumption }
    note sp update_same "r" "x0" "load 8 h (r 31 + i)" "31"
    have ld "load 8 h (r 31 + i) = v x0" { assumption }
    have e "popped x1 (i + 8) (UPDATE r x0 (load 8 h (r 31 + i))) h y = (if has x1 y then v y else UPDATE r x0 (load 8 h (r 31 + i)) y)"
      { apply h1 { rewrite [sp]; assumption } { assumption } }
    rewrite [popped_def]; rewrite [e]; rewrite [ld, has_def]
    unfold [UPDATE_def]
    cases "has x1 y"
    { simp }
    { cases "y = (x0:num)" { have q "y = (x0:num)" { assumption }; rewrite [q]; simp } { simp } } }
qed

theorem spill_run: !m i f R W rest p r z c h nf vf.
  installed (scode m i rest) f p /\ p + clen m < WORD /\ MOD (r 31) 16 = 0 /\
  r 31 + i + slen m < WORD /\ (!q. r 31 <= q /\ q < r 31 + i + slen m ==> W q) ==>
  reaches f R W (Mach r z c p h nf vf) (Mach r z c (p + clen m) (pushed m i r h) nf vf) /\
    installed rest f (p + clen m)
proof
  apply spills_induct
  { intro; unfold_at h1 [scode_def]; rewrite [pushed_def, clen_def]
    have e "p + 0 = p" { simp }
    rewrite [e]; split { apply reaches_rule1 } { assumption } }
  { intro; unfold_at h2 [scode_def, installed_def]
    unfold_at h3 [clen_def]; unfold_at h5 [slen_def]; unfold_at h6 [slen_def]
    have wr "!q. r 31 <= q /\ q < r 31 + i + (slen x1 + 8) ==> (W:num -> bool) q" { assumption }
    rewrite [pushed_def, clen_def]
    have i1 "f p = Strx x0 i" { assumption }
    have w "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
    have e "p + (clen x1 + 4) = p + 4 + clen x1" { arith }
    have ok "MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r 31 + i + j)) <=> T"
      { have t "MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r 31 + i + j))"
          { conjs { assumption } { arith } { intro1; intro1; apply wr >> arith } }
        split { intro; simp } { intro; assumption } }
    have both "reaches f R W (Mach r z c (p + 4) (store 8 h (r 31 + i) (r x0)) nf vf) (Mach r z c (p + 4 + clen x1) (pushed x1 (i + 8) r (store 8 h (r 31 + i) (r x0))) nf vf) /\ installed rest f (p + 4 + clen x1)"
      { apply h1 { assumption } { arith } { assumption } { arith } { intro1; intro1; apply wr { assumption } { arith } } }
    rewrite [e]; split
    { apply reaches_rule2; rewrite [step_def, i1, go_def, ok, cond_true, w]; simp }
    { simp } }
qed

theorem reload_run: !m i f R W rest p r z c h nf vf.
  installed (lcode m i rest) f p /\ p + clen m < WORD /\ MOD (r 31) 16 = 0 /\ ~has m 31 /\
  r 31 + i + slen m < WORD /\ (!q. r 31 <= q /\ q < r 31 + i + slen m ==> R q) ==>
  reaches f R W (Mach r z c p h nf vf) (Mach (popped m i r h) z c (p + clen m) h nf vf) /\
    installed rest f (p + clen m)
proof
  apply spills_induct
  { intro; unfold_at h1 [lcode_def]; rewrite [popped_def, clen_def]
    have e "p + 0 = p" { simp }
    rewrite [e]; split { apply reaches_rule1 } { assumption } }
  { intro; unfold_at h2 [lcode_def, installed_def]
    unfold_at h3 [clen_def]; unfold_at h5 [has_def, nnf_not_or]
    unfold_at h6 [slen_def]; unfold_at h7 [slen_def]
    have rd "!q. r 31 <= q /\ q < r 31 + i + (slen x1 + 8) ==> (R:num -> bool) q" { assumption }
    have ne "~(31 = (x0:num))" { assumption }
    note sp update_same "r" "x0" "load 8 h (r 31 + i)" "31"
    rewrite [popped_def, clen_def]
    have i1 "f p = Ldrx x0 i" { assumption }
    have w "WADD p 4 = p + 4" { apply wadd_small { simp } { arith } }
    have e "p + (clen x1 + 4) = p + 4 + clen x1" { arith }
    have ok "MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + i + j)) <=> T"
      { have t "MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + i + j))"
          { conjs { assumption } { arith } { intro1; intro1; apply rd >> arith } }
        split { intro; simp } { intro; assumption } }
    have both "reaches f R W (Mach (UPDATE r x0 (load 8 h (r 31 + i))) z c (p + 4) h nf vf) (Mach (popped x1 (i + 8) (UPDATE r x0 (load 8 h (r 31 + i))) h) z c (p + 4 + clen x1) h nf vf) /\ installed rest f (p + 4 + clen x1)"
      { apply h1
        { assumption } { arith } { rewrite [sp]; assumption } { assumption }
        { rewrite [sp]; arith }
        { intro1; rewrite [sp]; intro1; apply rd { assumption } { arith } } }
    rewrite [e]; split
    { apply reaches_rule2; rewrite [step_def, i1, go_def, ok, cond_true, w]; simp }
    { simp } }
qed

define none_writes (r:num -> num) (p:num) = F;

define none_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (Q:num -> (num -> num) -> bool) = F;

theorem meets_none: !f q n. meets f q n none_writes none_spec
proof
  intro
  unfold [meets_def, none_spec_def]
  simp
qed
