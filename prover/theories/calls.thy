define stack R W (r:num -> num) n =
  MOD (r 31) 16 = 0 /\ n <= r 31 /\ (!q. r 31 <= q + n /\ q < r 31 ==> R q /\ W q);

define safe R (r:num -> num) n = \q. R q /\ ~(r 31 <= q + n /\ q < r 31);

define reads U (h:num -> num) b n (g:num -> num) =
  b + n < WORD /\ (!i. i < n ==> U (b + i) /\ h (b + i) = g i);

define meets f q n (M:(num -> num) -> num -> bool) Z = !R W r z c h (Q:num -> (num -> num) -> bool).
  fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==>
  ?k z1 c1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 (r 30) h1) /\ Q (k 0) h1 /\
    abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p);

define views U V (b:num -> num) (l:num -> num) (h:num -> num) E (a:num -> num -> num) =
  allowed U V E l b /\ matches E l a b h /\ apart E l b;

theorem views_none: !U V b l h a. views U V b l h (\y. Dead) a
proof intro; simp [views_def, allowed_def, matches_def, apart_def, readable_def] qed

theorem views_add: !U V b l h E a n k g. views U V b l h E a ==> l n = k ==>
  reads U h (b n) k g ==> (!y. ~(E y = Unique)) ==> views U V b l h (UPDATE E n Shared) (UPDATE a n g)
proof
  intro
  have only "!y. ~(E y = Unique)" { assumption }
  unfold_at h1 [views_def, allowed_def, matches_def]
  unfold_at h3 [reads_def]
  have len "(l:num -> num) n = k" { assumption }
  unfold [views_def, allowed_def, matches_def, apart_def]; conjs
  { intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; intro1; intro1; intro
    have u "UPDATE E n Shared x = Unique" { assumption }
    cases "x = (n:num)"
    { have e "x = (n:num)" { assumption }; simp_at u [e, update_at] }
    { have ne "~(x = (n:num))" { assumption }; simp_at u [UPDATE_def, ne]; note no only "x"; absurd } }
qed

theorem views_unique: !U V b l h a n k g. l n = k ==> reads U h (b n) k g ==>
  (!i. i < k ==> V (b n + i)) ==> views U V b l h (UPDATE (\y. Dead) n Unique) (UPDATE a n g)
proof
  intro
  unfold_at h2 [reads_def]
  have len "(l:num -> num) n = k" { assumption }
  unfold [views_def, allowed_def, matches_def, apart_def]; conjs
  { intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; intro1; intro1; intro
    have rd "readable (UPDATE (\y. Dead) n Unique) y" { assumption }
    have ne "~(x = y)" { assumption }
    have u "UPDATE (\y. Dead) n Unique x = Unique" { assumption }
    have xn "x = (n:num)" { cases "x = (n:num)" { assumption } { simp_at u [UPDATE_def] } }
    have yn "y = (n:num)" { cases "y = (n:num)" { assumption } { simp_at rd [readable_def, UPDATE_def] } }
    have bad "x = (y:num)" { rewrite [xn, yn] }
    absurd }
qed

theorem views_add_shared: !U V b l h E a n k g u. views U V b l h E a ==> (!y. E y = Unique ==> y = u) ==> l n = k ==>
  reads U h (b n) k g ==> (!i j. i < l u ==> j < k ==> ~(b u + i = b n + j)) ==>
  views U V b l h (UPDATE E n Shared) (UPDATE a n g)
proof
  intro
  have only "!y. E y = Unique ==> y = u" { assumption }
  have dis "!i j. i < l u ==> j < k ==> ~(b u + i = b n + j)" { assumption }
  unfold_at h1 [views_def, allowed_def, matches_def, apart_def]
  unfold_at h4 [reads_def]
  have len "(l:num -> num) n = k" { assumption }
  have ap "!x y i j. E x = Unique /\ readable E y /\ ~(x = y) /\ i < l x /\ j < l y ==> ~(b x + i = b y + j)" { assumption }
  unfold [views_def, allowed_def, matches_def, apart_def]; conjs
  { intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def] } { simp [UPDATE_def] } }
  { intro1; intro1; cases "x = (n:num)" { have e "x = (n:num)" { assumption }; rewrite [e]; simp [UPDATE_def, readable_def] } { simp [UPDATE_def, readable_def] } }
  { intro1; intro1; intro1; intro1; intro
    have u1 "UPDATE E n Shared x = Unique" { assumption }
    have xn "~(x = (n:num))" { intro; have e "x = (n:num)" { assumption }; simp_at u1 [e, update_at] }
    have ux "E x = Unique" { have o "UPDATE E n Shared x = E x" { apply update_same; assumption }; simp_at u1 [o]; assumption }
    have xu "x = (u:num)" { apply only; assumption }
    have e2 "b x + i = b y + j" { assumption }
    have ix "i < (l:num -> num) x" { assumption }
    have jy "j < (l:num -> num) y" { assumption }
    have yx "~(x = (y:num))" { assumption }
    cases "y = (n:num)"
    { have yn "y = (n:num)" { assumption }
      have iu "i < (l:num -> num) u" { simp_at ix [xu]; assumption }
      have jk "j < k" { simp_at jy [yn, len]; assumption }
      note d dis "i" "j"
      have ne "~(b u + i = b n + j)" { apply d >> assumption }
      simp_at e2 [xu, yn]; absurd }
    { have yn "~(y = (n:num))" { assumption }
      have ry "readable E y" { have t "readable (UPDATE E n Shared) y" { assumption }; have o "UPDATE E n Shared y = E y" { apply update_same; assumption }; simp_at t [o, readable_def]; unfold [readable_def]; assumption }
      note d ap "x" "y" "i" "j"
      have ne "~(b x + i = b y + j)" { apply d; conjs >> assumption }
      absurd } }
qed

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

theorem views_apart: !U V b l h E a x y. views U V b l h E a /\ E x = Unique /\ readable E y /\ ~(x = y) ==>
  !i j. i < l x ==> j < l y ==> ~(b x + i = b y + j)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  unfold_at h1 [views_def, apart_def]
  have ap "!x y i j. E x = Unique /\ readable E y /\ ~(x = y) /\ i < l x /\ j < l y ==> ~(b x + i = b y + j)" { assumption }
  intro1; intro1; intro1; intro1; apply ap >> assumption
qed

theorem views_reads: !U V b l h E a x. views U V b l h E a /\ readable E x ==>
  reads U h (b x) (l x) (a x)
proof
  intro; unfold_at h1 [views_def, allowed_def, matches_def]
  have rooms "!x. ~(E x = Dead) ==> b x + l x < WORD" { assumption }
  have rds "!x i. readable E x /\ i < l x ==> U (b x + i)" { assumption }
  have mt "!x i. readable E x /\ i < l x ==> a x i = h (b x + i)" { assumption }
  have rd "readable E x" { assumption }
  note lv readable_live "E" "x"
  unfold [reads_def]; split
  { apply rooms; assumption }
  { intro1; intro1; split
    { apply rds >> assumption }
    { have e "(a:num -> num -> num) x i = h (b x + i)" { apply mt >> assumption }
      rewrite [e] } }
qed

theorem views_allowed: !U V R W b l h E a. views U V b l h E a /\ (!q. U q ==> R q) /\ (!q. V q ==> W q) ==>
  allowed R W E l b
proof
  intro; unfold_at h1 [views_def, allowed_def]
  have rooms "!x. ~(E x = Dead) ==> b x + l x < WORD" { assumption }
  have rds "!x i. readable E x /\ i < l x ==> U (b x + i)" { assumption }
  have wrs "!x i. E x = Unique /\ i < l x ==> V (b x + i)" { assumption }
  unfold [allowed_def]; conjs >> intro1
  { intro1; apply rooms; assumption }
  { intro1; intro1; apply h2; apply rds >> assumption }
  { intro1; intro1; apply h3; apply wrs >> assumption }
qed

theorem total_weak: !P c Q1 Q2. total P c Q1 /\ (!s l a. Q1 s l a ==> Q2 s l a) ==> total P c Q2
proof
  intro; unfold_at h1 [total_def]; unfold [total_def]; intro1; intro1; intro1; intro1
  use h1 "s" "l" "a"
  have all "!t k d. exec c s l a t k d ==> Q1 t k d" { assumption }
  split
  { exists "t" "k" "d"; assumption }
  { intro1; intro1; intro1; intro1; apply h2; apply all; assumption }
qed

theorem run_com: !c s l a t k d f U V R W S E p r z w h b.
  exec c s l a t k d /\ ccheck c E /\ cfits c S /\ agree S r s l b /\ views U V b l h E a /\
  (!q. U q ==> R q) /\ (!q. V q ==> W q) /\ installed (ccomp c) f p /\ p + size (ccomp c) < WORD ==>
  ?n z1 w1 b1 h1. reaches f R W (Mach r z w p h) (Mach n z1 w1 (p + size (ccomp c)) h1) /\
    agree S n t k b1 /\ saved n r /\ kept E l b k b1 /\ matches E k d b1 h1 /\
    (!q. ~owned E l b q ==> h1 q = h q)
proof
  intro
  note al views_allowed "U" "V" "R" "W" "b" "l" "h" "E" "a"
  have v "views U V b l h E a" { assumption }
  unfold_at v [views_def]
  note sound borrow_sound "c" "s" "l" "a" "t" "k" "d"
  obtain "?b1 h1. mexec R W c s l b h t k b1 h1 /\ matches E k d b1 h1 /\ kept E l b k b1 /\ (!q. ~owned E l b q ==> h1 q = h q)"
    { apply sound >> assumption }
  note correct ccomp_correct "R" "W" "c" "s" "l" "b" "h" "t" "k" "b1" "h1"
  obtain "?n z1 w1. reaches f R W (Mach r z w p h) (Mach n z1 w1 (p + size (ccomp c)) h1) /\ agree S n t k b1 /\ saved n r"
    { apply correct "S" >> assumption | simp }
  exists "n" "z1" "w1" "b1" "h1"; conjs >> assumption
qed

theorem matches_kept: !E k d b1 h l b. matches E k d b1 h /\ kept E l b k b1 ==> matches E l d b h
proof
  intro; unfold_at h1 [matches_def]; unfold_at h2 [kept_def]
  have mt "!x i. readable E x /\ i < k x ==> (d:num -> num -> num) x i = h (b1 x + i)" { assumption }
  have kp "!x. ~(E x = Dead) ==> k x = (l:num -> num) x /\ b1 x = (b:num -> num) x" { assumption }
  unfold [matches_def]; intro1; intro1; intro1
  have rd "readable E x" { assumption }
  note lv readable_live "E" "x"
  use kp "x"
  have e1 "(k:num -> num) x = l x" { assumption }
  have e2 "(b1:num -> num) x = b x" { assumption }
  have i "i < (k:num -> num) x" { rewrite [e1]; assumption }
  have m "(d:num -> num -> num) x i = h (b1 x + i)" { apply mt >> assumption }
  rewrite [m, e2]
qed

theorem saved_abi: !k r. saved k r ==> abi k r
proof
  intro; unfold_at h1 [saved_def]; unfold [abi_def]; intro
  apply h1; cases h2 >> arith
qed

theorem leaf_meets: !f q n code E S v Z.
  layout S /\ scalar S v /\ installed code f q /\ q + size code < WORD /\
  (!U V r h Q. fine r h /\ Z U V r h Q ==>
    ?c P a. func c v = code /\ ccheck c E /\ cfits c S /\
      total P c (\s l d. !h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q (s v) h1) /\
      P r (lens r) a /\ views U V r (lens r) h E a) ==>
  meets f q n (\r. owned E (lens r) r) Z
proof
  intro; unfold [meets_def]; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have give "!U V r h Q. fine r h /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q ==> ?c P a. func c v = code /\ ccheck c E /\ cfits c S /\ total P c (\s l d. !h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q ((s:num -> num) v) h1) /\ P r (lens r) a /\ views U V r (lens r) h E a" { assumption }
  have fn "fine r h" { assumption }
  have zz "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) r h Q" { assumption }
  obtain "?c P a. func c v = code /\ ccheck c E /\ cfits c S /\ total P c (\s l d. !h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q ((s:num -> num) v) h1) /\ P r (lens r) a /\ views (safe R r n) (safe W r n) r (lens r) h E a"
    { apply give >> assumption }
  have tot "total P c' (\s l d. !h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q ((s:num -> num) v) h1)" { assumption }
  unfold_at tot [total_def]
  have tt "!s l a. P s l a ==> (?t k d. exec c' s l a t k d) /\ (!t k d. exec c' s l a t k d ==> (!h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q ((t:num -> num) v) h1))" { assumption }
  use tt "r" "lens r" "a"
  have post "!t k d. exec c' r (lens r) a t k d ==> (!h1. matches E (lens r) d r h1 /\ (!p. ~owned E (lens r) r p ==> h1 p = h p) ==> Q ((t:num -> num) v) h1)" { assumption }
  note qv post "t" "k" "d"
  have ag "agree S r r (lens r) r" { apply agree_start; assumption }
  have up "!q. safe R r n q ==> R q" { intro1; unfold [safe_def]; intro; assumption }
  have uw "!q. safe W r n q ==> W q" { intro1; unfold [safe_def]; intro; assumption }
  have fc "func c' v = code" { assumption }
  have inst "installed (app (ccomp c') (Cons (Mov 0 v) (Cons Ret Nil))) f q"
    { have i "installed (func c' v) f q" { rewrite [fc]; assumption }
      unfold_at i [func_def]; assumption }
  unfold_at inst [installed_app, installed_def]
  have len "size code = size (ccomp c') + 8"
    { have l "size (func c' v) = size (ccomp c') + 8" { unfold [func_def, size_app, size_def]; simp }
      unfold_at l [fc]; assumption }
  note body run_com "c'" "r" "lens r" "a" "t" "k" "d" "f" "safe R r n" "safe W r n" "R" "W" "S" "E" "q" "r" "z" "c" "h" "r"
  obtain "?n z1 w1 b1 h1. reaches f R W (Mach r z c q h) (Mach n z1 w1 (q + size (ccomp c')) h1) /\ agree S n t k b1 /\ saved n r /\ kept E (lens r) r k b1 /\ matches E k d b1 h1 /\ (!q. ~owned E (lens r) r q ==> h1 q = h q)"
    { apply body >> assumption | arith }
  have mk "matches E (lens r) d r h1"
    { apply matches_kept "E" "k" "d" "b1" "h1" "lens r" "r" >> assumption }
  have qq "Q ((t:num -> num) v) h1" { apply qv >> assumption }
  have i1 "f (q + size (ccomp c')) = Mov 0 v" { assumption }
  have i2 "f (q + size (ccomp c') + 4) = Ret" { assumption }
  have w1 "WADD (q + size (ccomp c')) 4 = q + size (ccomp c') + 4" { apply wadd_small { simp } { arith } }
  note out agree_var "S" "n'" "t" "k" "b1" "v"
  have sn "saved n' r" { assumption }
  have low "0 < 10" { simp }
  have up0 "saved (UPDATE n' 0 (t v)) n'" { apply saved_update; assumption }
  have all "saved (UPDATE n' 0 (t v)) r" { apply saved_trans "UPDATE n' 0 (t v)" "n'" "r" >> assumption }
  have link "UPDATE n' 0 (t v) 30 = r 30"
    { have a2 "saved (UPDATE n' 0 (t v)) r" { assumption }
      unfold_at a2 [saved_def]
      have a3 "!y. 16 <= y ==> UPDATE n' 0 (t v) y = r y" { assumption }
      apply a3; arith }
  have frame "!q. ~owned E (lens r) r q ==> (h1:num -> num) q = h q" { assumption }
  exists "UPDATE n' 0 (t v)" "z1" "w1" "h1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c q h" "Mach n' z1 w1 (q + size (ccomp c')) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i1, go_def, w1, out]
    apply reaches_rule2; rewrite [step_def, i2, go_def, link]
    apply reaches_rule1 }
  { rewrite [update_at]; assumption }
  { apply saved_abi; assumption }
  { intro1; intro; apply frame; assumption }
qed

datatype moves = Stay | Move num num moves;

primrec mcode:
  (!rest. mcode Stay rest = rest) /\
  (!d n m rest. mcode (Move d n m) rest = Cons (Mov d n) (mcode m rest));

primrec mlen: mlen Stay = 0 /\ (!d n m. mlen (Move d n m) = mlen m + 4);

primrec moved:
  (!(r:num -> num). moved Stay r = r) /\
  (!d n m r. moved (Move d n m) r = moved m (UPDATE r d (r n)));

theorem moves_run: !m f R W rest p r z c h.
  installed (mcode m rest) f p /\ p + mlen m < WORD ==>
  reaches f R W (Mach r z c p h) (Mach (moved m r) z c (p + mlen m) h) /\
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
    have both "reaches f R W (Mach (UPDATE r x0 (r x1)) z c (p + 4) h) (Mach (moved x2 (UPDATE r x0 (r x1))) z c (p + 4 + mlen x2) h) /\ installed rest f (p + 4 + mlen x2)"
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

theorem spill_run: !m i f R W rest p r z c h.
  installed (scode m i rest) f p /\ p + clen m < WORD /\ MOD (r 31) 16 = 0 /\
  r 31 + i + slen m < WORD /\ (!q. r 31 <= q /\ q < r 31 + i + slen m ==> W q) ==>
  reaches f R W (Mach r z c p h) (Mach r z c (p + clen m) (pushed m i r h)) /\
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
    have both "reaches f R W (Mach r z c (p + 4) (store 8 h (r 31 + i) (r x0))) (Mach r z c (p + 4 + clen x1) (pushed x1 (i + 8) r (store 8 h (r 31 + i) (r x0)))) /\ installed rest f (p + 4 + clen x1)"
      { apply h1 { assumption } { arith } { assumption } { arith } { intro1; intro1; apply wr { assumption } { arith } } }
    rewrite [e]; split
    { apply reaches_rule2; rewrite [step_def, i1, go_def, ok, cond_true, w]; simp }
    { simp } }
qed

theorem reload_run: !m i f R W rest p r z c h.
  installed (lcode m i rest) f p /\ p + clen m < WORD /\ MOD (r 31) 16 = 0 /\ ~has m 31 /\
  r 31 + i + slen m < WORD /\ (!q. r 31 <= q /\ q < r 31 + i + slen m ==> R q) ==>
  reaches f R W (Mach r z c p h) (Mach (popped m i r h) z c (p + clen m) h) /\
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
    have both "reaches f R W (Mach (UPDATE r x0 (load 8 h (r 31 + i))) z c (p + 4) h) (Mach (popped x1 (i + 8) (UPDATE r x0 (load 8 h (r 31 + i))) h) z c (p + 4 + clen x1) h) /\ installed rest f (p + 4 + clen x1)"
      { apply h1
        { assumption } { arith } { rewrite [sp]; assumption } { assumption }
        { rewrite [sp]; arith }
        { intro1; rewrite [sp]; intro1; apply rd { assumption } { arith } } }
    rewrite [e]; split
    { apply reaches_rule2; rewrite [step_def, i1, go_def, ok, cond_true, w]; simp }
    { simp } }
qed
