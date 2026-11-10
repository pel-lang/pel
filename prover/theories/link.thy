theorem cond_bool: !p x y. (if p then x else y) <=> (p ==> x) /\ (~p ==> y)
proof intro; cases "p:bool" >> simp qed

theorem back_diff: !n. n <= WORD ==> BACK n = DIFF WORD n
proof
  intro
  note a back_spec "n"
  note b diff_spec "WORD" "n"
  arith
qed

define sharing R W (r:num -> num) E = (!x. ~(E x = Unique)) /\ allowed R W E (lens r) r;

theorem sharing_none: !R W r. sharing R W r (\x. Dead)
proof
  intro; unfold [sharing_def, allowed_def, readable_def]; simp
qed

theorem sharing_add: !R W r E n. sharing R W r E ==>
  r n + r (n + 1) < WORD ==> (!i. i < r (n + 1) ==> R (r n + i)) ==>
  sharing R W r (UPDATE E n Shared)
proof
  intro; unfold_at h1 [sharing_def, allowed_def, lens_def]
  unfold [sharing_def, allowed_def, lens_def, readable_def, UPDATE_def]; conjs >> intro1
  { cases "x = (n:num)"
    { rewrite [h7]; simp }
    { simp } }
  { cases "x = (n:num)"
    { rewrite [h7]; simp }
    { simp } }
  { intro1; cases "x = (n:num)"
    { rewrite [h7]; simp }
    { simp [readable_def] } }
  { intro1; cases "x = (n:num)"
    { rewrite [h7]; simp }
    { simp } }
qed

theorem shared_link: !R W h p r z w P c Q S E v.
  verified P c (\s l a. Q (s v)) /\ ccheck c E /\ cfits c S /\ layout S /\ scalar S v /\
  installed (func c v) (fetch h) p /\ p + size (func c v) < WORD /\
  untouched W p (p + size (func c v)) /\ sharing R W r E /\ P r (lens r) (view r h) ==>
  ?k z1 w1 h1. runs R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\
    Q (k 0) /\ saved k r /\ (!q. h1 q = h q)
proof
  intro
  have share "sharing R W r E" { assumption }
  unfold_at share [sharing_def]
  have only "!x. ~(E x = Unique)" { assumption }
  have tot "total P c (\s l a. Q ((s:num -> num) v))" { apply soundness; assumption }
  have ap "apart E (lens r) r" { unfold [apart_def]; intro; note no only "x"; absurd }
  note main func_correct "P" "c" "\s (l:num -> num) (a:num -> num -> num). Q ((s:num -> num) v)" "S" "E" "v"
  note run main "R" "W" "p" "r" "z" "w" "h"
  use run
  exists "k" "z1" "w1" "h1"; conjs
  { assumption }
  { have e "k 0 = (s1:num -> num) v" { assumption }
    rewrite [e]; assumption }
  { assumption }
  { intro
    have no "~owned E (lens r) r q"
      { unfold [owned_def]; intro1; note bad only "x"; absurd }
    have f "!q. ~owned E (lens r) r q ==> h1 q = h q" { assumption }
    apply f; assumption }
qed

theorem cond_split: !c x (y:num).
  c /\ (if c then x else y) = x \/ ~c /\ (if c then x else y) = y
proof intro; cases "c:bool" >> simp qed

theorem solo_live: !n x. ~(UPDATE (\y. Dead) n Unique x = Dead) ==> x = n
proof
  intro; cases "x = (n:num)"
  { assumption }
  { have e "UPDATE (\y. Dead) n Unique x = Dead" { unfold [UPDATE_def]; simp }; absurd }
qed

theorem mut_link: !R W h p r z w P c Q S n m v.
  m = n + 1 /\
  verified P c (\s l a. !g. (!i. i < r m ==> g i = a n i) ==> Q g (s v)) /\
  ccheck c (UPDATE (\y. Dead) n Unique) /\ cfits c S /\ layout S /\ scalar S v /\
  installed (func c v) (fetch h) p /\ p + size (func c v) < WORD /\
  untouched W p (p + size (func c v)) /\ r n + r m < WORD /\
  (!i. i < r m ==> R (r n + i)) /\ (!i. i < r m ==> W (r n + i)) /\
  P r (lens r) (view r h) ==>
  ?k z1 w1 h1. runs R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\
    Q (view r h1 n) (k 0) /\ saved k r /\
    (!q. ~(r n <= q /\ q < r n + r m) ==> h1 q = h q)
proof
  intro
  have next "m = n + 1" { assumption }
  have tot "total P c (\s l a. !g. (!i. i < r m ==> g i = a n i) ==> Q g ((s:num -> num) v))"
    { apply soundness; assumption }
  have rd "readable (UPDATE (\y. Dead) n Unique) n" { simp [readable_def, UPDATE_def] }
  have ap "apart (UPDATE (\y. Dead) n Unique) (lens r) r"
    { unfold [apart_def]; intro
      note ux unique_readable "UPDATE (\y. Dead) n Unique" "x"
      note lx readable_live "UPDATE (\y. Dead) n Unique" "x"
      note ly readable_live "UPDATE (\y. Dead) n Unique" "y"
      note ex solo_live "n" "x"
      note ey solo_live "n" "y"
      have eq "x = (y:num)" { rewrite [ex, ey] }
      absurd }
  have back "n + 1 = m" { arith }
  have al "allowed R W (UPDATE (\y. Dead) n Unique) (lens r) r"
    { unfold [allowed_def, lens_def]; conjs >> intro1 >> intro1
      { note o solo_live "n" "x"; rewrite [o, back]; assumption }
      { intro; note lv readable_live "UPDATE (\y. Dead) n Unique" "x"
        note o solo_live "n" "x"
        have li "i < r (x + 1)" { assumption }
        unfold_at li [o, back]; rewrite [o]; apply h11; assumption }
      { intro; note rx unique_readable "UPDATE (\y. Dead) n Unique" "x"
        note lv readable_live "UPDATE (\y. Dead) n Unique" "x"
        note o solo_live "n" "x"
        have li "i < r (x + 1)" { assumption }
        unfold_at li [o, back]; rewrite [o]; apply h12; assumption } }
  note main func_correct "P" "c" "\s (l:num -> num) a. !g. (!i. i < r m ==> g i = a n i) ==> Q g ((s:num -> num) v)" "S" "UPDATE (\y. Dead) n Unique" "v"
  note run main "R" "W" "p" "r" "z" "w" "h"
  use run
  have cont "!x i. readable (UPDATE (\y. Dead) n Unique) x /\ i < r (x + 1) ==> a1 x i = h1 (r x + i)" { assumption }
  have frame "!q. ~owned (UPDATE (\y. Dead) n Unique) (lens r) r q ==> h1 q = h q" { assumption }
  have post "!g. (!i. i < r m ==> g i = (a1:num -> num -> num) n i) ==> Q g ((s1:num -> num) v)" { assumption }
  have res "k 0 = (s1:num -> num) v" { assumption }
  exists "k" "z1" "w1" "h1"; conjs
  { assumption }
  { rewrite [res]; apply post; intro
    have li "i < r (n + 1)" { rewrite [back]; assumption }
    note e cont "n" "i"
    unfold [view_def]; rewrite [e] }
  { assumption }
  { intro1; intro1
    apply frame; unfold [owned_def]; intro
    note rx unique_readable "UPDATE (\y. Dead) n Unique" "x"
    note lv readable_live "UPDATE (\y. Dead) n Unique" "x"
    note o solo_live "n" "x"
    have li "i < lens r x" { assumption }
    have eq "q = r x + i" { assumption }
    unfold_at li [lens_def, o, back]; unfold_at eq [o]
    have yes "r n <= q /\ q < r n + r m" { split { arith [arith_zero_le] } { arith } }
    absurd }
qed
