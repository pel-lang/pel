theorem below_ten: !P. P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\ P 8 /\ P 9 ==> !y. y < 10 ==> P y
proof
  intro1; intro1; intro1; intro1
  { cases "y < 1"
  { have e "y = 0" { arith }; rewrite [e]; assumption }
  { cases "y < 2"
  { have e "y = 1" { arith }; rewrite [e]; assumption }
  { cases "y < 3"
  { have e "y = 2" { arith }; rewrite [e]; assumption }
  { cases "y < 4"
  { have e "y = 3" { arith }; rewrite [e]; assumption }
  { cases "y < 5"
  { have e "y = 4" { arith }; rewrite [e]; assumption }
  { cases "y < 6"
  { have e "y = 5" { arith }; rewrite [e]; assumption }
  { cases "y < 7"
  { have e "y = 6" { arith }; rewrite [e]; assumption }
  { cases "y < 8"
  { have e "y = 7" { arith }; rewrite [e]; assumption }
  { cases "y < 9"
  { have e "y = 8" { arith }; rewrite [e]; assumption }
  { have e "y = 9" { arith }; rewrite [e]; assumption } } } } } } } } } }
qed

theorem below_eight: !P. P 0 /\ P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 ==> !y. y < 8 ==> P y
proof
  intro1; intro1; intro1; intro1
  { cases "y < 1"
  { have e "y = 0" { arith }; rewrite [e]; assumption }
  { cases "y < 2"
  { have e "y = 1" { arith }; rewrite [e]; assumption }
  { cases "y < 3"
  { have e "y = 2" { arith }; rewrite [e]; assumption }
  { cases "y < 4"
  { have e "y = 3" { arith }; rewrite [e]; assumption }
  { cases "y < 5"
  { have e "y = 4" { arith }; rewrite [e]; assumption }
  { cases "y < 6"
  { have e "y = 5" { arith }; rewrite [e]; assumption }
  { cases "y < 7"
  { have e "y = 6" { arith }; rewrite [e]; assumption }
  { have e "y = 7" { arith }; rewrite [e]; assumption } } } } } } } }
qed

primrec avoids:
  (!(y:num). avoids Stay y <=> T) /\
  (!d n m y. avoids (Move d n m) y <=> ~(y = d) /\ avoids m y);

theorem moved_other: !m r y. avoids m y ==> moved m r y = r y
proof
  apply moves_induct
  { intro; rewrite [moved_def] }
  { intro; unfold_at h2 [avoids_def]; rewrite [moved_def]
    note e h1 "UPDATE r x0 (r x1)" "y"
    note o update_same "r" "x0" "r x1" "y"
    rewrite [e, o] }
qed

define save_regs = (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 23 4 (Move 24 5 (Move 25 6 (Move 26 7 (Move 27 8 (Move 28 9 Stay))))))))));

define asrc (a:num) = (if a < 10 then 19 + a else a);

define arg_regs A = (Move 0 (asrc (A 0)) (Move 1 (asrc (A 1)) (Move 2 (asrc (A 2)) (Move 3 (asrc (A 3)) (Move 4 (asrc (A 4)) (Move 5 (asrc (A 5)) (Move 6 (asrc (A 6)) (Move 7 (asrc (A 7)) Stay))))))));

define back_regs d = Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 4 23 (Move 5 24 (Move 6 25 (Move 7 26 (Move 8 27 (Move 9 28 (Move d 10 Stay)))))))))));

define call_code A d =
  mcode save_regs (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil)));

define outer y = 16 <= y /\ y < 19 \/ 29 <= y /\ y < 30 \/ 31 <= y /\ y < 64 \/ 192 <= y;

theorem save_at: !r y. y < 10 ==> moved save_regs r (19 + y) = r y
proof
  intro1; apply below_ten
  conjs >> simp [save_regs_def, moved_def, UPDATE_def]
qed

theorem save_other: !r y. y < 19 \/ 29 <= y ==> moved save_regs r y = r y
proof
  intro; apply moved_other; unfold [save_regs_def, avoids_def]
  cases h1 >> conjs >> intro >> arith | simp
qed

theorem asrc_low: !a. a < 10 ==> asrc a = 19 + a
proof intro; unfold [asrc_def]; simp [h1] qed

theorem args_at: !A r. (!j. j < 8 ==> A j < 10) ==> (!y. y < 8 ==> moved (arg_regs A) r y = r (19 + A y))
proof
  intro1; intro1; intro1
  have s0 "asrc ((A:num -> num) 0) = 19 + A 0" { apply asrc_low; apply h1; simp }
  have s1 "asrc ((A:num -> num) 1) = 19 + A 1" { apply asrc_low; apply h1; simp }
  have s2 "asrc ((A:num -> num) 2) = 19 + A 2" { apply asrc_low; apply h1; simp }
  have s3 "asrc ((A:num -> num) 3) = 19 + A 3" { apply asrc_low; apply h1; simp }
  have s4 "asrc ((A:num -> num) 4) = 19 + A 4" { apply asrc_low; apply h1; simp }
  have s5 "asrc ((A:num -> num) 5) = 19 + A 5" { apply asrc_low; apply h1; simp }
  have s6 "asrc ((A:num -> num) 6) = 19 + A 6" { apply asrc_low; apply h1; simp }
  have s7 "asrc ((A:num -> num) 7) = 19 + A 7" { apply asrc_low; apply h1; simp }
  apply below_eight
  have n0 "!j. 19 + (A:num -> num) j = 0 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n1 "!j. 19 + (A:num -> num) j = 1 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n2 "!j. 19 + (A:num -> num) j = 2 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n3 "!j. 19 + (A:num -> num) j = 3 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n4 "!j. 19 + (A:num -> num) j = 4 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n5 "!j. 19 + (A:num -> num) j = 5 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n6 "!j. 19 + (A:num -> num) j = 6 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n7 "!j. 19 + (A:num -> num) j = 7 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  conjs >> simp [arg_regs_def, s0, s1, s2, s3, s4, s5, s6, s7, moved_def, UPDATE_def, n0, n1, n2, n3, n4, n5, n6, n7]
qed

theorem args_other: !A r y. 8 <= y ==> moved (arg_regs A) r y = r y
proof
  intro; apply moved_other; unfold [arg_regs_def, avoids_def]
  conjs >> intro >> arith | simp
qed

theorem back_result: !d r. moved (back_regs d) r d = r 0
proof intro; simp [back_regs_def, moved_def, UPDATE_def] qed

theorem back_at: !d r y. y < 10 ==> ~(y = d) ==> moved (back_regs d) r y = r (19 + y)
proof
  intro1; intro1; apply below_ten
  conjs >> simp [back_regs_def, moved_def, UPDATE_def]
qed

theorem back_other: !d r y. d < 10 /\ 11 <= y ==> moved (back_regs d) r y = r y
proof
  intro; apply moved_other; unfold [back_regs_def, avoids_def]
  conjs >> intro >> arith | simp
qed

define moves_on n (D:num -> bool) (r:num -> num) (h:num -> num) (k:num -> num) (h1:num -> num) =
  (!y. outer y ==> k y = r y) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~D q ==> h1 q = h q);

theorem outer_sp: outer 31 /\ outer 29
proof simp [outer_def] qed

theorem call_run: !f R W n M Z A d r z c p h (Q:(num -> num) -> num -> (num -> num) -> bool) nf vf.
  installed (call_code A d) f p /\ p + 124 < WORD /\ d < 10 /\
  (!p. tame (f p)) /\ fine r h /\ stack R W r n /\ meets f (r 29) n M Z /\
  (!j. j < 8 ==> A j < 10) /\
  (!g. (!j. j < 8 ==> g j = r (A j)) ==> Z (safe R r n) (safe W r n) g h (Q g)) ==>
  ?k z1 c1 h1 g nf1 vf1. reaches f R W (Mach r z c p h nf vf) (Mach k z1 c1 (p + 124) h1 nf1 vf1) /\
    Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\
    moves_on n (M g) r h k h1
proof
  intro
  have code "installed (call_code A d) f p" { assumption }
  unfold_at code [call_code_def]
  have l1 "mlen save_regs = 40" { simp [save_regs_def, mlen_def] }
  have l2 "mlen (arg_regs A) = 32" { simp [arg_regs_def, mlen_def] }
  have l3 "mlen (back_regs d) = 48" { simp [back_regs_def, mlen_def] }
  have s1 "reaches f R W (Mach r z c p h nf vf) (Mach (moved save_regs r) z c (p + mlen save_regs) h nf vf) /\ installed (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil))) f (p + mlen save_regs)"
    { apply moves_run { assumption } { rewrite [l1]; arith } }
  unfold_at s1 [l1]
  have c2 "installed (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil))) f (p + 40)" { assumption }
  have s2 "reaches f R W (Mach (moved save_regs r) z c (p + 40) h nf vf) (Mach (moved (arg_regs A) (moved save_regs r)) z c (p + 40 + mlen (arg_regs A)) h nf vf) /\ installed (Cons (Blr 29) (mcode (back_regs d) Nil)) f (p + 40 + mlen (arg_regs A))"
    { apply moves_run { assumption } { rewrite [l2]; arith } }
  unfold_at s2 [l2, installed_def]
  have i1 "f (p + 40 + 32) = Blr 29" { assumption }
  have c3 "installed (mcode (back_regs d) Nil) f (p + 40 + 32 + 4)" { assumption }
  have w1 "WADD (p + 40 + 32) 4 = p + 40 + 32 + 4" { apply wadd_small { simp } { arith } }
  have b29 "moved (arg_regs A) (moved save_regs r) 29 = r 29"
    { note x args_other "A" "moved save_regs r" "29"
      note y save_other "r" "29"
      have x1 "moved (arg_regs A) (moved save_regs r) 29 = moved save_regs r 29" { apply args_other; simp }
      have y1 "moved save_regs r 29 = r 29" { apply save_other; right; simp }
      rewrite [x1, y1] }
  have enter "reaches f R W (Mach r z c p h nf vf) (Mach (UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4)) z c (r 29) h nf vf)"
    { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach (moved save_regs r) z c (p + 40) h nf vf" { assumption }
      apply reaches_trans "f" "R" "W" "Mach (moved save_regs r) z c (p + 40) h nf vf" "Mach (moved (arg_regs A) (moved save_regs r)) z c (p + 40 + 32) h nf vf" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, b29]; apply reaches_rule1 }
  obtain "?u. u = UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4)"
    { exists "UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4)"; simp }
  have ud "u = UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4)" { assumption }
  have back "UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4) = u" { rewrite [ud] }
  unfold_at enter [back]
  have u30 "u 30 = p + 40 + 32 + 4" { rewrite [ud, update_at] }
  have uo "!y. 8 <= y /\ ~(y = 30) ==> u y = moved save_regs r y"
    { intro; rewrite [ud]
      note a update_same "moved (arg_regs A) (moved save_regs r)" "30" "p + 40 + 32 + 4" "y"
      note b args_other "A" "moved save_regs r" "y"
      rewrite [a, b] }
  have ua "!j. j < 8 ==> u j = r ((A:num -> num) j)"
    { intro; rewrite [ud]
      have ne "~(j = 30)" { intro; arith }
      note a update_same "moved (arg_regs A) (moved save_regs r)" "30" "p + 40 + 32 + 4" "j"
      have t "!j. j < 8 ==> (A:num -> num) j < 10" { assumption }
      have b "moved (arg_regs A) (moved save_regs r) j = moved save_regs r (19 + A j)" { apply args_at { assumption } { assumption } }
      have small "(A:num -> num) j < 10" { apply t; assumption }
      note e save_at "r" "(A:num -> num) j"
      rewrite [a, b, e] }
  have u31 "u 31 = r 31"
    { have x1 "u 31 = moved save_regs r 31" { apply uo { simp } { simp } }
      have y1 "moved save_regs r 31 = r 31" { apply save_other; right; simp }
      rewrite [x1, y1] }
  have fu "fine u h"
    { have t "fines (Mach u z c (r 29) h nf vf)"
        { apply reaches_fine "f" "R" "W" "Mach r z c p h nf vf" { assumption } { assumption } { rewrite [fines_def]; assumption } }
      unfold_at t [fines_def]; assumption }
  have su "stack R W u n"
    { have t "stack R W r n" { assumption }
      unfold_at t [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
  have sf "safe R u n = safe R r n" { unfold [safe_def, u31]; simp }
  have sw "safe W u n = safe W r n" { unfold [safe_def, u31]; simp }
  have zu "(Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R u n) (safe W u n) u h (Q u)"
    { rewrite [sf, sw]
      have t "!g. (!j. j < 8 ==> g j = r ((A:num -> num) j)) ==> (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) g h (Q g)" { assumption }
      apply t; assumption }
  have mt "meets f (r 29) n M Z" { assumption }
  unfold_at mt [meets_def]
  have call "!R W r' z c h (Q:num -> (num -> num) -> bool) nf vf. fine r' h /\ stack R W r' n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r' n) (safe W r' n) r' h Q ==> (?k z1 c1 h1 nf1 vf1. reaches f R W (Mach r' z c (r 29) h nf vf) (Mach k z1 c1 (r' 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r' /\ (!p. ~(r' 31 <= p + n /\ p < r' 31) /\ ~(M:(num -> num) -> num -> bool) r' p ==> h1 p = h p))" { assumption }
  obtain "?k z1 c1 h1 nf1 vf1. reaches f R W (Mach u z c (r 29) h nf vf) (Mach k z1 c1 (u 30) h1 nf1 vf1) /\ Q u (k 0) h1 /\ abi k u /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> h1 p = h p)"
    { apply call >> assumption }
  have ab "abi k u" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = (u:num -> num) y" { assumption }
  have mem "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> (h1:num -> num) p = h p" { assumption }
  unfold_at mem [u31]
  have s3 "reaches f R W (Mach k z1 c1 (p + 40 + 32 + 4) h1 nf1 vf1) (Mach (moved (back_regs d) k) z1 c1 (p + 40 + 32 + 4 + mlen (back_regs d)) h1 nf1 vf1) /\ installed Nil f (p + 40 + 32 + 4 + mlen (back_regs d))"
    { apply moves_run { assumption } { rewrite [l3]; arith } }
  have pe "p + 40 + 32 + 4 + mlen (back_regs d) = p + 124" { rewrite [l3]; arith }
  unfold_at s3 [pe]
  have ret "reaches f R W (Mach u z c (r 29) h nf vf) (Mach k z1 c1 (u 30) h1 nf1 vf1)" { assumption }
  unfold_at ret [u30]
  exists "moved (back_regs d) k" "z1" "c1" "h1" "u" "nf1" "vf1"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h nf vf" "Mach u z c (r 29) h nf vf" { assumption }
    apply reaches_trans "f" "R" "W" "Mach u z c (r 29) h nf vf" "Mach k z1 c1 (p + 40 + 32 + 4) h1 nf1 vf1" >> assumption }
  { rewrite [back_result]; assumption }
  { intro1; intro
    note e1 back_at "d" "k" "y"
    have e2 "k (19 + y) = (u:num -> num) (19 + y)" { apply keep; left; split >> arith }
    have e3 "u (19 + y) = moved save_regs r (19 + y)" { apply uo { arith } { intro; arith } }
    note e4 save_at "r" "y"
    rewrite [e1, e2, e3, e4] }
  { assumption }
  { unfold [moves_on_def]; split
    { intro
      have o "outer y" { assumption }
      unfold_at o [outer_def]
      have dis "16 <= y /\ y < 19 \/ 29 <= y /\ y < 30 \/ 31 <= y /\ y < 64 \/ 192 <= y" { assumption }
      have e1 "moved (back_regs d) k y = k y" { apply back_other { assumption } { cases dis >> arith } }
      have e2 "k y = (u:num -> num) y" { apply keep; cases dis { left; split >> arith } { left; split >> arith } { left; split >> arith } { right; assumption } }
      have e3 "u y = moved save_regs r y" { apply uo { cases dis >> arith } { intro; cases dis >> arith } }
      have e4 "moved save_regs r y = r y" { apply save_other; cases dis { left; assumption } { right; arith } { right; arith } { right; arith } }
      rewrite [e1, e2, e3, e4] }
    { assumption } }
qed

datatype prog =
    Run com
  | Then prog prog
  | Choose bexp prog prog
  | Invoke ((num -> num) -> (num -> num) -> (num -> num -> num) -> (num -> (num -> num -> num) -> bool) -> bool) (num -> num) num
  | Loop bexp ((num -> num) -> (num -> num) -> (num -> num -> num) -> bool) ((num -> num) -> (num -> num) -> (num -> num -> num) -> num) prog;

primrec pcomp:
  (!c. pcomp (Run c) = ccomp c) /\
  (!x y. pcomp (Then x y) = app (pcomp x) (pcomp y)) /\
  (!b x y. pcomp (Choose b x y) =
    app (bcomp b 10) (Cons (Cbz 10 (8 + size (pcomp x)))
      (app (pcomp x) (Cons (Branch (4 + size (pcomp y))) (pcomp y))))) /\
  (!z A d. pcomp (Invoke z A d) = call_code A d) /\
  (!b i m x. pcomp (Loop b i m x) =
    app (bcomp b 10) (Cons (Cbz 10 (8 + size (pcomp x)))
      (app (pcomp x) (Cons (Branch (BACK (size (bcomp b 10) + 4 + size (pcomp x)))) Nil))));

theorem reach_fine: !f R W r z c p h k z1 c1 q h1 nf vf nf1 vf1.
  reaches f R W (Mach r z c p h nf vf) (Mach k z1 c1 q h1 nf1 vf1) /\ (!p. tame (f p)) /\ fine r h ==> fine k h1
proof
  intro
  have t "fines (Mach k z1 c1 q h1 nf1 vf1)"
    { apply reaches_fine "f" "R" "W" "Mach r z c p h nf vf" { assumption } { assumption } { rewrite [fines_def]; assumption } }
  unfold_at t [fines_def]; assumption
qed

theorem no_unique_add: !E n. (!x. ~(E x = Unique)) ==> !x. ~(UPDATE E n Shared x = Unique)
proof
  intro1; intro1; intro1; intro1
  have no "!x. ~(E x = Unique)" { assumption }
  cases "x = (n:num)"
  { have e "x = (n:num)" { assumption }; rewrite [e, update_at]; simp }
  { have ne "~(x = (n:num))" { assumption }
    note o update_same "E" "n" "Shared" "x"
    rewrite [o]; apply no }
qed

theorem owned_none: !E l b q. (!x. ~(E x = Unique)) ==> ~owned E l b q
proof
  intro1; intro1; intro1; intro1; intro1
  have no "!x. ~(E x = Unique)" { assumption }
  unfold [owned_def]; intro
  note n no "x"; absurd
qed

theorem owned_one: !n (g:num -> num) q. owned (UPDATE (\y. Dead) n Unique) (lens g) g q ==>
  g n <= q /\ q < g n + g (n + 1)
proof
  intro1; intro1; intro1; intro1
  have o "owned (UPDATE (\y. Dead) n Unique) (lens g) g q" { assumption }
  unfold_at o [owned_def]
  have xn "x = (n:num)"
    { cases "x = (n:num)" { assumption }
      { have ne "~(x = (n:num))" { assumption }
        have u "UPDATE (\y. Dead) n Unique x = Unique" { assumption }
        simp_at u [UPDATE_def, ne] } }
  have il "i < lens g x" { assumption }
  have qe "q = (g:num -> num) x + i" { assumption }
  have i2 "i < (g:num -> num) (n + 1)" { have t "i < lens g x" { assumption }; simp_at t [lens_def, xn]; assumption }
  rewrite [qe, xn]; split >> arith
qed

theorem owned_drop: !E n l b q. owned (UPDATE E n Shared) l b q ==> owned E l b q
proof
  intro1; intro1; intro1; intro1; intro1; intro
  have o "owned (UPDATE E n Shared) l b q" { assumption }
  unfold_at o [owned_def]
  have u "UPDATE E n Shared x = Unique" { assumption }
  have xn "~(x = (n:num))" { intro; have e "x = (n:num)" { assumption }; simp_at u [e, update_at] }
  have ux "E x = Unique" { have t "UPDATE E n Shared x = E x" { apply update_same; assumption }; simp_at u [t]; assumption }
  unfold [owned_def]; exists "x" "i"; conjs >> assumption
qed

theorem owned_take: !E l b f q. E f = Unique /\ b f <= q /\ q < b f + l f ==> owned E l b q
proof
  intro
  note d diff_spec "q" "b f"
  have q1 "q = b f + DIFF q (b f)" { apply d; assumption }
  unfold [owned_def]; exists "f" "DIFF q (b f)"; conjs
  { assumption } { arith } { assumption }
qed

define contract P (E:num -> bool) (Q:num -> bool) = P /\ (!v. E v ==> Q v);

define contract_sq P (E:seq -> num -> bool) (Q:num -> seq -> bool) = P /\ (!w v. E w v ==> Q v w);

define contract_sqn P (E:(num -> seq) -> num -> bool) (Q:num -> (num -> seq) -> bool) = P /\ (!w v. E w v ==> Q v w);

theorem le_or_next: !a b. a <= b \/ b + 1 <= a
proof intro; cases "a <= b" { left; assumption } { right; arith } qed

define Low d n k = Ext (Bfm 1 2 d n 0 (DIFF k 1));

define Lsri d n k = Ext (Bfm 1 2 d n k 63);

define Lsli d n k = Ext (Bfm 1 2 d n (DIFF 64 k) (DIFF 63 k));

define Addw d n m = Ext (AddR 0 0 0 0 d n m 0);
