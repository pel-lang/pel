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

theorem size_mcode: !m rest. size (mcode m rest) = mlen m + size rest
proof
  apply moves_induct
  { intro; simp [mcode_def, mlen_def] }
  { intro; rewrite [mcode_def, mlen_def, size_def, h1]; arith }
qed

define save_regs = (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 23 4 (Move 24 5 (Move 25 6 (Move 26 7 (Move 27 8 (Move 28 9 Stay))))))))));

define arg_regs A = (Move 0 (19 + A 0) (Move 1 (19 + A 1) (Move 2 (19 + A 2) (Move 3 (19 + A 3) (Move 4 (19 + A 4) (Move 5 (19 + A 5) (Move 6 (19 + A 6) (Move 7 (19 + A 7) Stay))))))));

define back_regs d = Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 4 23 (Move 5 24 (Move 6 25 (Move 7 26 (Move 8 27 (Move 9 28 (Move d 10 Stay)))))))))));

define call_code A d =
  mcode save_regs (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil)));

theorem call_size: !A d. size (call_code A d) = 124
proof
  intro; rewrite [call_code_def, size_mcode, size_def]
  simp [size_mcode, save_regs_def, arg_regs_def, back_regs_def, mlen_def]
qed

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

theorem args_at: !A r y. y < 8 ==> moved (arg_regs A) r y = r (19 + A y)
proof
  intro1; intro1; apply below_eight
  have n0 "!j. 19 + (A:num -> num) j = 0 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n1 "!j. 19 + (A:num -> num) j = 1 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n2 "!j. 19 + (A:num -> num) j = 2 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n3 "!j. 19 + (A:num -> num) j = 3 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n4 "!j. 19 + (A:num -> num) j = 4 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n5 "!j. 19 + (A:num -> num) j = 5 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n6 "!j. 19 + (A:num -> num) j = 6 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  have n7 "!j. 19 + (A:num -> num) j = 7 <=> F" { intro; split { intro; arith [arith_zero_le] } { simp } }
  conjs >> simp [arg_regs_def, moved_def, UPDATE_def, n0, n1, n2, n3, n4, n5, n6, n7]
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

theorem call_run: !f R W n M Z A d r z c p h (Q:(num -> num) -> num -> (num -> num) -> bool).
  installed (call_code A d) f p /\ p + 124 < WORD /\ d < 10 /\
  (!p. tame (f p)) /\ fine r h /\ stack R W r n /\ meets f (r 29) n M Z /\
  (!j. j < 8 ==> A j < 10) /\
  (!g. (!j. j < 8 ==> g j = r (A j)) ==> Z (safe R r n) (safe W r n) g h (Q g)) ==>
  ?k z1 c1 h1 g. reaches f R W (Mach r z c p h) (Mach k z1 c1 (p + 124) h1) /\
    Q g (k d) h1 /\ (!y. y < 10 /\ ~(y = d) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (A j)) /\
    moves_on n (M g) r h k h1
proof
  intro
  have code "installed (call_code A d) f p" { assumption }
  unfold_at code [call_code_def]
  have l1 "mlen save_regs = 40" { simp [save_regs_def, mlen_def] }
  have l2 "mlen (arg_regs A) = 32" { simp [arg_regs_def, mlen_def] }
  have l3 "mlen (back_regs d) = 48" { simp [back_regs_def, mlen_def] }
  have s1 "reaches f R W (Mach r z c p h) (Mach (moved save_regs r) z c (p + mlen save_regs) h) /\ installed (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil))) f (p + mlen save_regs)"
    { apply moves_run { assumption } { rewrite [l1]; arith } }
  unfold_at s1 [l1]
  have c2 "installed (mcode (arg_regs A) (Cons (Blr 29) (mcode (back_regs d) Nil))) f (p + 40)" { assumption }
  have s2 "reaches f R W (Mach (moved save_regs r) z c (p + 40) h) (Mach (moved (arg_regs A) (moved save_regs r)) z c (p + 40 + mlen (arg_regs A)) h) /\ installed (Cons (Blr 29) (mcode (back_regs d) Nil)) f (p + 40 + mlen (arg_regs A))"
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
  have enter "reaches f R W (Mach r z c p h) (Mach (UPDATE (moved (arg_regs A) (moved save_regs r)) 30 (p + 40 + 32 + 4)) z c (r 29) h)"
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach (moved save_regs r) z c (p + 40) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach (moved save_regs r) z c (p + 40) h" "Mach (moved (arg_regs A) (moved save_regs r)) z c (p + 40 + 32) h" { assumption }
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
      note b args_at "A" "moved save_regs r" "j"
      have small "(A:num -> num) j < 10" { have t "!j. j < 8 ==> (A:num -> num) j < 10" { assumption }; apply t; assumption }
      note e save_at "r" "(A:num -> num) j"
      rewrite [a, b, e] }
  have u31 "u 31 = r 31"
    { have x1 "u 31 = moved save_regs r 31" { apply uo { simp } { simp } }
      have y1 "moved save_regs r 31 = r 31" { apply save_other; right; simp }
      rewrite [x1, y1] }
  have fu "fine u h"
    { have t "fines (Mach u z c (r 29) h)"
        { apply reaches_fine "f" "R" "W" "Mach r z c p h" { assumption } { assumption } { rewrite [fines_def]; assumption } }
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
  have call "!R W r' z c h (Q:num -> (num -> num) -> bool). fine r' h /\ stack R W r' n /\ (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r' n) (safe W r' n) r' h Q ==> (?k z1 c1 h1. reaches f R W (Mach r' z c (r 29) h) (Mach k z1 c1 (r' 30) h1) /\ Q (k 0) h1 /\ abi k r' /\ (!p. ~(r' 31 <= p + n /\ p < r' 31) /\ ~(M:(num -> num) -> num -> bool) r' p ==> h1 p = h p))" { assumption }
  obtain "?k z1 c1 h1. reaches f R W (Mach u z c (r 29) h) (Mach k z1 c1 (u 30) h1) /\ Q u (k 0) h1 /\ abi k u /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> h1 p = h p)"
    { apply call >> assumption }
  have ab "abi k u" { assumption }
  unfold_at ab [abi_def]
  have keep "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = (u:num -> num) y" { assumption }
  have mem "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~(M:(num -> num) -> num -> bool) u p ==> (h1:num -> num) p = h p" { assumption }
  unfold_at mem [u31]
  have s3 "reaches f R W (Mach k z1 c1 (p + 40 + 32 + 4) h1) (Mach (moved (back_regs d) k) z1 c1 (p + 40 + 32 + 4 + mlen (back_regs d)) h1) /\ installed Nil f (p + 40 + 32 + 4 + mlen (back_regs d))"
    { apply moves_run { assumption } { rewrite [l3]; arith } }
  have pe "p + 40 + 32 + 4 + mlen (back_regs d) = p + 124" { rewrite [l3]; arith }
  unfold_at s3 [pe]
  have ret "reaches f R W (Mach u z c (r 29) h) (Mach k z1 c1 (u 30) h1)" { assumption }
  unfold_at ret [u30]
  exists "moved (back_regs d) k" "z1" "c1" "h1" "u"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach u z c (r 29) h" { assumption }
    apply reaches_trans "f" "R" "W" "Mach u z c (r 29) h" "Mach k z1 c1 (p + 40 + 32 + 4) h1" >> assumption }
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

primrec plain:
  (plain Skip <=> T) /\
  (!x e. plain (Assign x e) <=> T) /\
  (!x i e. plain (Write x i e) <=> F) /\
  (!c d. plain (Seq c d) <=> plain c /\ plain d) /\
  (!b c d. plain (If b c d) <=> plain c /\ plain d) /\
  (!b inv m c. plain (While b inv m c) <=> plain c) /\
  (!y x e n c. plain (BorrowMut y x e n c) <=> F) /\
  (!y x e n c. plain (BorrowShared y x e n c) <=> F) /\
  (!P. plain (Assert P) <=> T);

theorem plain_same: !c s l a t k d. exec c s l a t k d ==> plain c ==> k = l /\ d = a
proof
  apply exec_induct
  { intro; simp }
  { intro; simp }
  { intro; unfold_at h4 [plain_def]; absurd }
  { intro; unfold_at h3 [plain_def]
    have x "s1 = (s1:num -> num)" { simp }
    use h1; use h2; simp }
  { intro; unfold_at h4 [plain_def]; use h3; simp }
  { intro; unfold_at h4 [plain_def]; use h3; simp }
  { intro; simp }
  { intro; have w "plain (While b inv m c)" { assumption }
    have pc "plain c" { unfold_at w [plain_def]; assumption }
    use h3; use h4; simp }
  { intro; unfold_at h3 [plain_def]; absurd }
  { intro; unfold_at h3 [plain_def]; absurd }
  { intro; simp }
qed

define below (i:((num -> num) -> (num -> num) -> (num -> num -> num) -> bool)) (m:((num -> num) -> (num -> num) -> (num -> num -> num) -> num)) (t:num -> num) (l:num -> num) (d:num -> num -> num) u k e =
  i u k e /\ m u k e < m t l d;

primrec wpp:
  (!c Q (s:num -> num) (l:num -> num) (a:num -> num -> num). wpp (Run c) Q s l a <=> wp c Q s l a /\ vc c Q) /\
  (!x y Q s l a. wpp (Then x y) Q s l a <=> wpp x (wpp y Q) s l a) /\
  (!b x y Q s l a. wpp (Choose b x y) Q s l a <=>
    bsafe b s l a /\ (if bval b s l a then wpp x Q s l a else wpp y Q s l a)) /\
  (!z A d Q s l a. wpp (Invoke z A d) Q s l a <=> z s l a (\v a1. Q (UPDATE s d v) l a1)) /\
  (!b i m x Q s l a. wpp (Loop b i m x) Q s l a <=> i s l a /\
    (!t d. i t l d ==> bsafe b t l d /\ (bval b t l d ==> wpp x (below i m t l d) t l d) /\
      (~bval b t l d ==> Q t l d)));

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

primrec pfits:
  (!c S. pfits (Run c) S <=> cfits c S) /\
  (!x y S. pfits (Then x y) S <=> pfits x S /\ pfits y S) /\
  (!b x y S. pfits (Choose b x y) S <=> bfits b 10 S /\ pfits x S /\ pfits y S) /\
  (!z A d S. pfits (Invoke z A d) S <=> scalar S d /\ (!j. j < 8 ==> A j < 10)) /\
  (!b i m x S. pfits (Loop b i m x) S <=> bfits b 10 S /\ pfits x S);

primrec pcheck:
  (!c E. pcheck (Run c) E <=> ccheck c E /\ plain c) /\
  (!x y E. pcheck (Then x y) E <=> pcheck x E /\ pcheck y E) /\
  (!b x y E. pcheck (Choose b x y) E <=> bcheck b E /\ pcheck x E /\ pcheck y E) /\
  (!z A d (E:num -> perm). pcheck (Invoke z A d) E <=> T) /\
  (!b i m x E. pcheck (Loop b i m x) E <=> bcheck b E /\ pcheck x E);

primrec linked:
  (!c (M:(num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (S:num -> bool) (E:num -> perm).
    linked (Run c) M Z S E <=> T) /\
  (!x y M Z S E. linked (Then x y) M Z S E <=> linked x M Z S E /\ linked y M Z S E) /\
  (!b x y M Z S E. linked (Choose b x y) M Z S E <=> linked x M Z S E /\ linked y M Z S E) /\
  (!z A d M Z S E. linked (Invoke z A d) M Z S E <=>
    (!U V r s l a b h Q g. agree S r s l b /\ views U V b l h E a /\ z s l a Q /\
      (!j. j < 8 ==> g j = r (A j)) ==> Z U V g h (\v h1. (!q. U q /\ ~M g q ==> h1 q = h q) ==> ?a1. Q v a1 /\ matches E l a1 b h1)) /\
    (!r s l a b g q Q. agree S r s l b /\ z s l a Q /\ (!j. j < 8 ==> g j = r (A j)) /\ M g q ==> owned E l b q)) /\
  (!b i m x M Z S E. linked (Loop b i m x) M Z S E <=> linked x M Z S E);

define ready f R W n M Z S E (l:num -> num) (a:num -> num -> num) (b:num -> num) (r:num -> num) (s:num -> num) (h:num -> num) =
  fine r h /\ stack R W r n /\ meets f (r 29) n M Z /\ agree S r s l b /\
  views (safe R r n) (safe W r n) b l h E a;

theorem moves_on_trans: !n D r h k h1 m h2. moves_on n D r h k h1 /\ moves_on n D k h1 m h2 ==>
  moves_on n D r h m h2
proof
  intro; unfold_at h1 [moves_on_def]; unfold_at h2 [moves_on_def]
  have a1 "!y. outer y ==> k y = (r:num -> num) y" { assumption }
  have a2 "!y. outer y ==> m y = (k:num -> num) y" { assumption }
  have b1 "!q. ~(r 31 <= q + n /\ q < r 31) /\ ~(D:num -> bool) q ==> h1 q = (h:num -> num) q" { assumption }
  have b2 "!q. ~(k 31 <= q + n /\ q < k 31) /\ ~(D:num -> bool) q ==> h2 q = (h1:num -> num) q" { assumption }
  have sp "k 31 = (r:num -> num) 31" { apply a1; simp [outer_sp] }
  unfold_at b2 [sp]
  have b3 "!q. ~(r 31 <= q + n /\ q < r 31) /\ ~(D:num -> bool) q ==> h2 q = (h1:num -> num) q" { assumption }
  unfold [moves_on_def]; split
  { intro1; intro1; note x a1 "y"; note y1 a2 "y"; rewrite [y1, x] }
  { intro1; intro1
    have x "h1 q = (h:num -> num) q" { apply b1; assumption }
    have y1 "h2 q = (h1:num -> num) q" { apply b3; assumption }
    rewrite [y1, x] }
qed

theorem moves_on_mono: !n D G r h k h1. moves_on n D r h k h1 /\ (!q. D q ==> G q) ==> moves_on n G r h k h1
proof
  intro; unfold_at h1 [moves_on_def]
  have b1 "!q. ~(r 31 <= q + n /\ q < r 31) /\ ~(D:num -> bool) q ==> h1 q = (h:num -> num) q" { assumption }
  have fg "!q. (D:num -> bool) q ==> G q" { assumption }
  unfold [moves_on_def]; split
  { assumption }
  { intro1; intro1
    have no "~(D:num -> bool) q" { intro; have g "(G:num -> bool) q" { apply fg; assumption }; absurd }
    apply b1 >> assumption }
qed

theorem safe_same: !R (k:num -> num) r n. k 31 = r 31 ==> safe R k n = safe R r n
proof intro; unfold [safe_def]; rewrite [h1] qed

theorem ready_next: !f R W n M Z S E l a b r s h D k t h1 a1.
  ready f R W n M Z S E l a b r s h /\ moves_on n D r h k h1 /\ fine k h1 /\ agree S k t l b /\
  matches E l a1 b h1 ==>
  ready f R W n M Z S E l a1 b k t h1
proof
  intro; unfold_at h1 [ready_def]; unfold_at h2 [moves_on_def]
  have a1 "!y. outer y ==> k y = (r:num -> num) y" { assumption }
  have sp "k 31 = (r:num -> num) 31" { apply a1; simp [outer_sp] }
  have im "k 29 = (r:num -> num) 29" { apply a1; simp [outer_sp] }
  have st "stack R W r n" { assumption }
  unfold_at st [stack_def]
  have vw "views (safe R r n) (safe W r n) b l h E a" { assumption }
  unfold_at vw [views_def]
  note s1 safe_same "R" "k" "r" "n"
  note s2 safe_same "W" "k" "r" "n"
  unfold [ready_def]; conjs
  { assumption }
  { unfold [stack_def, sp]; conjs >> assumption }
  { rewrite [im]; assumption }
  { assumption }
  { unfold [views_def, s1, s2]; conjs >> assumption }
qed

theorem saved_outer: !n D r h k. saved k r ==> moves_on n D r h k h
proof
  intro; unfold_at h1 [saved_def]; unfold [moves_on_def, outer_def]; split
  { intro; apply h1; cases h2 >> arith }
  { intro; simp }
qed

theorem agree_kept: !S E r s l b b1. agree S r s l b1 /\ kept E l b l b1 /\
  (!x. S x ==> ~(E x = Dead)) ==> agree S r s l b
proof
  intro; unfold_at h1 [agree_def]; unfold_at h2 [kept_def]
  have lv "!x. S x ==> ~(E x = Dead)" { assumption }
  have kp "!x. ~(E x = Dead) ==> l x = l x /\ b1 x = (b:num -> num) x" { assumption }
  have sl "!x. S x ==> r x = b1 x /\ r (x + 1) = (l:num -> num) x" { assumption }
  unfold [agree_def]; conjs
  { assumption }
  { assumption }
  { intro1; intro1
    note v lv "x"; use kp "x"; use sl "x"
    have e "b1 x = (b:num -> num) x" { assumption }
    simp }
qed

theorem agree_result: !S r s l b k d v. agree S r s l b /\ scalar S d /\ k d = v /\
  (!y. y < 10 /\ ~(y = d) ==> k y = r y) ==> agree S k (UPDATE s d v) l b
proof
  intro
  have up "agree S (UPDATE r d v) (UPDATE s d v) l b" { apply agree_update >> assumption }
  apply agree_low "S" "k" "UPDATE r d v"
  { intro; unfold [UPDATE_def]; cases "y = (d:num)"
    { have e "y = (d:num)" { assumption }; rewrite [e]; simp }
    { simp } }
  { assumption }
qed

theorem reach_fine: !f R W r z c p h k z1 c1 q h1.
  reaches f R W (Mach r z c p h) (Mach k z1 c1 q h1) /\ (!p. tame (f p)) /\ fine r h ==> fine k h1
proof
  intro
  have t "fines (Mach k z1 c1 q h1)"
    { apply reaches_fine "f" "R" "W" "Mach r z c p h" { assumption } { assumption } { rewrite [fines_def]; assumption } }
  unfold_at t [fines_def]; assumption
qed

theorem same_heap: !E l a b h h1. matches E l a b h /\ matches E l a b h1 /\
  (!q. ~owned E l b q ==> h1 q = h q) ==> h1 = h
proof
  intro; unfold_at h1 [matches_def]; unfold_at h2 [matches_def]
  have m0 "!x i. readable E x /\ i < l x ==> (a:num -> num -> num) x i = h (b x + i)" { assumption }
  have m1 "!x i. readable E x /\ i < l x ==> (a:num -> num -> num) x i = h1 (b x + i)" { assumption }
  have fr "!q. ~owned E l b q ==> (h1:num -> num) q = h q" { assumption }
  ext
  cases "owned E l b x"
  { have o "owned E l b x" { assumption }
    unfold_at o [owned_def]
    have rd "readable E x'" { apply unique_readable; assumption }
    have e0 "(a:num -> num -> num) x' i = h (b x' + i)" { apply m0 >> assumption }
    have e1 "(a:num -> num -> num) x' i = h1 (b x' + i)" { apply m1 >> assumption }
    have ex "x = (b:num -> num) x' + i" { assumption }
    rewrite [ex]; arith }
  { apply fr; assumption }
qed

theorem strong_num: !P. (!N. (!K. K < N ==> P K) ==> P N) ==> !N. P N
proof intro1; intro1; apply wf_induct; assumption qed

theorem prog_correct: !c f R W n M Z S E l a b Q s p q r z w h.
  wpp c Q s l a /\ pfits c S /\ pcheck c E /\ linked c M Z S E /\
  (!x. S x ==> ~(E x = Dead)) /\ (!p. tame (f p)) /\ ready f R W n M Z S E l a b r s h /\
  installed (pcomp c) f p /\ q = p + size (pcomp c) /\ q < WORD ==>
  ?k z1 w1 h1 t a1. reaches f R W (Mach r z w p h) (Mach k z1 w1 q h1) /\
    Q t l a1 /\ ready f R W n M Z S E l a1 b k t h1 /\ moves_on n (owned E l b) r h k h1
proof
  apply prog_induct
  { intro
    have rdy "ready f R W n M Z S E l a b r s h" { assumption }
    unfold_at h1 [wpp_def]; unfold_at h2 [pfits_def]; unfold_at h3 [pcheck_def]
    unfold_at rdy [ready_def]
    have code "installed (pcomp (Run x0)) f p" { assumption }
    unfold_at code [pcomp_def]
    have len "q = p + size (pcomp (Run x0))" { assumption }
    unfold_at len [pcomp_def]
    note run vc_terminates "x0" "Q"
    obtain "?t k d. exec x0 s l a t k d /\ Q t k d" { apply run; assumption }
    note pl plain_same "x0" "s" "l" "a" "t" "k" "d"
    have kl "k = (l:num -> num)" { simp }
    have da "d = (a:num -> num -> num)" { simp }
    have ex "exec x0 s l a t k d" { assumption }
    have qq "(Q:(num -> num) -> (num -> num) -> (num -> num -> num) -> bool) t k d" { assumption }
    unfold_at ex [kl, da]; unfold_at qq [kl, da]
    have up "!q. safe R r n q ==> R q" { intro1; unfold [safe_def]; intro; assumption }
    have uw "!q. safe W r n q ==> W q" { intro1; unfold [safe_def]; intro; assumption }
    have vw "views (safe R r n) (safe W r n) b l h E a" { assumption }
    note body run_com "x0" "s" "l" "a" "t" "l" "a" "f" "safe R r n" "safe W r n" "R" "W" "S" "E" "p" "r" "z" "w" "h" "b"
    obtain "?n z1 w1 b1 h1. reaches f R W (Mach r z w p h) (Mach n z1 w1 (p + size (ccomp x0)) h1) /\ agree S n t l b1 /\ saved n r /\ kept E l b l b1 /\ matches E l a b1 h1 /\ (!q. ~owned E l b q ==> h1 q = h q)"
      { apply body >> assumption | arith }
    have mk "matches E l a b h1" { apply matches_kept "E" "l" "a" "b1" "h1" "l" "b" >> assumption }
    unfold_at vw [views_def]
    have m0 "matches E l a b h" { assumption }
    have hh "h1 = (h:num -> num)" { apply same_heap "E" "l" "a" "b" >> assumption }
    have go0 "reaches f R W (Mach r z w p h) (Mach n' z1 w1 (p + size (ccomp x0)) h1)" { assumption }
    unfold_at go0 [hh]
    have go1 "reaches f R W (Mach r z w p h) (Mach n' z1 w1 q h)"
      { have e "q = p + size (ccomp x0)" { assumption }
        rewrite [e]; assumption }
    note ag agree_kept "S" "E" "n'" "t" "l" "b" "b1"
    note on saved_outer "n" "owned E l b" "r" "h" "n'"
    note fn reach_fine "f" "R" "W" "r" "z" "w" "p" "h" "n'" "z1" "w1" "q" "h"
    exists "n'" "z1" "w1" "h" "t" "a"; conjs
    { assumption }
    { assumption }
    { apply ready_next "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "r" "s" "h" "owned E l b" >> assumption }
    { assumption } }
  { intro
    unfold_at h3 [wpp_def]; unfold_at h4 [pfits_def]; unfold_at h5 [pcheck_def]
    unfold_at h6 [linked_def]
    have code "installed (pcomp (Then x0 x1)) f p" { assumption }
    unfold_at code [pcomp_def, installed_app]
    have len "q = p + size (pcomp (Then x0 x1))" { assumption }
    unfold_at len [pcomp_def, size_app]
    obtain "?k z1 w1 h1 t a1. reaches f R W (Mach r z w p h) (Mach k z1 w1 (p + size (pcomp x0)) h1) /\ wpp x1 Q t l a1 /\ ready f R W n M Z S E l a1 b k t h1 /\ moves_on n (owned E l b) r h k h1"
      { apply h1 "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "wpp x1 Q" "s" >> assumption | arith }
    obtain "?m z2 w2 h2 u a2. reaches f R W (Mach k z1 w1 (p + size (pcomp x0)) h1) (Mach m z2 w2 q h2) /\ Q u l a2 /\ ready f R W n M Z S E l a2 b m u h2 /\ moves_on n (owned E l b) k h1 m h2"
      { apply h2 "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a1" "b" "Q" "t" >> assumption | arith }
    exists "m" "z2" "w2" "h2" "u" "a2"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p h" "Mach k z1 w1 (p + size (pcomp x0)) h1" >> assumption }
    { assumption }
    { assumption }
    { apply moves_on_trans "n" "owned E l b" "r" "h" "k" "h1" >> assumption } }
  { intro
    unfold_at h3 [wpp_def]; unfold_at h4 [pfits_def]; unfold_at h5 [pcheck_def]
    unfold_at h6 [linked_def]
    have rdy "ready f R W n M Z S E l a b r s h" { assumption }
    have open "ready f R W n M Z S E l a b r s h" { assumption }
    unfold_at open [ready_def]
    have code "installed (pcomp (Choose x0 x1 x2)) f p" { assumption }
    unfold_at code [pcomp_def, installed_app, installed_def]
    have len "q = p + size (pcomp (Choose x0 x1 x2))" { assumption }
    unfold_at len [pcomp_def, size_app, size_def]
    have up "!q. safe R r n q ==> R q" { intro1; unfold [safe_def]; intro; assumption }
    have uw "!q. safe W r n q ==> W q" { intro1; unfold [safe_def]; intro; assumption }
    have vw "views (safe R r n) (safe W r n) b l h E a" { assumption }
    note al views_allowed "safe R r n" "safe W r n" "R" "W" "b" "l" "h" "E" "a"
    unfold_at vw [views_def]
    have mt0 "matches E l a b h" { assumption }
    note g bcheck_sound "x0" "E" "s" "l" "a" "b" "h" "R" "W"
    have gm "bmem x0 R s l b h" { simp }
    have gv "bval x0 s l (view b h) <=> bval x0 s l a" { simp }
    obtain "?k z1 w1. reaches f R W (Mach r z w p h) (Mach k z1 w1 (p + size (bcomp x0 10)) h) /\ k 10 = (if bval x0 s l (view b h) then 1 else 0) /\ agree S k s l b /\ saved k r"
      { apply bcomp_run "S" >> assumption | arith }
    note on saved_outer "n" "owned E l b" "r" "h" "k"
    note fn reach_fine "f" "R" "W" "r" "z" "w" "p" "h" "k" "z1" "w1" "p + size (bcomp x0 10)" "h"
    have rk "ready f R W n M Z S E l a b k s h"
      { apply ready_next "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "r" "s" "h" "owned E l b" >> assumption }
    have i1 "f (p + size (bcomp x0 10)) = Cbz 10 (8 + size (pcomp x1))" { assumption }
    have i2 "f (p + size (bcomp x0 10) + 4 + size (pcomp x1)) = Branch (4 + size (pcomp x2))" { assumption }
    have flag "k 10 = (if bval x0 s l (view b h) then 1 else 0)" { assumption }
    have pick "if bval x0 s l a then wpp x1 Q s l a else wpp x2 Q s l a" { assumption }
    cases "bval x0 s l a"
    { have yes "bval x0 s l a <=> T" { split { intro; simp } { intro; assumption } }
      unfold_at flag [gv, yes, cond_true]; unfold_at pick [yes, cond_true]
      have v "k 10 = 1" { assumption }
      have w1 "WADD (p + size (bcomp x0 10)) 4 = p + size (bcomp x0 10) + 4" { apply wadd_small { simp } { arith } }
      have w2 "WADD (p + size (bcomp x0 10) + 4 + size (pcomp x1)) (4 + size (pcomp x2)) = q" { apply wadd_small { arith } { assumption } }
      obtain "?m z2 w2 h2 t a1. reaches f R W (Mach k z1 w1 (p + size (bcomp x0 10) + 4) h) (Mach m z2 w2 (p + size (bcomp x0 10) + 4 + size (pcomp x1)) h2) /\ Q t l a1 /\ ready f R W n M Z S E l a1 b m t h2 /\ moves_on n (owned E l b) k h m h2"
        { apply h1 "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "Q" "s" >> assumption | arith }
      exists "m" "z2" "w2" "h2" "t" "a1"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z w p h" "Mach k z1 w1 (p + size (bcomp x0 10)) h" { assumption }
        apply reaches_rule2; rewrite [step_def, i1, go_def, v, one_ne, cond_false, w1]
        apply reaches_trans "f" "R" "W" "Mach k z1 w1 (p + size (bcomp x0 10) + 4) h" "Mach m z2 w2 (p + size (bcomp x0 10) + 4 + size (pcomp x1)) h2" { assumption }
        apply reaches_rule2; rewrite [step_def, i2, go_def, w2]
        apply reaches_rule1 }
      { assumption }
      { assumption }
      { apply moves_on_trans "n" "owned E l b" "r" "h" "k" "h" >> assumption } }
    { have no "bval x0 s l a <=> F" { split { intro; absurd } { intro; absurd } }
      unfold_at flag [gv, no, cond_false]; unfold_at pick [no, cond_false]
      have v "k 10 = 0" { assumption }
      have w1 "WADD (p + size (bcomp x0 10)) (8 + size (pcomp x1)) = p + size (bcomp x0 10) + 4 + size (pcomp x1) + 4" { apply wadd_small { arith } { arith } }
      obtain "?m z2 w2 h2 t a1. reaches f R W (Mach k z1 w1 (p + size (bcomp x0 10) + 4 + size (pcomp x1) + 4) h) (Mach m z2 w2 q h2) /\ Q t l a1 /\ ready f R W n M Z S E l a1 b m t h2 /\ moves_on n (owned E l b) k h m h2"
        { apply h2 "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "Q" "s" >> assumption | arith }
      exists "m" "z2" "w2" "h2" "t" "a1"; conjs
      { apply reaches_trans "f" "R" "W" "Mach r z w p h" "Mach k z1 w1 (p + size (bcomp x0 10)) h" { assumption }
        apply reaches_rule2; rewrite [step_def, i1, go_def, v, zero_eq, cond_true, w1]
        assumption }
      { assumption }
      { assumption }
      { apply moves_on_trans "n" "owned E l b" "r" "h" "k" "h" >> assumption } } }
  { intro
    have rdy "ready f R W n M Z S E l a b r s h" { assumption }
    have open "ready f R W n M Z S E l a b r s h" { assumption }
    unfold_at open [ready_def]
    unfold_at h1 [wpp_def]; unfold_at h2 [pfits_def]
    have lk "linked (Invoke x0 x1 x2) M Z S E" { assumption }
    unfold_at lk [linked_def]
    have give "!U V r s l a b h Q g. agree S r s l b /\ views U V b l h E a /\ x0 s l a Q /\ (!j. j < 8 ==> g j = r (x1 j)) ==> (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V g h (\v h1. (!q. U q /\ ~M g q ==> h1 q = h q) ==> ?a1. Q v a1 /\ matches E l a1 b h1)" { assumption }
    have sub "!r s l a b g q Q. agree S r s l b /\ x0 s l a Q /\ (!j. j < 8 ==> g j = r ((x1:num -> num) j)) /\ (M:(num -> num) -> num -> bool) g q ==> owned E l b q" { assumption }
    have code "installed (pcomp (Invoke x0 x1 x2)) f p" { assumption }
    unfold_at code [pcomp_def]
    have len "q = p + size (pcomp (Invoke x0 x1 x2))" { assumption }
    unfold_at len [pcomp_def, call_size]
    have goal2 "q = p + 124" { assumption }
    have sc "scalar S x2" { assumption }
    note small scalar_small "S" "x2"
    have zall "!g. (!j. j < 8 ==> g j = r ((x1:num -> num) j)) ==> (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (safe R r n) (safe W r n) g h (\v h1. (!q. safe R r n q /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q) ==> ?a1. Q (UPDATE s x2 v) l a1 /\ matches E l a1 b h1)"
      { intro1; intro1
        apply give "safe R r n" "safe W r n" "r" "s" "l" "a" "b" >> assumption }
    note call call_run "f" "R" "W" "n" "M" "Z" "x1" "x2" "r" "z" "w" "p" "h" "\g v h1. (!q. safe R r n q /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q) ==> ?a1. Q (UPDATE s x2 v) l a1 /\ matches E l a1 b h1"
    obtain "?k z1 c1 h1 g. reaches f R W (Mach r z w p h) (Mach k z1 c1 (p + 124) h1) /\ ((!q. safe R r n q /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q) ==> ?a1. Q (UPDATE s x2 (k x2)) l a1 /\ matches E l a1 b h1) /\ (!y. y < 10 /\ ~(y = x2) ==> k y = r y) /\ (!j. j < 8 ==> g j = r (x1 j)) /\ moves_on n (M g) r h k h1"
      { apply call >> assumption | arith }
    have pp "(!q. safe R r n q /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q) ==> ?a1. Q (UPDATE s x2 (k x2)) l a1 /\ matches E l a1 b h1" { assumption }
    have mo "moves_on n (owned E l b) r h k h1"
      { apply moves_on_mono "n" "M g" { assumption }
        { intro1; intro1; apply sub "r" "s" "l" "a" "b" "g" "q'" "\v. Q (UPDATE s x2 v) l" >> assumption } }
    have mo2 "moves_on n (M g) r h k h1" { assumption }
    unfold_at mo2 [moves_on_def]
    have fr0 "!q. ~(r 31 <= q + n /\ q < r 31) /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q" { assumption }
    have fr "!q. safe R r n q /\ ~(M:(num -> num) -> num -> bool) g q ==> h1 q = h q"
      { intro1; intro1; apply fr0
        { have sq "safe R r n q'" { assumption }; unfold_at sq [safe_def]; assumption }
        { assumption } }
    have ex1 "?a1. Q (UPDATE s x2 (k x2)) l a1 /\ matches E l a1 b h1" { apply pp; assumption }
    obtain "?a1. Q (UPDATE s x2 (k x2)) l a1 /\ matches E l a1 b h1" { assumption }
    have ag "agree S k (UPDATE s x2 (k x2)) l b"
      { apply agree_result "S" "r" { assumption } { assumption } { simp } { assumption } }
    have go1 "reaches f R W (Mach r z w p h) (Mach k z1 c1 q h1)" { rewrite [goal2]; assumption }
    note fn reach_fine "f" "R" "W" "r" "z" "w" "p" "h" "k" "z1" "c1" "q" "h1"
    exists "k" "z1" "c1" "h1" "UPDATE s x2 (k x2)" "a1"; conjs
    { assumption }
    { assumption }
    { apply ready_next "f" "R" "W" "n" "M" "Z" "S" "E" "l" "a" "b" "r" "s" "h" "owned E l b" >> assumption }
    { assumption } }
  { intro
    have wl "wpp (Loop x0 x1 x2 x3) Q s l a" { assumption }
    unfold_at wl [wpp_def]
    have st "!t d. x1 t l d ==> bsafe x0 t l d /\ (bval x0 t l d ==> wpp x3 (below x1 x2 t l d) t l d) /\ (~bval x0 t l d ==> Q t l d)" { assumption }
    have i0 "x1 s l a" { assumption }
    have pf "pfits (Loop x0 x1 x2 x3) S" { assumption }
    unfold_at pf [pfits_def]
    have pc "pcheck (Loop x0 x1 x2 x3) E" { assumption }
    unfold_at pc [pcheck_def]
    have lk "linked (Loop x0 x1 x2 x3) M Z S E" { assumption }
    unfold_at lk [linked_def]
    have code "installed (pcomp (Loop x0 x1 x2 x3)) f p" { assumption }
    unfold_at code [pcomp_def, installed_app, installed_def]
    have len "q = p + size (pcomp (Loop x0 x1 x2 x3))" { assumption }
    unfold_at len [pcomp_def, size_app, size_def]
    have ql "q = p + size (bcomp x0 10) + 4 + size (pcomp x3) + 4" { arith }
    have i1 "f (p + size (bcomp x0 10)) = Cbz 10 (8 + size (pcomp x3))" { assumption }
    have i2 "f (p + size (bcomp x0 10) + 4 + size (pcomp x3)) = Branch (BACK (size (bcomp x0 10) + 4 + size (pcomp x3)))" { assumption }
    have loop "!N t d r1 z1 w1 g1. x2 t l d = N ==> x1 t l d /\ ready f R W n M Z S E l d b r1 t g1 ==> ?k z2 w2 h2 t2 a2. reaches f R W (Mach r1 z1 w1 p g1) (Mach k z2 w2 q h2) /\ Q t2 l a2 /\ ready f R W n M Z S E l a2 b k t2 h2 /\ moves_on n (owned E l b) r1 g1 k h2"
      { apply strong_num; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
        have ih "!K. K < N ==> (!t d r1 z1 w1 g1. x2 t l d = K ==> x1 t l d /\ ready f R W n M Z S E l d b r1 t g1 ==> (?k z2 w2 h2 t2 a2. reaches f R W (Mach r1 z1 w1 p g1) (Mach k z2 w2 q h2) /\ Q t2 l a2 /\ ready f R W n M Z S E l a2 b k t2 h2 /\ moves_on n (owned E l b) r1 g1 k h2))" { assumption }
        have eqn "x2 t l d = N" { assumption }
        have it "x1 t l d" { assumption }
        have rdy "ready f R W n M Z S E l d b r1 t g1" { assumption }
        obtain "bsafe x0 t l d /\ (bval x0 t l d ==> wpp x3 (below x1 x2 t l d) t l d) /\ (~bval x0 t l d ==> Q t l d)"
          { apply st; assumption }
        have hb "bval x0 t l d ==> wpp x3 (below x1 x2 t l d) t l d" { assumption }
        have hq "~bval x0 t l d ==> Q t l d" { assumption }
        have open "ready f R W n M Z S E l d b r1 t g1" { assumption }
        unfold_at open [ready_def]
        have up "!q. safe R r1 n q ==> R q" { intro1; unfold [safe_def]; intro; assumption }
        have uw "!q. safe W r1 n q ==> W q" { intro1; unfold [safe_def]; intro; assumption }
        have vw "views (safe R r1 n) (safe W r1 n) b l g1 E d" { assumption }
        note al views_allowed "safe R r1 n" "safe W r1 n" "R" "W" "b" "l" "g1" "E" "d"
        unfold_at vw [views_def]
        have mt0 "matches E l d b g1" { assumption }
        note g bcheck_sound "x0" "E" "t" "l" "d" "b" "g1" "R" "W"
        have gm "bmem x0 R t l b g1" { simp }
        have gv "bval x0 t l (view b g1) <=> bval x0 t l d" { simp }
        obtain "?k z2 w2. reaches f R W (Mach r1 z1 w1 p g1) (Mach k z2 w2 (p + size (bcomp x0 10)) g1) /\ k 10 = (if bval x0 t l (view b g1) then 1 else 0) /\ agree S k t l b /\ saved k r1"
          { apply bcomp_run "S" >> assumption | arith }
        note on saved_outer "n" "owned E l b" "r1" "g1" "k"
        note fn reach_fine "f" "R" "W" "r1" "z1" "w1" "p" "g1" "k" "z2" "w2" "p + size (bcomp x0 10)" "g1"
        have rk "ready f R W n M Z S E l d b k t g1"
          { apply ready_next "f" "R" "W" "n" "M" "Z" "S" "E" "l" "d" "b" "r1" "t" "g1" "owned E l b" >> assumption }
        have flag "k 10 = (if bval x0 t l (view b g1) then 1 else 0)" { assumption }
        cases "bval x0 t l d"
        { have yes "bval x0 t l d <=> T" { split { intro; simp } { intro; assumption } }
          unfold_at flag [gv, yes, cond_true]
          have one "k 10 = 1" { assumption }
          have body "wpp x3 (below x1 x2 t l d) t l d" { apply hb; assumption }
          have w1 "WADD (p + size (bcomp x0 10)) 4 = p + size (bcomp x0 10) + 4" { apply wadd_small { simp } { arith } }
          have back "WADD (p + size (bcomp x0 10) + 4 + size (pcomp x3)) (BACK (size (bcomp x0 10) + 4 + size (pcomp x3))) = p" { apply wadd_back >> arith }
          obtain "?k2 z3 w3 h2 t2 a2. reaches f R W (Mach k z2 w2 (p + size (bcomp x0 10) + 4) g1) (Mach k2 z3 w3 (p + size (bcomp x0 10) + 4 + size (pcomp x3)) h2) /\ below x1 x2 t l d t2 l a2 /\ ready f R W n M Z S E l a2 b k2 t2 h2 /\ moves_on n (owned E l b) k g1 k2 h2"
            { apply h1 "f" "R" "W" "n" "M" "Z" "S" "E" "l" "d" "b" "below x1 x2 t l d" "t" >> assumption | arith }
          have bl "below x1 x2 t l d t2 l a2" { assumption }
          unfold_at bl [below_def]
          have lt "x2 t2 l a2 < N" { arith }
          obtain "?k3 z4 w4 h3 t3 a3. reaches f R W (Mach k2 z3 w3 p h2) (Mach k3 z4 w4 q h3) /\ Q t3 l a3 /\ ready f R W n M Z S E l a3 b k3 t3 h3 /\ moves_on n (owned E l b) k2 h2 k3 h3"
            { have ih2 "!t d r1 z1 w1 g1. x2 t l d = x2 t2 l a2 ==> x1 t l d /\ ready f R W n M Z S E l d b r1 t g1 ==> (?k z2 w2 h2 t2 a2. reaches f R W (Mach r1 z1 w1 p g1) (Mach k z2 w2 q h2) /\ Q t2 l a2 /\ ready f R W n M Z S E l a2 b k t2 h2 /\ moves_on n (owned E l b) r1 g1 k h2)"
                { apply ih; assumption }
              apply ih2 "t2" "a2" >> assumption | simp }
          exists "k3" "z4" "w4" "h3" "t3" "a3"; conjs
          { apply reaches_trans "f" "R" "W" "Mach r1 z1 w1 p g1" "Mach k z2 w2 (p + size (bcomp x0 10)) g1" { assumption }
            apply reaches_rule2; rewrite [step_def, i1, go_def, one, one_ne, cond_false, w1]
            apply reaches_trans "f" "R" "W" "Mach k z2 w2 (p + size (bcomp x0 10) + 4) g1" "Mach k2 z3 w3 (p + size (bcomp x0 10) + 4 + size (pcomp x3)) h2" { assumption }
            apply reaches_rule2; rewrite [step_def, i2, go_def, back]
            assumption }
          { assumption }
          { assumption }
          { apply moves_on_trans "n" "owned E l b" "r1" "g1" "k" "g1" { assumption }
            { apply moves_on_trans "n" "owned E l b" "k" "g1" "k2" "h2" >> assumption } } }
        { have no "bval x0 t l d <=> F" { split { intro; absurd } { intro; absurd } }
          unfold_at flag [gv, no, cond_false]
          have v "k 10 = 0" { assumption }
          have qd "Q t l d" { apply hq; assumption }
          have w1 "WADD (p + size (bcomp x0 10)) (8 + size (pcomp x3)) = q" { apply wadd_small { arith } { assumption } }
          exists "k" "z2" "w2" "g1" "t" "d"; conjs
          { apply reaches_trans "f" "R" "W" "Mach r1 z1 w1 p g1" "Mach k z2 w2 (p + size (bcomp x0 10)) g1" { assumption }
            apply reaches_rule2; rewrite [step_def, i1, go_def, v, zero_eq, cond_true, w1]
            apply reaches_rule1 }
          { assumption }
          { assumption }
          { assumption } } }
    have rdy0 "ready f R W n M Z S E l a b r s h" { assumption }
    apply loop "x2 s l a" "s" "a" "r" "z" "w" "h" >> assumption | simp }
qed

theorem no_unique_none: !x. ~((\y:num. Dead) x = Unique)
proof intro1; simp qed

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

theorem site_shared: !U V b l h g E a. views U V b l h E a /\ (!q. U q ==> g q = h q) ==>
  matches E l a b g
proof
  intro; unfold_at h1 [views_def, allowed_def, matches_def]
  have rds "!x i. readable E x /\ i < l x ==> (U:num -> bool) (b x + i)" { assumption }
  have mt "!x i. readable E x /\ i < l x ==> (a:num -> num -> num) x i = h (b x + i)" { assumption }
  have fr "!q. (U:num -> bool) q ==> (g:num -> num) q = h q" { assumption }
  unfold [matches_def]; intro1; intro1; intro1
  have u "(U:num -> bool) (b x + i)" { apply rds; assumption }
  have m "(a:num -> num -> num) x i = h (b x + i)" { apply mt; assumption }
  have e "(g:num -> num) (b x + i) = h (b x + i)" { apply fr; assumption }
  rewrite [m, e]
qed

theorem site_unique: !U V b l h g E a f w. views U V b l h E a /\ E f = Unique /\
  (!q. U q /\ ~(b f <= q /\ q < b f + l f) ==> g q = h q) /\ (!i. i < l f ==> g (b f + i) = w i) ==>
  matches E l (UPDATE a f w) b g
proof
  intro; unfold_at h1 [views_def, allowed_def, matches_def, apart_def]
  have rds "!x i. readable E x /\ i < l x ==> (U:num -> bool) (b x + i)" { assumption }
  have mt "!x i. readable E x /\ i < l x ==> (a:num -> num -> num) x i = h (b x + i)" { assumption }
  have ap "!x y i j. E x = Unique /\ readable E y /\ ~(x = y) /\ i < l x /\ j < l y ==> ~(b x + i = b y + j)" { assumption }
  have fr "!q. (U:num -> bool) q /\ ~(b f <= q /\ q < b f + l f) ==> (g:num -> num) q = h q" { assumption }
  have wf "!i. i < l f ==> (g:num -> num) (b f + i) = w i" { assumption }
  unfold [matches_def]; intro1; intro1; intro1
  have rd "readable E x" { assumption }
  have ix "i < (l:num -> num) x" { assumption }
  cases "x = (f:num)"
  { have e "x = (f:num)" { assumption }
    have il "i < (l:num -> num) f" { have t "i < (l:num -> num) x" { assumption }; simp_at t [e]; assumption }
    have z "(g:num -> num) (b f + i) = w i" { apply wf; assumption }
    rewrite [e, update_at, z] }
  { have ne "~(x = (f:num))" { assumption }
    note o update_same "a" "f" "w" "x"
    rewrite [o]
    have u "(U:num -> bool) (b x + i)" { apply rds; assumption }
    have m "(a:num -> num -> num) x i = h (b x + i)" { apply mt; assumption }
    have out "~(b f <= b x + i /\ b x + i < b f + l f)"
      { intro
        note d diff_spec "b x + i" "b f"
        have t "b x + i = b f + DIFF (b x + i) (b f)" { apply d; arith }
        have no "~(b f + DIFF (b x + i) (b f) = b x + i)"
          { apply ap "f" "x" "DIFF (b x + i) (b f)" "i"
            { assumption } { assumption } { intro; have t2 "x = (f:num)" { arith }; absurd } { arith } { assumption } }
        have yes "b f + DIFF (b x + i) (b f) = b x + i" { arith }
        absurd }
    have e "(g:num -> num) (b x + i) = h (b x + i)" { apply fr >> assumption }
    rewrite [m, e] }
qed

define contract P (E:num -> bool) (Q:num -> bool) = P /\ (!v. E v ==> Q v);

define contract2 P (E:(num -> num) -> num -> bool) (Q:num -> (num -> num) -> bool) = P /\ (!w v. E w v ==> Q v w);

theorem site_call_shared: !a V P E (Q:num -> (num -> num -> num) -> bool) U b l h G (M:(num -> num) -> num -> bool) g.
  contract P E (\v. Q v a) /\ views U V b l h G a /\ (!q. ~M g q) ==>
  contract P E (\v. !k. (!q. U q /\ ~M g q ==> k q = h q) ==> ?a1. Q v a1 /\ matches G l a1 b k)
proof
  intro; unfold_at h1 [contract_def]
  have pq "!v. E v ==> (Q:num -> (num -> num -> num) -> bool) v a" { assumption }
  have no "!q. ~(M:(num -> num) -> num -> bool) g q" { assumption }
  unfold [contract_def]; split
  { assumption }
  { intro1; intro1; intro1; intro1
    have fr "!q. (U:num -> bool) q /\ ~(M:(num -> num) -> num -> bool) g q ==> (k:num -> num) q = h q" { assumption }
    exists "a"; split
    { apply pq; assumption }
    { apply site_shared "U" "V" "b" "l" "h" "k" "G" "a" { assumption }
      { intro1; intro1; apply fr { assumption } { apply no } } } }
qed

theorem site_call_unique: !a V P E (Q:num -> (num -> num -> num) -> bool) U b l h G (M:(num -> num) -> num -> bool) g f.
  contract2 P E (\v w. Q v (UPDATE a f w)) /\ views U V b l h G a /\ G f = Unique /\
  (!q. M g q ==> b f <= q /\ q < b f + l f) ==>
  contract2 P E (\v w. !k. (!i. i < l f ==> k (b f + i) = w i) ==>
    (!q. U q /\ ~M g q ==> k q = h q) ==> ?a1. Q v a1 /\ matches G l a1 b k)
proof
  intro; unfold_at h1 [contract2_def]
  have pq "!w v. E w v ==> (Q:num -> (num -> num -> num) -> bool) v (UPDATE a f w)" { assumption }
  have mr "!q. (M:(num -> num) -> num -> bool) g q ==> b f <= q /\ q < b f + l f" { assumption }
  unfold [contract2_def]; split
  { assumption }
  { intro1; intro1; intro1; intro1; intro1; intro1
    have fr "!q. (U:num -> bool) q /\ ~(M:(num -> num) -> num -> bool) g q ==> (k:num -> num) q = h q" { assumption }
    exists "UPDATE a f w"; split
    { apply pq; assumption }
    { apply site_unique "U" "V" "b" "l" "h" "k" "G" "a" "f" "w"
      { assumption } { assumption }
      { intro1; intro1; apply fr
        { assumption }
        { intro; have rg "b f <= q /\ q < b f + l f" { apply mr; assumption }; absurd } }
      { assumption } } }
qed

theorem matches_one: !E n m (r:num -> num) d h. m = n + 1 /\ E n = Unique /\ matches E (lens r) d r h ==>
  !i. i < r m ==> h (r n + i) = d n i
proof
  intro; unfold_at h3 [matches_def]
  have mt "!x i. readable E x /\ i < lens r x ==> (d:num -> num -> num) x i = h (r x + i)" { assumption }
  have me "m = n + 1" { assumption }
  have e "(d:num -> num -> num) n i = h (r n + i)"
    { apply mt { unfold [readable_def]; right; assumption } { have t "i < (r:num -> num) m" { assumption }; simp_at t [me]; unfold [lens_def]; assumption } }
  rewrite [e]
qed


theorem views_writes: !U V b l h E a x. views U V b l h E a /\ E x = Unique ==> !i. i < l x ==> V (b x + i)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  unfold_at h1 [views_def, allowed_def]
  have wrs "!x i. E x = Unique /\ i < l x ==> (V:num -> bool) (b x + i)" { assumption }
  intro1; intro1; apply wrs >> assumption
qed

theorem cond_twice: !b (x:'a) y z. (if b then x else if b then y else z) = (if b then x else z)
proof intro; cases "b:bool" { have t "b <=> T" { split { intro; simp } { intro; assumption } }; rewrite [t, cond_true] } { have t "b <=> F" { split { intro; absurd } { intro; absurd } }; rewrite [t, cond_false] } qed

theorem le_or_next: !a b. a <= b \/ b + 1 <= a
proof intro; cases "a <= b" { left; assumption } { right; arith } qed
