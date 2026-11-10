datatype aexp =
    Lit num
  | Var num
  | Len num
  | Plus aexp aexp
  | Shr8 aexp
  | Read num aexp
  | Times aexp aexp
  | Minus aexp aexp
  | Quot aexp aexp
  | Rem aexp aexp
  | Band aexp aexp
  | Bor aexp aexp
  | Bxor aexp aexp;

datatype bexp = Less aexp aexp | Equal aexp aexp | Not bexp | And bexp bexp;

datatype com =
    Skip
  | Assign num aexp
  | Write num aexp aexp
  | Seq com com
  | If bexp com com
  | While bexp ((num -> num) -> (num -> num) -> (num -> num -> num) -> bool) ((num -> num) -> (num -> num) -> (num -> num -> num) -> num) com
  | BorrowMut num num aexp aexp com
  | BorrowShared num num aexp aexp com
  | Assert ((num -> num) -> (num -> num) -> (num -> num -> num) -> bool);

define UPDATE (s:num -> 'a) x v = \y. if y = x then v else s y;

define splice (f:num -> num) e n g = \i. if e <= i /\ i < e + n then g (DIFF i e) else f i;

define slice (f:num -> num) e = \i. f (e + i);

primrec aval:
  (!n (s:num -> num) (l:num -> num) (a:num -> num -> num). aval (Lit n) s l a = n) /\
  (!x s l a. aval (Var x) s l a = s x) /\
  (!x s l a. aval (Len x) s l a = l x) /\
  (!d e s l a. aval (Plus d e) s l a = aval d s l a + aval e s l a) /\
  (!e s l a. aval (Shr8 e) s l a = DIV (aval e s l a) 256) /\
  (!x e s l a. aval (Read x e) s l a = a x (aval e s l a)) /\
  (!d e s l a. aval (Times d e) s l a = aval d s l a * aval e s l a) /\
  (!d e s l a. aval (Minus d e) s l a = DIFF (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Quot d e) s l a = DIV (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Rem d e) s l a = MOD (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Band d e) s l a = BAND (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Bor d e) s l a = BOR (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Bxor d e) s l a = BXOR (aval d s l a) (aval e s l a));

primrec bval:
  (!d e s l a. bval (Less d e) s l a <=> aval d s l a < aval e s l a) /\
  (!d e s l a. bval (Equal d e) s l a <=> aval d s l a = aval e s l a) /\
  (!b s l a. bval (Not b) s l a <=> ~bval b s l a) /\
  (!b d s l a. bval (And b d) s l a <=> bval b s l a /\ bval d s l a);

define WORD = 18446744073709551616;

primrec asafe:
  (!n (s:num -> num) (l:num -> num) (a:num -> num -> num). asafe (Lit n) s l a <=> n < WORD) /\
  (!x s l a. asafe (Var x) s l a <=> T) /\
  (!x s l a. asafe (Len x) s l a <=> T) /\
  (!d e s l a. asafe (Plus d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval d s l a + aval e s l a < WORD) /\
  (!e s l a. asafe (Shr8 e) s l a <=> asafe e s l a) /\
  (!x e s l a. asafe (Read x e) s l a <=> asafe e s l a /\ aval e s l a < l x) /\
  (!d e s l a. asafe (Times d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval d s l a * aval e s l a < WORD) /\
  (!d e s l a. asafe (Minus d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval e s l a <= aval d s l a /\ aval d s l a < WORD) /\
  (!d e s l a. asafe (Quot d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ 0 < aval e s l a /\ aval d s l a < WORD /\ aval e s l a < WORD) /\
  (!d e s l a. asafe (Rem d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ 0 < aval e s l a /\ aval d s l a < WORD /\ aval e s l a < WORD) /\
  (!d e s l a. asafe (Band d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. asafe (Bor d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. asafe (Bxor d e) s l a <=> asafe d s l a /\ asafe e s l a);

primrec bsafe:
  (!d e s l a. bsafe (Less d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. bsafe (Equal d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!b s l a. bsafe (Not b) s l a <=> bsafe b s l a) /\
  (!b d s l a. bsafe (And b d) s l a <=> bsafe b s l a /\ bsafe d s l a);

define fits e n x s l a =
  asafe e s l a /\ asafe n s l a /\ aval e s l a + aval n s l a <= l x;

inductive exec:
  (!s l a. exec Skip s l a s l a) /\
  (!x e s l a. asafe e s l a ==>
    exec (Assign x e) s l a (UPDATE s x (aval e s l a)) l a) /\
  (!x i e s l a. asafe i s l a /\ asafe e s l a /\ aval i s l a < l x ==>
    exec (Write x i e) s l a s l
      (UPDATE a x (UPDATE (a x) (aval i s l a) (MOD (aval e s l a) 256)))) /\
  (!c d s l a s1 l1 a1 s2 l2 a2. exec c s l a s1 l1 a1 /\ exec d s1 l1 a1 s2 l2 a2 ==>
    exec (Seq c d) s l a s2 l2 a2) /\
  (!b c d s l a s1 l1 a1. bsafe b s l a /\ bval b s l a /\ exec c s l a s1 l1 a1 ==>
    exec (If b c d) s l a s1 l1 a1) /\
  (!b c d s l a s1 l1 a1. bsafe b s l a /\ ~bval b s l a /\ exec d s l a s1 l1 a1 ==>
    exec (If b c d) s l a s1 l1 a1) /\
  (!b inv m c s l a. bsafe b s l a /\ ~bval b s l a ==> exec (While b inv m c) s l a s l a) /\
  (!b inv m c s l a s1 l1 a1 s2 l2 a2. bsafe b s l a /\ bval b s l a /\
    exec c s l a s1 l1 a1 /\ exec (While b inv m c) s1 l1 a1 s2 l2 a2 ==>
    exec (While b inv m c) s l a s2 l2 a2) /\
  (!y x e n c s l a s1 l1 a1. fits e n x s l a /\
    exec c s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a))) s1 l1 a1 ==>
    exec (BorrowMut y x e n c) s l a s1 l1
      (UPDATE a1 x (splice (a x) (aval e s l a) (aval n s l a) (a1 y)))) /\
  (!y x e n c s l a s1 l1 a1. fits e n x s l a /\
    exec c s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a))) s1 l1 a1 ==>
    exec (BorrowShared y x e n c) s l a s1 l1 a1) /\
  (!P s l a. exec (Assert P) s l a s l a);

primrec wp:
  (!Q s l a. wp Skip Q s l a <=> Q s l a) /\
  (!x e Q s l a. wp (Assign x e) Q s l a <=>
    asafe e s l a /\ Q (UPDATE s x (aval e s l a)) l a) /\
  (!x i e Q s l a. wp (Write x i e) Q s l a <=>
    asafe i s l a /\ asafe e s l a /\ aval i s l a < l x /\
    Q s l (UPDATE a x (UPDATE (a x) (aval i s l a) (MOD (aval e s l a) 256)))) /\
  (!c d Q s l a. wp (Seq c d) Q s l a <=> wp c (wp d Q) s l a) /\
  (!b c d Q s l a. wp (If b c d) Q s l a <=>
    bsafe b s l a /\ (if bval b s l a then wp c Q s l a else wp d Q s l a)) /\
  (!b inv m c Q s l a. wp (While b inv m c) Q s l a <=> inv s l a) /\
  (!y x e n c Q s l a. wp (BorrowMut y x e n c) Q s l a <=>
    fits e n x s l a /\
    wp c (\s1 l1 a1. Q s1 l1
        (UPDATE a1 x (splice (a x) (aval e s l a) (aval n s l a) (a1 y))))
      s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a)))) /\
  (!y x e n c Q s l a. wp (BorrowShared y x e n c) Q s l a <=>
    fits e n x s l a /\
    wp c Q s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a)))) /\
  (!P Q s l a. wp (Assert P) Q s l a <=> P s l a /\ (P s l a ==> Q s l a));

primrec vc:
  (!Q. vc Skip Q <=> T) /\
  (!x e Q. vc (Assign x e) Q <=> T) /\
  (!x i e Q. vc (Write x i e) Q <=> T) /\
  (!c d Q. vc (Seq c d) Q <=> vc c (wp d Q) /\ vc d Q) /\
  (!b c d Q. vc (If b c d) Q <=> vc c Q /\ vc d Q) /\
  (!b inv m c Q. vc (While b inv m c) Q <=>
    (!s l a. inv s l a ==> bsafe b s l a) /\
    (!s l a. inv s l a /\ ~bval b s l a ==> Q s l a) /\
    (!s l a. inv s l a /\ bval b s l a ==>
      wp c (\s1 l1 a1. inv s1 l1 a1 /\ m s1 l1 a1 < m s l a) s l a) /\
    (!s l a. vc c (\s1 l1 a1. inv s1 l1 a1 /\ m s1 l1 a1 < m s l a))) /\
  (!y x e n c Q. vc (BorrowMut y x e n c) Q <=>
    (!s l a. vc c (\s1 l1 a1. Q s1 l1
      (UPDATE a1 x (splice (a x) (aval e s l a) (aval n s l a) (a1 y)))))) /\
  (!y x e n c Q. vc (BorrowShared y x e n c) Q <=> vc c Q) /\
  (!P Q. vc (Assert P) Q <=> T);

define verified P c Q = (!s l a. P s l a ==> wp c Q s l a) /\ vc c Q;

define total P c Q =
  !s l a. P s l a ==>
    (?t k d. exec c s l a t k d) /\ (!t k d. exec c s l a t k d ==> Q t k d);

theorem vc_terminates: !c Q. vc c Q ==> !s l a. wp c Q s l a ==> ?t k d. exec c s l a t k d /\ Q t k d
proof
  apply com_induct
  { intro; unfold_at h2 [wp_def]; exists "s" "l" "a"; split { apply exec_rule1 } { assumption } }
  { intro; unfold_at h2 [wp_def]; exists "UPDATE s x0 (aval x1 s l a)" "l" "a"
    split { apply exec_rule2; assumption } { assumption } }
  { intro; unfold_at h2 [wp_def]
    exists "s" "l" "UPDATE a x0 (UPDATE (a x0) (aval x1 s l a) (MOD (aval x2 s l a) 256))"
    split { apply exec_rule3 >> assumption } { assumption } }
  { intro
    unfold_at h3 [vc_def]; unfold_at h4 [wp_def]
    note one h1 "wp x1 Q"; note two h2 "Q"
    obtain "?t k d. exec x0 s l a t k d /\ wp x1 Q t k d" { apply one >> assumption }
    obtain "?u i g. exec x1 t k d u i g /\ Q u i g" { apply two >> assumption }
    exists "u" "i" "g"; split
    { apply exec_rule4 "x0" "x1" "s" "l" "a" "t" "k" "d" >> assumption }
    { assumption } }
  { intro
    unfold_at h3 [vc_def]
    note one h1 "Q"; note two h2 "Q"
    note body h4; unfold_at body [wp_def]
    cases "bval x0 s l a"
    { simp_at h7
      obtain "?t k d. exec x1 s l a t k d /\ Q t k d" { apply one >> assumption }
      exists "t" "k" "d"; split
      { apply exec_rule5 >> assumption } { assumption } }
    { simp_at h7
      obtain "?t k d. exec x2 s l a t k d /\ Q t k d" { apply two >> assumption }
      exists "t" "k" "d"; split
      { apply exec_rule6 >> assumption } { assumption } } }
  { intro
    unfold_at h3 [wp_def]
    have safe "!s l a. x1 s l a ==> bsafe x0 s l a" { unfold_at h2 [vc_def]; assumption }
    have done "!s l a. x1 s l a /\ ~bval x0 s l a ==> Q s l a" { unfold_at h2 [vc_def]; assumption }
    have step "!s l a. x1 s l a /\ bval x0 s l a ==> wp x3 (\s1 l1 a1. x1 s1 l1 a1 /\ x2 s1 l1 a1 < x2 s l a) s l a"
      { unfold_at h2 [vc_def]; assumption }
    have inner "!s l a. vc x3 (\s1 l1 a1. x1 s1 l1 a1 /\ x2 s1 l1 a1 < x2 s l a)"
      { unfold_at h2 [vc_def]; assumption }
    have loop "!n s l a. x2 s l a = n ==> x1 s l a ==> ?t k d. exec (While x0 x1 x2 x3) s l a t k d /\ Q t k d"
      { apply wf_induct
        intro
        note ok safe "s'" "l'" "a'"
        cases "bval x0 s' l' a'"
        { note a1 inner "s'" "l'" "a'"; note b1 step "s'" "l'" "a'"
          note body h1 "\s1 l1 a1. x1 s1 l1 a1 /\ x2 s1 l1 a1 < x2 s' l' a'"
          obtain "?t k d. exec x3 s' l' a' t k d /\ x1 t k d /\ x2 t k d < x2 s' l' a'"
            { apply body; assumption }
          obtain "?u i g. exec (While x0 x1 x2 x3) t k d u i g /\ Q u i g"
            { apply h4 "x2 t k d" { arith } { simp } { assumption } }
          exists "u" "i" "g"; split
          { apply exec_rule8 "x0" "x1" "x2" "x3" "s'" "l'" "a'" "t" "k" "d" >> assumption }
          { assumption } }
        { exists "s'" "l'" "a'"; split
          { apply exec_rule7 >> assumption }
          { apply done >> assumption } } }
    apply loop "x2 s l a" >> simp | assumption }
  { intro
    unfold_at h2 [vc_def]; unfold_at h3 [wp_def]
    note inner h2 "s" "l" "a"
    note body h1 "\s1 l1 a1. Q s1 l1 (UPDATE a1 x1 (splice (a x1) (aval x2 s l a) (aval x3 s l a) (a1 x0)))"
    obtain "?t k d. exec x4 s (UPDATE l x0 (aval x3 s l a)) (UPDATE a x0 (slice (a x1) (aval x2 s l a))) t k d /\ Q t k (UPDATE d x1 (splice (a x1) (aval x2 s l a) (aval x3 s l a) (d x0)))"
      { apply body; assumption }
    exists "t" "k" "UPDATE d x1 (splice (a x1) (aval x2 s l a) (aval x3 s l a) (d x0))"; split
    { apply exec_rule9 >> assumption }
    { assumption } }
  { intro
    unfold_at h2 [vc_def]; unfold_at h3 [wp_def]
    note body h1 "Q"
    obtain "?t k d. exec x4 s (UPDATE l x0 (aval x3 s l a)) (UPDATE a x0 (slice (a x1) (aval x2 s l a))) t k d /\ Q t k d"
      { apply body >> assumption }
    exists "t" "k" "d"; split
    { apply exec_rule10 >> assumption }
    { assumption } }
  { intro; unfold_at h2 [wp_def]; exists "s" "l" "a"; split { apply exec_rule11 } { simp } }
qed

theorem inv_skip: !s l a u k d. exec Skip s l a u k d ==> u = s /\ k = l /\ d = a
proof intro; use exec_cases "Skip" "s" "l" "a" "u" "k" "d"; simp_at h2; simp qed

theorem inv_assign: !x e s l a u k d. exec (Assign x e) s l a u k d ==>
  u = UPDATE s x (aval e s l a) /\ k = l /\ d = a
proof intro; use exec_cases "Assign x e" "s" "l" "a" "u" "k" "d"; simp_at h2; simp qed

theorem inv_write: !x i e s l a u k d. exec (Write x i e) s l a u k d ==>
  u = s /\ k = l /\ d = UPDATE a x (UPDATE (a x) (aval i s l a) (MOD (aval e s l a) 256))
proof intro; use exec_cases "Write x i e" "s" "l" "a" "u" "k" "d"; simp_at h2; simp qed

theorem inv_seq: !c d s l a u k g. exec (Seq c d) s l a u k g ==>
  ?s1 l1 a1. exec c s l a s1 l1 a1 /\ exec d s1 l1 a1 u k g
proof
  intro; use exec_cases "Seq c d" "s" "l" "a" "u" "k" "g"; simp_at h2
  exists "x" "x'" "x''"; simp
qed

theorem inv_if: !b c d s l a u k g. exec (If b c d) s l a u k g ==>
  (if bval b s l a then exec c s l a u k g else exec d s l a u k g)
proof
  intro; use exec_cases "If b c d" "s" "l" "a" "u" "k" "g"; simp_at h2
  cases h2 >> simp
qed

theorem inv_while: !b inv m c s l a u k g. exec (While b inv m c) s l a u k g ==>
  (~bval b s l a /\ u = s /\ k = l /\ g = a) \/
  (bval b s l a /\ ?s1 l1 a1. exec c s l a s1 l1 a1 /\ exec (While b inv m c) s1 l1 a1 u k g)
proof
  intro; use exec_cases "While b inv m c" "s" "l" "a" "u" "k" "g"; simp_at h2
  cases h2
  { left; simp }
  { right; split { simp } { exists "x" "x'" "x''"; simp } }
qed

theorem inv_borrow_mut: !y x e n c s l a u k g. exec (BorrowMut y x e n c) s l a u k g ==>
  ?a1. exec c s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a))) u k a1 /\
    g = UPDATE a1 x (splice (a x) (aval e s l a) (aval n s l a) (a1 y))
proof
  intro; use exec_cases "BorrowMut y x e n c" "s" "l" "a" "u" "k" "g"; simp_at h2
  exists "x''"; simp
qed

theorem inv_borrow_shared: !y x e n c s l a u k g. exec (BorrowShared y x e n c) s l a u k g ==>
  exec c s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a))) u k g
proof
  intro; use exec_cases "BorrowShared y x e n c" "s" "l" "a" "u" "k" "g"; simp_at h2
  simp
qed

theorem inv_assert: !P s l a u k d. exec (Assert P) s l a u k d ==> u = s /\ k = l /\ d = a
proof intro; use exec_cases "Assert P" "s" "l" "a" "u" "k" "d"; simp_at h2; simp qed

theorem deterministic: !c s l a t k d. exec c s l a t k d ==>
  !u i g. exec c s l a u i g ==> u = t /\ i = k /\ g = d
proof
  apply exec_induct
  { intro; use inv_skip "s" "l" "a" "u" "i" "g"; simp }
  { intro; use inv_assign "x" "e" "s" "l" "a" "u" "i" "g"; simp }
  { intro; use inv_write "x" "i" "e" "s" "l" "a" "u" "i'" "g"; simp }
  { intro
    use inv_seq "c" "d" "s" "l" "a" "u" "i" "g"
    use h1 "s1'" "l1'" "a1'"
    have e "exec d s1 l1 a1 u i g" { have f "exec d s1' l1' a1' u i g" { assumption }; unfold_at f [h6, h7, h8]; assumption }
    apply h2; assumption }
  { intro; note j inv_if "b" "c" "d" "s" "l" "a" "u" "i" "g"; simp_at j; apply h3; assumption }
  { intro; note j inv_if "b" "c" "d" "s" "l" "a" "u" "i" "g"; simp_at j; apply h3; assumption }
  { intro; note j inv_while "b" "inv" "m" "c" "s" "l" "a" "u" "i" "g"; simp_at j; simp }
  { intro; note j inv_while "b" "inv" "m" "c" "s" "l" "a" "u" "i" "g"; simp_at j
    note same h3 "s1'" "l1'" "a1'"
    unfold_at h7 [same]; apply h4; assumption }
  { intro; use inv_borrow_mut "y" "x" "e" "n" "c" "s" "l" "a" "u" "i" "g"
    note same h2 "u" "i" "a1'"
    simp }
  { intro; use inv_borrow_shared "y" "x" "e" "n" "c" "s" "l" "a" "u" "i" "g"; apply h2; assumption }
  { intro; use inv_assert "P" "s" "l" "a" "u" "i" "g"; simp }
qed

theorem soundness: !P c Q. verified P c Q ==> total P c Q
proof
  intro; unfold [total_def]; unfold_at h1 [verified_def]; intro
  use h1 "s" "l" "a"
  note run vc_terminates "c" "Q"
  obtain "?t k d. exec c s l a t k d /\ Q t k d" { apply run; assumption }
  split
  { exists "t" "k" "d"; assumption }
  { intro; note same deterministic "c" "s" "l" "a" "t" "k" "d"
    note e same "t'" "k'" "d'"
    rewrite [e]; assumption }
qed
