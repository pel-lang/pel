define spentx a B (f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (u:mach) = ?k. a + k = B /\ took k f R W s u;

theorem reach_from_x: !f R W s t a. took a f R W s t ==> !(P:mach -> bool) c B.
  (?u. spentx (c + a) B f R W t u /\ P u) ==> ?u. spentx c B f R W s u /\ P u
proof
  intro
  have sp "spentx (c + a) B f R W t u" { assumption }
  unfold_at sp [spentx_def, took_def]
  have a1 "took a f R W s t" { assumption }
  unfold_at a1 [took_def]
  exists "u"; split
  { unfold [spentx_def, took_def]; exists "a + k"; split { arith } { apply reaches_in_trans "f" "R" "W" "s" "t" "a" >> assumption } }
  { assumption }
qed

theorem reach_here_x: !f R W s (P:mach -> bool) c B. c = B ==> P s ==> ?u. spentx c B f R W s u /\ P u
proof
  intro; exists "s"; split
  { unfold [spentx_def, took_def]; exists "0"; split { arith } { apply reaches_in_rule1 } }
  { assumption }
qed

theorem spentx_run: !f R W s (P:mach -> bool) B. (?u. spentx 0 B f R W s u /\ P u) ==> ?u. reaches_in f R W s u B /\ P u
proof
  intro
  have sp "spentx 0 B f R W s u" { assumption }
  unfold_at sp [spentx_def, took_def]
  have e "B = k" { arith }
  exists "u"; split { rewrite [e]; assumption } { assumption }
qed

theorem reaches_in_inv: !f R W s t k. reaches_in f R W s t k ==>
  (k = 0 /\ t = s) \/ (?j. k = j + 1 /\ reaches_in f R W (step s f R W) t j)
proof
  apply reaches_in_induct
  { intro; left; simp }
  { intro; right; exists "k"; split { simp }
    { cases h1
      { rewrite [h1, h2]; apply reaches_in_rule1 }
      { rewrite [h1]; apply reaches_in_rule2; assumption } } }
qed

theorem reaches_in_same: !f R W s t k. reaches_in f R W s t k ==> !u. reaches_in f R W s u k ==> u = t
proof
  apply reaches_in_induct
  { intro
    have i "(0 = 0 /\ u = s) \/ (?j. 0 = j + 1 /\ reaches_in f R W (step s f R W) u j)" { apply reaches_in_inv; assumption }
    cases i { assumption } { arith } }
  { intro
    have i "(k + 1 = 0 /\ u = s) \/ (?j. k + 1 = j + 1 /\ reaches_in f R W (step s f R W) u j)" { apply reaches_in_inv; assumption }
    cases i { arith }
    { have e "k = j" { arith }
      apply h1; rewrite [e]; assumption } }
qed

inductive oreach:
  (!(f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (o:seq). oreach f R W s o s o 0) /\
  (!f R W s o t x k. oreach f R W (step s f R W) (lk (f (mpc s)) (regs s) (mpc s) o) t x k ==> oreach f R W s o t x (k + 1));

theorem oreach_run: !f R W s o t x k. oreach f R W s o t x k ==> reaches_in f R W s t k
proof
  apply oreach_induct
  { intro; apply reaches_in_rule1 }
  { intro; apply reaches_in_rule2; assumption }
qed

theorem oreach_ends: !f R W s o t x k. oreach f R W s o t x k ==> ends (oarm f R W) (\y:seq. T) k (\u y. u = t /\ y = x) s o
proof
  apply oreach_induct
  { intro; apply ends_rule1; simp }
  { intro; apply ends_rule2; conjs >> {
      { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) o"; simp }
    | { intro; unfold_at h2 [oarm_def]; rewrite [h2, h3]; assumption }
    | simp } }
qed

theorem oreach_join: !f R W s o t x k u. oreach f R W s o t x k ==> reaches_in f R W s u k ==> t = u
proof
  intro
  have a "reaches_in f R W s t k" { apply oreach_run "f" "R" "W" "s" "o" "t" "x" "k"; assumption }
  apply reaches_in_same "f" "R" "W" "s" "u" "k" >> assumption
qed

define owk (f:num -> instr) (R:num -> bool) (W:num -> bool) (a0:num) (a2:num) (a30:num) (a9:num) (p:num) (L:seq -> seq) (k:num) =
  !(r:num -> num) z c h nf vf o. r 0 = a0 /\ r 2 = a2 /\ r 30 = a30 /\ r 9 = a9 ==> ?t. oreach f R W (Mach r z c p h nf vf) o t (L o) k;

theorem ostep: !f R W r z c p h nf vf o t x k r1 z1 c1 p1 m1 nf1 vf1.
  go (f p) R W r z c p h nf vf = Mach r1 z1 c1 p1 m1 nf1 vf1 ==>
  oreach f R W (Mach r1 z1 c1 p1 m1 nf1 vf1) (lk (f p) r p o) t x k ==> oreach f R W (Mach r z c p h nf vf) o t x (k + 1)
proof
  intro
  have g "go (f p) R W r z c p h nf vf = Mach r1 z1 c1 p1 m1 nf1 vf1" { assumption }
  apply oreach_rule2; simp [step_def, mpc_def, regs_def, g]; assumption
qed

theorem ostep_to: !f R W r z c p h nf vf o t x k k2 r1 z1 c1 p1 m1 nf1 vf1.
  go (f p) R W r z c p h nf vf = Mach r1 z1 c1 p1 m1 nf1 vf1 ==> k + 1 = k2 ==>
  oreach f R W (Mach r1 z1 c1 p1 m1 nf1 vf1) (lk (f p) r p o) t x k ==> oreach f R W (Mach r z c p h nf vf) o t x k2
proof
  intro
  have kk "k2 = k + 1" { arith }
  rewrite [kk]
  apply ostep "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "t" "x" "k" "r1" "z1" "c1" "p1" "m1" "nf1" "vf1" >> assumption
qed

theorem ostep_keep: !f R W a0 a2 a30 a9 p L L1 k k2 p1.
  (!r z c h nf vf. mpc (go (f p) R W r z c p h nf vf) = p1 /\ regs (go (f p) R W r z c p h nf vf) 0 = r 0 /\
    regs (go (f p) R W r z c p h nf vf) 2 = r 2 /\ regs (go (f p) R W r z c p h nf vf) 9 = r 9 /\
    regs (go (f p) R W r z c p h nf vf) 30 = r 30) ==>
  (!r o. lk (f p) r p o = SCons p o) ==> k + 1 = k2 ==> (!o. L o = L1 (SCons p o)) ==>
  owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have w "owk f R W a0 a2 a30 a9 p1 L1 k" { assumption }
  unfold_at w [owk_def]
  have ww "!(r:num -> num) z c h nf vf o. r 0 = a0 /\ r 2 = a2 /\ r 30 = a30 /\ r 9 = a9 ==> ?t. oreach f R W (Mach r z c p1 h nf vf) o t (L1 o) k" { assumption }
  have g "!r z c h nf vf. mpc (go (f p) R W r z c p h nf vf) = p1 /\ regs (go (f p) R W r z c p h nf vf) 0 = r 0 /\ regs (go (f p) R W r z c p h nf vf) 2 = r 2 /\ regs (go (f p) R W r z c p h nf vf) 9 = r 9 /\ regs (go (f p) R W r z c p h nf vf) 30 = r 30" { assumption }
  have lkk "!r o. lk (f p) r p o = SCons p o" { assumption }
  have tt "!o. L o = L1 (SCons p o)" { assumption }
  have kk "k2 = k + 1" { arith }
  unfold [owk_def]; intro
  use mach_cases "go (f p) R W r z c p h nf vf"
  have ge "go (f p) R W r z c p h nf vf = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have gi "mpc (go (f p) R W r z c p h nf vf) = p1 /\ regs (go (f p) R W r z c p h nf vf) 0 = r 0 /\ regs (go (f p) R W r z c p h nf vf) 2 = r 2 /\ regs (go (f p) R W r z c p h nf vf) 9 = r 9 /\ regs (go (f p) R W r z c p h nf vf) 30 = r 30" { apply g }
  simp_at gi [ge, mpc_def, regs_def]
  have e3 "x3 = p1" { assumption }
  obtain "?t. oreach f R W (Mach x0 x1 x2 p1 x4 x5 x6) (SCons p o) t (L1 (SCons p o)) k" { apply ww; conjs >> assumption }
  exists "t"; rewrite [kk, tt]
  apply ostep "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "t" "L1 (SCons p o)" "k" "x0" "x1" "x2" "p1" "x4" "x5" "x6"
  { rewrite [ge, e3] }
  { rewrite [lkk]; assumption }
qed

theorem owk_vfmovd: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n. f p = Vector (Vfmovd d n) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vfmovd d n)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_vext: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n m j. f p = Vector (Vext d n m j) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vext d n m j)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_vadd4: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n m. f p = Vector (Vadd4 d n m) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vadd4 d n m)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_veor: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n m. f p = Vector (Veor d n m) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Veor d n m)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_vshl4: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n j. f p = Vector (Vshl4 d n j) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vshl4 d n j)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_vsri4: !f R W a0 a2 a30 a9 p L L1 k k2 p1 d n j. f p = Vector (Vsri4 d n j) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vsri4 d n j)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, setv_low, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_vfmovx10: !f R W a0 a2 a30 a9 p L L1 k k2 p1 n. f p = Vector (Vfmovx 10 n) ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Vector (Vfmovx 10 n)" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  apply ostep_keep "f" "R" "W" "a0" "a2" "a30" "a9" "p" "L" "L1" "k" "k2" "p1" >> { assumption
    | { intro; simp [fp, go_def, vgo_def, mpc_def, regs_def, UPDATE_def, wp] }
    | { intro; simp [fp, lk_def, la_def, vla_def] } }
qed

theorem owk_movz9: !f R W a0 a2 a30 a9 p L L1 k k2 p1 n. f p = Movz 9 n ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  (!o. L o = L1 (SCons p o)) ==> owk f R W a0 a2 a30 n p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Movz 9 n" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  have w "owk f R W a0 a2 a30 n p1 L1 k" { assumption }
  unfold_at w [owk_def]
  have ww "!(r:num -> num) z c h nf vf o. r 0 = a0 /\ r 2 = a2 /\ r 30 = a30 /\ r 9 = n ==> ?t. oreach f R W (Mach r z c p1 h nf vf) o t (L1 o) k" { assumption }
  have tt "!o. L o = L1 (SCons p o)" { assumption }
  have kk "k2 = k + 1" { arith }
  unfold [owk_def]; intro
  have r0 "r 0 = a0" { assumption }
  have r2 "r 2 = a2" { assumption }
  have r9 "r 9 = a9" { assumption }
  have r30 "r 30 = a30" { assumption }
  obtain "?t. oreach f R W (Mach (UPDATE r 9 n) z c p1 (h) nf vf) (SCons p o) t (L1 (SCons p o)) k"
    { apply ww; conjs >> { assumption | { simp [UPDATE_def]; assumption } | { simp [UPDATE_def] } } }
  exists "t"; rewrite [kk, tt]
  apply ostep "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "t" "L1 (SCons p o)" "k" "UPDATE r 9 n" "z" "c" "p1" "h" "nf" "vf"
  { simp [fp, go_def, wp] }
  { simp [fp, lk_def, la_def]; assumption }
qed

theorem owk_ldrq: !f R W a0 a2 a30 a9 p L L1 k k2 p1. f p = Ldrq 10 0 9 ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  a0 + 8 * a9 + 8 < WORD ==> (!j. j < 8 ==> R (a0 + 8 * a9 + j)) ==>
  (!o. L o = L1 (SCons p (SCons (a0 + 8 * a9) o))) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Ldrq 10 0 9" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  have w "owk f R W a0 a2 a30 a9 p1 L1 k" { assumption }
  unfold_at w [owk_def]
  have ww "!(r:num -> num) z c h nf vf o. r 0 = a0 /\ r 2 = a2 /\ r 30 = a30 /\ r 9 = a9 ==> ?t. oreach f R W (Mach r z c p1 h nf vf) o t (L1 o) k" { assumption }
  have c1 "a0 + 8 * a9 + 8 < WORD" { assumption }
  have c2 "!j. j < 8 ==> R (a0 + 8 * a9 + j)" { assumption }
  have tt "!o. L o = L1 (SCons p (SCons (a0 + 8 * a9) o))" { assumption }
  have kk "k2 = k + 1" { arith }
  unfold [owk_def]; intro
  have r0 "r 0 = a0" { assumption }
  have r2 "r 2 = a2" { assumption }
  have r9 "r 9 = a9" { assumption }
  have r30 "r 30 = a30" { assumption }
  obtain "?t. oreach f R W (Mach (UPDATE r 10 (load 8 h (a0 + 8 * a9))) z c p1 (h) nf vf) (SCons p (SCons (a0 + 8 * a9) o)) t (L1 (SCons p (SCons (a0 + 8 * a9) o))) k"
    { apply ww; conjs >> { assumption | { simp [UPDATE_def]; assumption } | { simp [UPDATE_def] } } }
  exists "t"; rewrite [kk, tt]
  apply ostep "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "t" "L1 (SCons p (SCons (a0 + 8 * a9) o))" "k" "UPDATE r 10 (load 8 h (a0 + 8 * a9))" "z" "c" "p1" "h" "nf" "vf"
  { simp [fp, go_def, wp, r0, r9, c1, c2] }
  { simp [fp, lk_def, la_def, r0, r9, c1, c2]; assumption }
qed

theorem owk_strq: !f R W a0 a2 a30 a9 p L L1 k k2 p1. f p = Strq 10 2 9 ==> p + 4 = p1 ==> p1 < WORD ==> k + 1 = k2 ==>
  a2 + 8 * a9 + 8 < WORD ==> (!j. j < 8 ==> W (a2 + 8 * a9 + j)) ==>
  (!o. L o = L1 (SCons p (SCons (a2 + 8 * a9) o))) ==> owk f R W a0 a2 a30 a9 p1 L1 k ==> owk f R W a0 a2 a30 a9 p L k2
proof
  intro
  have fp "f p = Strq 10 2 9" { assumption }
  have wp "WADD p 4 = p1" { apply wadd_small >> assumption }
  have w "owk f R W a0 a2 a30 a9 p1 L1 k" { assumption }
  unfold_at w [owk_def]
  have ww "!(r:num -> num) z c h nf vf o. r 0 = a0 /\ r 2 = a2 /\ r 30 = a30 /\ r 9 = a9 ==> ?t. oreach f R W (Mach r z c p1 h nf vf) o t (L1 o) k" { assumption }
  have c1 "a2 + 8 * a9 + 8 < WORD" { assumption }
  have c2 "!j. j < 8 ==> W (a2 + 8 * a9 + j)" { assumption }
  have tt "!o. L o = L1 (SCons p (SCons (a2 + 8 * a9) o))" { assumption }
  have kk "k2 = k + 1" { arith }
  unfold [owk_def]; intro
  have r0 "r 0 = a0" { assumption }
  have r2 "r 2 = a2" { assumption }
  have r9 "r 9 = a9" { assumption }
  have r30 "r 30 = a30" { assumption }
  obtain "?t. oreach f R W (Mach (r) z c p1 (store 8 h (a2 + 8 * a9) (r 10)) nf vf) (SCons p (SCons (a2 + 8 * a9) o)) t (L1 (SCons p (SCons (a2 + 8 * a9) o))) k"
    { apply ww; conjs >> { assumption | { simp [UPDATE_def]; assumption } | { simp [UPDATE_def] } } }
  exists "t"; rewrite [kk, tt]
  apply ostep "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "t" "L1 (SCons p (SCons (a2 + 8 * a9) o))" "k" "r" "z" "c" "p1" "store 8 h (a2 + 8 * a9) (r 10)" "nf" "vf"
  { simp [fp, go_def, wp, r2, r9, c1, c2] }
  { simp [fp, lk_def, la_def, r2, r9, c1, c2]; assumption }
qed

theorem owk_ret: !f R W a0 a2 a30 a9 p L. f p = Ret ==> (!o. L o = SCons p (SCons a30 o)) ==> owk f R W a0 a2 a30 a9 p L 1
proof
  intro
  have fp "f p = Ret" { assumption }
  have tt "!o. L o = SCons p (SCons a30 o)" { assumption }
  unfold [owk_def]; intro
  have r30 "r 30 = a30" { assumption }
  exists "Mach r z c (r 30) h nf vf"
  rewrite [tt]
  apply ostep_to "f" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "o" "Mach r z c (r 30) h nf vf" "SCons p (SCons a30 o)" "0" "1" "r" "z" "c" "r 30" "h" "nf" "vf"
  { simp [fp, go_def] }
  { arith }
  { simp [fp, lk_def, la_def, r30]; apply oreach_rule1 }
qed

define meets_o (L:(num -> num) -> seq -> seq) (f:num -> instr) q n (M:(num -> num) -> num -> bool) Z =
  !R W r z c h (Q:num -> (num -> num) -> bool) nf vf o.
    fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==>
    ?j k z1 c1 h1 nf1 vf1. oreach f R W (Mach r z c q h nf vf) o (Mach k z1 c1 (r 30) h1 nf1 vf1) (L r o) j /\ Q (k 0) h1 /\
      abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p);

theorem meets_o_any: !L f q n M Z. meets_o L f q n M Z ==> meets2_any (oarm f) arm_std n M obs_any (obs_z Z L) q
proof
  intro; have m "meets_o L f q n M Z" { assumption }; unfold_at m [meets_o_def]
  have mm "!R W r z c h (Q:num -> (num -> num) -> bool) nf vf o. fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==> ?j k z1 c1 h1 nf1 vf1. oreach f R W (Mach r z c q h nf vf) o (Mach k z1 c1 (r 30) h1 nf1 vf1) (L r o) j /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p)" { assumption }
  unfold [meets2_any_def, arm_std_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s = q" { assumption }; have b "mpc s = x3" { rewrite [se, mpc_def] }; arith }
  have fn "fine x0 x4" { have a "fine (regs s) (memory s)" { assumption }; simp_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s) n" { assumption }; simp_at a [se, regs_def]; assumption }
  have zz "Z (safe R x0 n) (safe W x0 n) x0 x4 (\v m1. (Q:num -> (num -> num) -> seq -> bool) v m1 (L x0 t))"
    { have a "obs_z Z L (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t (Q:num -> (num -> num) -> seq -> bool)" { assumption }
      unfold_at a [obs_z_def, se, regs_def, memory_def]
      have e1 "safe R x0 n = (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      have e2 "safe W x0 n = (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      rewrite [e1, e2]; assumption }
  obtain "?j k z1 c1 m1 nf1 vf1. oreach f R W (Mach x0 x1 x2 q x4 x5 x6) t (Mach k z1 c1 (x0 30) m1 nf1 vf1) (L x0 t) j /\ (Q:num -> (num -> num) -> seq -> bool) (k 0) m1 (L x0 t) /\ abi k x0 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p)"
    { use mm "R" "W" "x0" "x1" "x2" "x4" "\v m1. (Q:num -> (num -> num) -> seq -> bool) v m1 (L x0 t)" "x5" "x6" "t"; exists "j" "k" "z1" "c1" "h1" "nf1" "vf1"; conjs >> assumption }
  have qq "(Q:num -> (num -> num) -> seq -> bool) (k 0) m1 (L x0 t)" { assumption }
  have ab "abi k x0" { assumption }
  have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p" { assumption }
  have lf "ends (oarm f R W) (\y:seq. T) j (\u y. u = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ y = L x0 t) (Mach x0 x1 x2 q x4 x5 x6) t"
    { apply oreach_ends; assumption }
  rewrite [se, regs_def, memory_def, pq]
  exists "j"
  { apply ends_weak "oarm f R W" "\y:seq. T" "obs_any x0 x4 t" "\u y. u = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ y = L x0 t" >> { assumption | { intro; unfold [obs_any_def] } | { intro; simp [mpc_def, regs_def, memory_def]; conjs >> { assumption | { intro; apply fr >> assumption } } } | { intro; simp [mpc_def, regs_def, memory_def] } } }
qed

theorem meets_o_meets2: !L f q n M Z. meets_o L f q n M Z ==> meets2 (oarm f) arm_std n M obs_any (obs_z Z L) q
proof intro; apply any_meets2; apply meets_o_any; assumption qed

theorem at_run_in: !f R W s B v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool). reaches_in f R W s v B /\ at v G ==> ?k z1 c1 p1 h1 nf1 vf1. reaches_in f R W s (Mach k z1 c1 p1 h1 nf1 vf1) B /\ G k z1 c1 p1 h1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have g "!v. reaches_in f R W s v B /\ at v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?k z1 c1 p1 h1 nf1 vf1. reaches_in f R W s (Mach k z1 c1 p1 h1 nf1 vf1) B /\ G k z1 c1 p1 h1"
    { apply mach_induct; simp [at_def]; intro; exists "x0" "x1" "x2" "x3" "x4" "x5" "x6"; split >> assumption }
  apply g
qed
