primrec vla:
  (!w t n m (r:num -> num) o. vla (Vldr w t n m) r o = SCons (r n) (SCons (r m) o)) /\
  (!d n m (r:num -> num) o. vla (Vceq d n m) r o = o) /\
  (!d n m (r:num -> num) o. vla (Vmin d n m) r o = o) /\
  (!d n (r:num -> num) o. vla (Vminv d n) r o = o) /\
  (!d n (r:num -> num) o. vla (Vmov d n) r o = o) /\
  (!d n m (r:num -> num) o. vla (Vfadd d n m) r o = SCons (dget r n) (SCons (dget r m) o)) /\
  (!d n m (r:num -> num) o. vla (Vfmul d n m) r o = SCons (dget r n) (SCons (dget r m) o)) /\
  (!d n (r:num -> num) o. vla (Vfmovd d n) r o = o) /\
  (!d n (r:num -> num) o. vla (Vfmovx d n) r o = o) /\
  (!d n m (r:num -> num) o. vla (Vadd4 d n m) r o = o) /\
  (!d n m (r:num -> num) o. vla (Veor d n m) r o = o) /\
  (!d n k (r:num -> num) o. vla (Vshl4 d n k) r o = o) /\
  (!d n k (r:num -> num) o. vla (Vsri4 d n k) r o = o) /\
  (!d n m k (r:num -> num) o. vla (Vext d n m k) r o = o) /\
  (!d n (r:num -> num) o. vla (Vinsh d n) r o = o) /\
  (!d n (r:num -> num) o. vla (Vmovh d n) r o = o) /\
  (!d n m (r:num -> num) o. vla (Vand d n m) r o = o) /\
  (!d n m (r:num -> num) o. vla (Vhi d n m) r o = o) /\
  (!d n (r:num -> num) o. vla (Vshrn d n) r o = o);

primrec ala:
  (!a b c d e (r:num -> num) (p:num) o. ala (Movw a b c d e) r p o = o) /\
  (!a b c d e g (r:num -> num) (p:num) o. ala (AddI a b c d e g) r p o = o) /\
  (!a b c d e g h (r:num -> num) (p:num) o. ala (LogI a b c d e g h) r p o = o) /\
  (!a b c d e g (r:num -> num) (p:num) o. ala (Bfm a b c d e g) r p o = o) /\
  (!a b c d e (r:num -> num) (p:num) o. ala (Extr a b c d e) r p o = o) /\
  (!a b c (r:num -> num) (p:num) o. ala (Pcrel a b c) r p o = o) /\
  (!a b c d e g h i (r:num -> num) (p:num) o. ala (LogR a b c d e g h i) r p o = o) /\
  (!a b c d e g h i (r:num -> num) (p:num) o. ala (AddR a b c d e g h i) r p o = o) /\
  (!a b c d e g h i (r:num -> num) (p:num) o. ala (AddX a b c d e g h i) r p o = o) /\
  (!a b c d e g (r:num -> num) (p:num) o. ala (Adc a b c d e g) r p o = o) /\
  (!a b c d e g h (r:num -> num) (p:num) o. ala (Ccmp a b c d e g h) r p o = o) /\
  (!a b c d e g h (r:num -> num) (p:num) o. ala (Csel a b c d e g h) r p o = o) /\
  (!a b c d (r:num -> num) (p:num) o. ala (Dp1 a b c d) r p o = o) /\
  (!sf opc d n m (r:num -> num) (p:num) o. ala (Dp2 sf opc d n m) r p o = SCons (r n) (SCons (r m) o)) /\
  (!a b c d e g h (r:num -> num) (p:num) o. ala (Dp3 a b c d e g h) r p o = o) /\
  (!a b (r:num -> num) (p:num) o. ala (Bcond a b) r p o = o) /\
  (!a (r:num -> num) (p:num) o. ala (Bl a) r p o = o) /\
  (!a n (r:num -> num) (p:num) o. ala (Breg a n) r p o = SCons (r n) o) /\
  (!a b c d (r:num -> num) (p:num) o. ala (Cbr a b c d) r p o = o) /\
  (!a b c d (r:num -> num) (p:num) o. ala (Tbr a b c d) r p o = o) /\
  (!sz kd t n am off (r:num -> num) (p:num) o. ala (Ldst sz kd t n am off) r p o = SCons (r n) o) /\
  (!sz kd t n m opt sh (r:num -> num) (p:num) o. ala (Ldsr sz kd t n m opt sh) r p o = SCons (r n) (SCons (r m) o)) /\
  (!sz kd t off (r:num -> num) (p:num) o. ala (Ldlit sz kd t off) r p o = o) /\
  (!opc l t u n am off (r:num -> num) (p:num) o. ala (Ldp opc l t u n am off) r p o = SCons (r n) o);

primrec wla:
  (!u o e d n m (r:num -> num) o1. wla (Wthree u o e d n m) r o1 = o1) /\
  (!u e d n m (r:num -> num) o1. wla (Wlogic u e d n m) r o1 = o1) /\
  (!q u o e d n m (r:num -> num) o1. wla (Wlong q u o e d n m) r o1 = o1) /\
  (!u o l g d n m (r:num -> num) o1. wla (Wpart u o l g d n m) r o1 = o1) /\
  (!q u o l g d n m (r:num -> num) o1. wla (Wpartl q u o l g d n m) r o1 = o1) /\
  (!d n (r:num -> num) o1. wla (Wnot d n) r o1 = o1) /\
  (!d n (r:num -> num) o1. wla (Wcnt d n) r o1 = o1) /\
  (!u o e d n (r:num -> num) o1. wla (Wrev u o e d n) r o1 = o1) /\
  (!u e d n (r:num -> num) o1. wla (Wsign u e d n) r o1 = o1) /\
  (!u o e d n (r:num -> num) o1. wla (Wpairs u o e d n) r o1 = o1) /\
  (!q e d n (r:num -> num) o1. wla (Wcut q e d n) r o1 = o1) /\
  (!u e d n (r:num -> num) o1. wla (Wsum u e d n) r o1 = o1) /\
  (!e d n (r:num -> num) o1. wla (Wadds e d n) r o1 = o1) /\
  (!u o e d n (r:num -> num) o1. wla (Wmost u o e d n) r o1 = o1) /\
  (!o e d n m (r:num -> num) o1. wla (Wmix o e d n m) r o1 = o1) /\
  (!d n m (r:num -> num) o1. wla (Wtable d n m) r o1 = o1) /\
  (!u o v d n (r:num -> num) o1. wla (Wshift u o v d n) r o1 = o1) /\
  (!q o v d n (r:num -> num) o1. wla (Wtake q o v d n) r o1 = o1) /\
  (!q u v d n (r:num -> num) o1. wla (Wgrow q u v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wcopy v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wdup v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wput v d n) r o1 = o1) /\
  (!q v d n (r:num -> num) o1. wla (Wget q v d n) r o1 = o1) /\
  (!o d n m (r:num -> num) o1. wla (Wtwo o d n m) r o1 = SCons (dget r n) (SCons (dget r m) o1)) /\
  (!o d n (r:num -> num) o1. wla (Wone o d n) r o1 = SCons (dget r n) o1) /\
  (!l o d n m a (r:num -> num) o1. wla (Wfuse l o d n m a) r o1 = SCons (dget r n) (SCons (dget r m) (SCons (dget r a) o1))) /\
  (!n m (r:num -> num) o1. wla (Wtest n m) r o1 = SCons (dget r n) (SCons (dget r m) o1)) /\
  (!u d n (r:num -> num) o1. wla (Wreal u d n) r o1 = SCons (r n) o1) /\
  (!u d n (r:num -> num) o1. wla (Wwhole u d n) r o1 = SCons (dget r n) o1) /\
  (!l t n i (r:num -> num) o1. wla (Wq l t n i) r o1 = SCons (r n) o1) /\
  (!s l t n i (r:num -> num) o1. wla (Ws s l t n i) r o1 = SCons (r n) o1) /\
  (!l t n i (r:num -> num) o1. wla (Wqnear l t n i) r o1 = SCons (r n) o1) /\
  (!s l t n i (r:num -> num) o1. wla (Wsnear s l t n i) r o1 = SCons (r n) o1) /\
  (!l t n m o (r:num -> num) o1. wla (Wqfar l t n m o) r o1 = SCons (r n) (SCons (r m) o1)) /\
  (!s l t n m o (r:num -> num) o1. wla (Wsfar s l t n m o) r o1 = SCons (r n) (SCons (r m) o1)) /\
  (!s l t u n i (r:num -> num) o1. wla (Wtwin s l t u n i) r o1 = SCons (r n) o1) /\
  (!l o e t n (r:num -> num) o1. wla (Wmany l o e t n) r o1 = SCons (r n) o1);

primrec la:
  (!d k (r:num -> num) (p:num) o. la (Movz d k) r p o = o) /\
  (!d n (r:num -> num) (p:num) o. la (Mov d n) r p o = o) /\
  (!d n m (r:num -> num) (p:num) o. la (Add d n m) r p o = o) /\
  (!d n (r:num -> num) (p:num) o. la (Lsr8 d n) r p o = o) /\
  (!n m (r:num -> num) (p:num) o. la (Cmp n m) r p o = o) /\
  (!d (r:num -> num) (p:num) o. la (CsetEq d) r p o = o) /\
  (!d (r:num -> num) (p:num) o. la (CsetLo d) r p o = o) /\
  (!t n m (r:num -> num) (p:num) o. la (Ldrb t n m) r p o = SCons (WADD (r n) (r m)) o) /\
  (!t n m (r:num -> num) (p:num) o. la (Strb t n m) r p o = SCons (WADD (r n) (r m)) o) /\
  (!n k (r:num -> num) (p:num) o. la (Cbz n k) r p o = o) /\
  (!k (r:num -> num) (p:num) o. la (Branch k) r p o = o) /\
  (!(r:num -> num) (p:num) o. la Ret r p o = SCons (r 30) o) /\
  (!(r:num -> num) (p:num) o. la Undefined r p o = o) /\
  (!d n k (r:num -> num) (p:num) o. la (Addi d n k) r p o = o) /\
  (!d n k (r:num -> num) (p:num) o. la (Subi d n k) r p o = o) /\
  (!k (r:num -> num) (p:num) o. la (Bne k) r p o = o) /\
  (!k (r:num -> num) (p:num) o. la (Blo k) r p o = o) /\
  (!v (r:num -> num) (p:num) o. la (Vector v) r p o = vla v r o) /\
  (!d n m (r:num -> num) (p:num) o. la (Mul d n m) r p o = o) /\
  (!k (r:num -> num) (p:num) o. la (Subsp k) r p o = o) /\
  (!k (r:num -> num) (p:num) o. la (Addsp k) r p o = o) /\
  (!t i (r:num -> num) (p:num) o. la (Strx t i) r p o = SCons (r 31 + i) o) /\
  (!t i (r:num -> num) (p:num) o. la (Ldrx t i) r p o = SCons (r 31 + i) o) /\
  (!d k (r:num -> num) (p:num) o. la (Adr d k) r p o = o) /\
  (!n (r:num -> num) (p:num) o. la (Blr n) r p o = SCons (r n) o) /\
  (!d n m (r:num -> num) (p:num) o. la (Sub d n m) r p o = o) /\
  (!d n m (r:num -> num) (p:num) o. la (Udiv d n m) r p o = SCons (r n) (SCons (r m) o)) /\
  (!d n m (r:num -> num) (p:num) o. la (Andx d n m) r p o = o) /\
  (!d n m (r:num -> num) (p:num) o. la (Orr d n m) r p o = o) /\
  (!d n m (r:num -> num) (p:num) o. la (Eor d n m) r p o = o) /\
  (!d k (r:num -> num) (p:num) o. la (Spadd d k) r p o = o) /\
  (!t n m (r:num -> num) (p:num) o. la (Ldrq t n m) r p o = SCons (r n + 8 * r m) o) /\
  (!t n m (r:num -> num) (p:num) o. la (Strq t n m) r p o = SCons (r n + 8 * r m) o) /\
  (!k (r:num -> num) (p:num) o. la (Bhs k) r p o = o) /\
  (!x (r:num -> num) (p:num) o. la (Ext x) r p o = ala x r p o) /\
  (!x (r:num -> num) (p:num) o. la (Wide x) r p o = wla x r o);

define lk (i:instr) (r:num -> num) (p:num) (o:seq) = SCons p (la i r p o);

define oarm (f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (o:seq) (s1:mach) (o1:seq) =
  (s1 = step s f R W /\ o1 = lk (f (mpc s)) (regs s) (mpc s) o);

define tro (f:num -> instr) (o:seq) (o1:seq) (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !R W s K D E. fines s /\ P s K D E /\ rwperm R W D E ==>
    evs (oarm f R W) (\x. T) (\u x. x = o1 /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s o;

theorem tro_at: !f P Q o o1 R W s K D E. tro f o o1 P Q ==> fines s ==> P s K D E ==> rwperm R W D E ==>
  evs (oarm f R W) (\x. T) (\u x. x = o1 /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s o
proof
  intro; unfold_at h1 [tro_def]; apply h1; conjs >> assumption
qed

theorem tro_skip: !f P o. tro f o o P P
proof
  intro; unfold [tro_def]; intro; apply evs_rule1 >> { assumption | simp | { exists "K" "D" "E"; conjs >> { assumption | apply inside_refl | apply keeps_refl } } }
qed

theorem tro_end: !f P Q o o1. o = o1 ==> (!s K D E. P s K D E ==> Q s K D E) ==> tro f o o1 P Q
proof
  intro; unfold [tro_def]; intro; apply evs_rule1 >> { assumption | simp | { exists "K" "D" "E"; conjs >> { { apply h2; assumption } | apply inside_refl | apply keeps_refl } } }
qed

theorem tro_pre: !f P P1 Q o o1. tro f o o1 P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> tro f o o1 P1 Q
proof
  intro; have b "!s K D E. P1 s K D E ==> P s K D E" { assumption }
  unfold [tro_def]; intro; apply tro_at "f" "P" "Q" "o" "o1" >> { assumption | { apply b; assumption } }
qed

theorem tro_post: !f P Q Q1 o o1. tro f o o1 P Q ==>
  (!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E) ==> tro f o o1 P Q1
proof
  intro; have b "!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E" { assumption }
  unfold [tro_def]; intro
  have e "evs (oarm f R W) (\x. T) (\u x. x = o1 /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s o"
    { apply tro_at "f" "P" "Q" "o" "o1" >> assumption }
  apply evs_weak "oarm f R W" "\x:seq. T" "\x:seq. T" "\u x. x = o1 /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
    >> { assumption | { intro; simp [] } | { intro; assumption } | {
      intro
      obtain "?K2 D2 E2. Q1 s' K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1" { apply b; assumption }
      conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption } } } } } }
qed

theorem tro_conseq: !f P Q P1 Q1 o o1. tro f o o1 P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> (!u K D E. Q u K D E ==> Q1 u K D E) ==> tro f o o1 P1 Q1
proof
  intro; apply tro_post "f" "P1" "Q" "Q1" "o" "o1"
  { apply tro_pre "f" "P" "P1" "Q" "o" "o1" >> assumption }
  { intro; exists "K" "D" "E"; conjs >> { { apply h3; assumption } | apply inside_refl } }
qed

theorem tro_seq: !f P Q S o om o1. tro f o om P Q ==> tro f om o1 Q S ==> tro f o o1 P S
proof
  intro; have b "tro f om o1 Q S" { assumption }
  unfold [tro_def]; intro
  apply evs_seq "oarm f R W" "\x:seq. T" "\u x. x = om /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
  { apply tro_at "f" "P" "Q" "o" "om" >> assumption }
  { intro
    have tt "t1 = om" { assumption }
    have pm "rwperm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
    have ins "inside K1 D1 E1 K D E" { assumption }
    have kp "keeps K D s s1" { assumption }
    have e "evs (oarm f R W) (\x. T) (\u x. x = o1 /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)) s1 om"
      { apply tro_at "f" "Q" "S" "om" "o1" >> assumption }
    rewrite [tt]
    apply evs_weak "oarm f R W" "\x:seq. T" "\x:seq. T" "\u x. x = o1 /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)"
      >> { assumption | { intro; simp [] } | { intro; assumption } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "s1" >> assumption } } } } } } }
qed

theorem tro_step: !f P Q o o1. (!R W s K D E. fines s /\ P s K D E /\ rwperm R W D E ==>
    fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))) ==>
  (!s K D E. P s K D E ==> lk (f (mpc s)) (regs s) (mpc s) o = o1) ==> tro f o o1 P Q
proof
  intro; unfold [tro_def]; intro
  have st "fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))" { apply h1; conjs >> assumption }
  have le "lk (f (mpc s)) (regs s) (mpc s) o = o1" { apply h2 "s" "K" "D" "E"; assumption }
  apply evs_rule2; conjs >> { simp | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) o"; simp } | {
    intro; have a "oarm f R W s o s1 t1" { assumption }; unfold_at a [oarm_def]
    have e1 "s1 = step s f R W" { assumption }
    have e2 "t1 = lk (f (mpc s)) (regs s) (mpc s) o" { assumption }
    rewrite [e1, e2, le]; apply evs_rule1; simp []; cases st; conjs >> assumption } }
qed

theorem cst_go_o: !f p i r z c A p1 r1 z1 c1 A1 Q o o1. f p = i ==> tame i ==>
  ((!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==>
    ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)) ==>
  tro f (lk i r p o) o1 (cst p1 r1 z1 c1 A1) Q ==> tro f o o1 (cst p r z c A) Q
proof
  intro
  have gg "(!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==> ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)" { assumption }
  apply tro_seq "f" "cst p r z c A" "cst p1 r1 z1 c1 A1" "Q" "o" "lk i r p o" "o1" >> { assumption | {
  apply tro_step >> { {
    intro
    use mach_cases "s"
    have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have a0 "cst p r z c A s K D E" { assumption }
    have a "cst p r z c A (Mach x0 x1 x2 x3 x4 x5 x6) K D E" { unfold_at a0 [se]; assumption }
    unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def, mpc_def]
    have xp "x3 = p" { assumption }
    have er "x0 = r" { assumption }
    have ez "x1 = z" { assumption }
    have ec "x2 = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    have fn "fine x0 x4" { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have b "fines s" { assumption }; unfold_at b [se]; assumption }
    have st "step s f R W = go i R W r z c p x4 x5 x6" { rewrite [se, step_def, xp, h1, er, ez, ec] }
    unfold_at fn [fine_def, er]
    obtain "?h1 nf1 vf1. go i R W r z c p x4 x5 x6 = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = x4 q)" { apply gg >> assumption }
    have g "go i R W r z c p x4 x5 x6 = Mach r1 z1 c1 p1 h1 nf1 vf1" { assumption }
    have out "!q. ~D q ==> h1 q = x4 q" { assumption }
    have fs "fines (go i R W r z c p x4 x5 x6)" { apply go_fine; conjs >> { assumption | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [st]
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { unfold [cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { rewrite [ek, se]; apply keeps_all; unfold [memory_def]; intro; apply out; assumption } } } | {
    intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]
    have e1 "mpc s = p" { assumption }
    have e2 "regs s = r" { assumption }
    rewrite [e1, e2, h1] } } } }
qed

theorem cs_ret_o: !f p r z c A Q o o1. f p = Ret ==> lk Ret r p o = o1 ==> (!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E) ==>
  tro f o o1 (cst p r z c A) Q
proof
  intro
  have qq "!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E" { assumption }
  apply tro_step >> { {
    intro
    use mach_cases "s"
    have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have a0 "cst p r z c A s K D E" { assumption }
    have a "cst p r z c A (Mach x0 x1 x2 x3 x4 x5 x6) K D E" { unfold_at a0 [se]; assumption }
    unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def, mpc_def]
    have xp "x3 = p" { assumption }
    have er "x0 = r" { assumption }
    have ez "x1 = z" { assumption }
    have ec "x2 = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    have fn "fine x0 x4" { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have b "fines s" { assumption }; unfold_at b [se]; assumption }
    have st "step s f R W = go Ret R W r z c p x4 x5 x6" { rewrite [se, step_def, xp, h1, er, ez, ec] }
    unfold_at fn [fine_def, er]
    have fs "fines (go Ret R W r z c p x4 x5 x6)" { apply go_fine; conjs >> { simp [tame_def] | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [st]
    conjs
    { assumption }
    { rewrite [go_def]; exists "K" "D" "E"
      conjs
      { rewrite [ek]; apply qq >> assumption }
      { apply inside_refl }
      { rewrite [ek, se]; apply keeps_all; unfold [memory_def]; intro; simp [] } } } | {
    intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]
    have e1 "mpc s = p" { assumption }
    have e2 "regs s = r" { assumption }
    rewrite [e1, e2, h1]; assumption } }
qed

theorem oit_exists: ?g. (!(B:num -> seq -> seq) (e:seq). g 0 B e = e) /\ (!k (B:num -> seq -> seq) (e:seq). g (SUC k) B e = B k (g k B e))
proof
  use num_rec "\(B:num -> seq -> seq) (e:seq). e" "\(m:(num -> seq -> seq) -> seq -> seq) (k:num) (B:num -> seq -> seq) (e:seq). B k (m B e)"
  exists "g"; simp
qed

specify oit_def oit oit_exists;

define oiter (B:num -> seq -> seq) k e = oit k B e;

theorem oiter_zero: !(B:num -> seq -> seq) e. oiter B 0 e = e
proof intro; simp [oiter_def, oit_def] qed

theorem oiter_step: !(B:num -> seq -> seq) k e. oiter B (k + 1) e = B k (oiter B k e)
proof intro; simp [oiter_def, plus_one_suc, oit_def] qed

define pickl (L1:(num -> num) -> seq -> seq) (L2:(num -> num) -> seq -> seq) (a:num -> num) (o:seq) =
  (if a 7 = 0 then L1 a o else L2 (UPDATE a 7 (DIFF (a 7) 1)) o);

theorem pickl_zero: !(L1:(num -> num) -> seq -> seq) L2 a o. a 7 = 0 ==> pickl L1 L2 a o = L1 a o
proof intro; simp [pickl_def, h1] qed

theorem pickl_next: !(L1:(num -> num) -> seq -> seq) L2 a o k. a 7 = k + 1 ==> pickl L1 L2 a o = L2 (UPDATE a 7 k) o
proof
  intro
  have n "~(k + 1 = 0)" { arith }
  have d "DIFF (k + 1) 1 = k" { diffs; arith }
  simp [pickl_def, h1, n, d]
qed
