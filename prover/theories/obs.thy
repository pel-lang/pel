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
  (!k d n m (r:num -> num) o1. wla (Wtable k d n m) r o1 = o1) /\
  (!u o v d n (r:num -> num) o1. wla (Wshift u o v d n) r o1 = o1) /\
  (!q o v d n (r:num -> num) o1. wla (Wtake q o v d n) r o1 = o1) /\
  (!q u v d n (r:num -> num) o1. wla (Wgrow q u v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wcopy v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wdup v d n) r o1 = o1) /\
  (!v d n (r:num -> num) o1. wla (Wput v d n) r o1 = o1) /\
  (!q v d n (r:num -> num) o1. wla (Wget q v d n) r o1 = o1) /\
  (!d n (r:num -> num) o1. wla (Wfmovw d n) r o1 = o1) /\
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
  (!l o e t n (r:num -> num) o1. wla (Wmany l o e t n) r o1 = SCons (r n) o1) /\
  (!q o c v d (r:num -> num) o1. wla (Wconst q o c v d) r o1 = o1) /\
  (!g u o e d n m (r:num -> num) o1. wla (Wlow g u o e d n m) r o1 = o1) /\
  (!d n (r:num -> num) o1. wla (Whalves d n) r o1 = o1) /\
  (!k l a t n i (r:num -> num) o1. wla (Wmove k l a t n i) r o1 = SCons (if a = 1 then WADD (r n) (wsign 9 i) else r n) o1) /\
  (!q m t n (r:num -> num) o1. wla (Wstlane q m t n) r o1 = SCons (r n) o1) /\
  (!s l a t u n i (r:num -> num) o1. wla (Wtwins s l a t u n i) r o1 = SCons (if a = 1 then WADD (r n) (MOD (wsign 7 i * pow2 (s + 2)) WORD) else r n) o1) /\
  (!q a l m o e t n (r:num -> num) o1. wla (Wmore q a l m o e t n) r o1 = SCons (r n) o1) /\
  (!q u o e d n m (r:num -> num) o1. wla (Wnarrow q u o e d n m) r o1 = o1) /\
  (!e d n m (r:num -> num) o1. wla (Waddp e d n m) r o1 = o1) /\
  (!k v d (r:num -> num) o1. wla (Worr k v d) r o1 = o1) /\
  (!e d n m (r:num -> num) o1. wla (Wushl e d n m) r o1 = o1);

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

theorem tro_ex: !f (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q ox oy. (!x. tro f ox oy (P x) Q) ==> tro f ox oy (sex P) Q
proof
  intro; unfold [tro_def]; intro; obtain "?x. (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) x s K D E" { have o "sex (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E" { assumption }; unfold_at o [sex_def]; exists "x"; assumption }
  apply tro_at "f" "P x" >> { assumption | apply h1 }
qed

theorem cs_movz_o: !v p1 f p d n r z c A Q ox oy. f p = Movz d n ==> n < WORD ==> WADD p 4 = p1 ==> (n) = v ==>
  tro f (lk (Movz d n) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Movz d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { unfold [tame_def]; assumption } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mov_o: !v p1 f p d n r z c A Q ox oy. f p = Mov d n ==> WADD p 4 = p1 ==> (r n) = v ==>
  tro f (lk (Mov d n) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Mov d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_add_o: !v p1 f p d n m r z c A Q ox oy. f p = Add d n m ==> WADD p 4 = p1 ==> (WADD (r n) (r m)) = v ==>
  tro f (lk (Add d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Add d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_sub_o: !v p1 f p d n m r z c A Q ox oy. f p = Sub d n m ==> WADD p 4 = p1 ==> (WSUB (r n) (r m)) = v ==>
  tro f (lk (Sub d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Sub d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mul_o: !v p1 f p d n m r z c A Q ox oy. f p = Mul d n m ==> WADD p 4 = p1 ==> (WMUL (r n) (r m)) = v ==>
  tro f (lk (Mul d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Mul d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_udiv_o: !v p1 f p d n m r z c A Q ox oy. f p = Udiv d n m ==> WADD p 4 = p1 ==> (WDIV (r n) (r m)) = v ==>
  tro f (lk (Udiv d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Udiv d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_andx_o: !v p1 f p d n m r z c A Q ox oy. f p = Andx d n m ==> WADD p 4 = p1 ==> (BAND (r n) (r m)) = v ==>
  tro f (lk (Andx d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Andx d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_orr_o: !v p1 f p d n m r z c A Q ox oy. f p = Orr d n m ==> WADD p 4 = p1 ==> (BOR (r n) (r m)) = v ==>
  tro f (lk (Orr d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Orr d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_eor_o: !v p1 f p d n m r z c A Q ox oy. f p = Eor d n m ==> WADD p 4 = p1 ==> (BXOR (r n) (r m)) = v ==>
  tro f (lk (Eor d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Eor d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_lsr8_o: !v p1 f p d n r z c A Q ox oy. f p = Lsr8 d n ==> WADD p 4 = p1 ==> (DIV (r n) 256) = v ==>
  tro f (lk (Lsr8 d n) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Lsr8 d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addi_o: !v p1 f p d n k r z c A Q ox oy. f p = Addi d n k ==> WADD p 4 = p1 ==> (WADD (r n) k) = v ==>
  tro f (lk (Addi d n k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Addi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subi_o: !v p1 f p d n k r z c A Q ox oy. f p = Subi d n k ==> WADD p 4 = p1 ==> (WSUB (r n) k) = v ==>
  tro f (lk (Subi d n k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Subi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_spadd_o: !v p1 f p d k r z c A Q ox oy. f p = Spadd d k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tro f (lk (Spadd d k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Spadd d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_adr_o: !v p1 f p d k r z c A Q ox oy. f p = Adr d k ==> WADD p 4 = p1 ==> (WADD p k) = v ==>
  tro f (lk (Adr d k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Adr d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subsp_o: !v p1 f p k r z c A Q ox oy. f p = Subsp k ==> WADD p 4 = p1 ==> (WSUB (r 31) k) = v ==>
  tro f (lk (Subsp k) r p ox) oy (cst p1 (UPDATE r 31 v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Subsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addsp_o: !v p1 f p k r z c A Q ox oy. f p = Addsp k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tro f (lk (Addsp k) r p ox) oy (cst p1 (UPDATE r 31 v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Addsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cseteq_o: !v p1 f p d r z c A Q ox oy. f p = CsetEq d ==> WADD p 4 = p1 ==> (if z then 1 else 0) = v ==>
  tro f (lk (CsetEq d) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "CsetEq d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_csetlo_o: !v p1 f p d r z c A Q ox oy. f p = CsetLo d ==> WADD p 4 = p1 ==> (if c then 0 else 1) = v ==>
  tro f (lk (CsetLo d) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "CsetLo d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cmp_o: !z1 c1 p1 f p n m r z c A Q ox oy. f p = Cmp n m ==> WADD p 4 = p1 ==> ((r n = r m) <=> z1) ==> ((r m <= r n) <=> c1) ==>
  tro f (lk (Cmp n m) r p ox) oy (cst p1 r z1 c1 A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Cmp n m" "r" "z" "c" "A" "p1" "r" "z1" "c1" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def, h2, h3, h4]; simp [] } }
qed

theorem cs_branch_o: !pt f p k r z c A Q ox oy. f p = Branch k ==> WADD p k = pt ==>
  tro f (lk (Branch k) r p ox) oy (cst pt r z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Branch k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [] } }
qed

theorem cs_bne_o: !p1 pt f p k r z c A Q ox oy. f p = Bne k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> tro f (lk (Bne k) r p ox) oy (cst p1 r z c A) Q) ==> (~z ==> tro f (lk (Bne k) r p ox) oy (cst pt r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go_o "f" "p" "Bne k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go_o "f" "p" "Bne k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_blo_o: !p1 pt f p k r z c A Q ox oy. f p = Blo k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tro f (lk (Blo k) r p ox) oy (cst p1 r z c A) Q) ==> (~c ==> tro f (lk (Blo k) r p ox) oy (cst pt r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go_o "f" "p" "Blo k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go_o "f" "p" "Blo k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_bhs_o: !p1 pt f p k r z c A Q ox oy. f p = Bhs k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tro f (lk (Bhs k) r p ox) oy (cst pt r z c A) Q) ==> (~c ==> tro f (lk (Bhs k) r p ox) oy (cst p1 r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go_o "f" "p" "Bhs k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go_o "f" "p" "Bhs k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_cbz_o: !p1 pt f p n k r z c A Q ox oy. f p = Cbz n k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (r n = 0 ==> tro f (lk (Cbz n k) r p ox) oy (cst pt r z c A) Q) ==> (~(r n = 0) ==> tro f (lk (Cbz n k) r p ox) oy (cst p1 r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  cases "r n = 0"
  { have zz "r n = 0" { assumption }
    apply cst_go_o "f" "p" "Cbz n k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(r n = 0)" { assumption }
    apply cst_go_o "f" "p" "Cbz n k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_ldrb0_o: !k a n s i p1 f p t b x r z c xs U V Q ox oy. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==>
  tro f (lk (Ldrb t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_o "f" "p" "Ldrb t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | arith } }
    have rr "R (a + i)" { apply perm_read "R" "W" "D" "E" >> { assumption | { cases rd; assumption } } }
    exists "h" "nf" "vf"; rewrite [go_def, ad, h2]; simp [rr]; cases rd; conjs >> { assumption | { intro; simp } } } }
qed

theorem cs_know_o: !f p r z c A Q X ox oy. (!D E h. A D E h ==> (!q. h q < 256) ==> X) ==> (X ==> tro f ox oy (cst p r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have k "!D E h. A D E h ==> (!q. h q < 256) ==> X" { assumption }
  have t "X ==> tro f ox oy (cst p r z c A) Q" { assumption }
  unfold [tro_def]; intro
  have a "cst p r z c A s K D E" { assumption }
  unfold_at a [cst_def]
  have x "X" { apply k "D" "E" "memory s" >> { assumption | { apply fines_mem; assumption } } }
  have tt "tro f ox oy (cst p r z c A) Q" { apply t; assumption }
  apply tro_at "f" "cst p r z c A" "Q" >> { assumption | { unfold [cst_def]; conjs >> assumption } }
qed

theorem cs_ldrb_o: !k a n s i p1 f p t b x r z c xs U V Q ox oy. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==>
  (sq_at s i < 256 ==> tro f (lk (Ldrb t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \/ pnth xs k = Ro a n s" { assumption }
  have nx "sq_at s i < 256 ==> tro f (lk (Ldrb t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256"
  { intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have hb "!q. h q < 256" { assumption }
    have b "h (a + i) < 256" { apply hb }
    cases rd; arith }
  { intro; apply cs_ldrb0_o "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strb_o: !k a n s i ys p1 f p t b x r z c xs U V Q ox oy. f p = Strb t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i < n ==> pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys ==>
  tro f (lk (Strb t b x) r p ox) oy (cst p1 r z c (stars ys U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys" { assumption }
  apply cst_go_o "f" "p" "Strb t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "D (a + i) /\ stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { apply stars_wr >> assumption }
    have wy "stars ys U V D E (UPDATE h (a + i) (MOD (r t) 256))" { have w0 "stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases rd; arith } } }
    have ww "W (a + i)" { apply perm_write "R" "W" "D" "E" >> { assumption | { cases wr; assumption } } }
    exists "UPDATE h (a + i) (MOD (r t) 256)" "nf" "vf"; rewrite [go_def, ad, h2]; simp [ww]; cases wr; conjs >> { assumption | { intro; apply update_same; intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd } } } }
qed

theorem cs_ldrq0_o: !k a n s i p1 f p t b x r z c xs U V Q ox oy. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==>
  tro f (lk (Ldrq t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_o "f" "p" "Ldrq t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r b + 8 * r x = a + 8 * i" { assumption }
    have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { split { cases rd; arith } { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrq_o: !k a n s i p1 f p t b x r z c xs U V Q ox oy. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==>
  (sq_at s i < WORD ==> tro f (lk (Ldrq t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> tro f (lk (Ldrq t b x) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrq0_o "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strq_o: !k a n s i ys p1 f p t b x r z c xs U V Q ox oy. f p = Strq t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Wmu a n s ==> r b + 8 * r x = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  tro f (lk (Strq t b x) r p ox) oy (cst p1 r z c (stars ys U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r b + 8 * r x = a + 8 * i" { assumption }
  apply cst_go_o "f" "p" "Strq t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have tw "r t < WORD" { apply rw }
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "(!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { apply stars_wrq >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j)" { cases wr; assumption }
    have wy "stars ys U V D E (store 8 h (a + 8 * i) (r t))" { have w0 "stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> W (a + 8 * i + j))" { split { cases rd; arith } { intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    exists "store 8 h (a + 8 * i) (r t)" "nf" "vf"; conjs
    { rewrite [go_def, h2, ea]; simp [ok] }
    { assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem cs_ldrx0_o: !k a n s i p1 f p t o r z c xs U V Q ox oy. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==>
  tro f (lk (Ldrx t o) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_o "f" "p" "Ldrx t o" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r 31 + o = a + 8 * i" { assumption }
    have ok "MOD (r 31) 16 = 0 /\ a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { conjs { assumption } { cases rd; arith } { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrx_o: !k a n s i p1 f p t o r z c xs U V Q ox oy. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==>
  (sq_at s i < WORD ==> tro f (lk (Ldrx t o) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> tro f (lk (Ldrx t o) r p ox) oy (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrx0_o "k" "a" "n" "s" "i" "p1" "f" "p" "t" "o" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strx_o: !k a n s i ys p1 f p t o r z c xs U V Q ox oy. f p = Strx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  pnth xs k = Wmu a n s ==> r 31 + o = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  tro f (lk (Strx t o) r p ox) oy (cst p1 r z c (stars ys U V)) Q ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r 31 + o = a + 8 * i" { assumption }
  apply cst_go_o "f" "p" "Strx t o" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have tw "r t < WORD" { apply rw }
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "(!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { apply stars_wrq >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j)" { cases wr; assumption }
    have wy "stars ys U V D E (store 8 h (a + 8 * i) (r t))" { have w0 "stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ok "MOD (r 31) 16 = 0 /\ a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> W (a + 8 * i + j))" { conjs { assumption } { cases rd; arith } { intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    exists "store 8 h (a + 8 * i) (r t)" "nf" "vf"; conjs
    { rewrite [go_def, h2, ea]; simp [ok] }
    { assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem cs_pull_o: !k y ys xs m f p r z c U V Q ox oy. k < pcount xs ==> pnth xs k = y ==> pdel xs k = ys ==> tro f ox oy (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> tro f ox oy (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "stars (Pcons m xs) U V = stars (Pcons m (Pcons y ys)) U V" { ext; ext; ext; rewrite [stars_cons]; have e1 "stars xs U V = stars (Pcons (pnth xs k) (pdel xs k)) U V" { apply stars_pull; assumption }; rewrite [e1, stars_cons, h2, h3] }
  rewrite [e]; assumption
qed

theorem cs_low_o: !v p1 f p d n k r z c A Q ox oy. f p = Low d n k ==> WADD p 4 = p1 ==> 0 < k /\ k <= 64 /\ d < 31 /\ n < 31 ==>
  (MOD (r n) (pow2 k)) = v ==>
  tro f (lk (Low d n k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Low d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Low_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 0 (DIFF k 1) (aget 1 r d) (aget 1 r n)) = UPDATE r d (MOD (r n) (pow2 k))" { apply al_low_val >> { assumption | arith } }
    rewrite [Low_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsri_o: !v p1 f p d n k r z c A Q ox oy. f p = Lsri d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (DIV (r n) (pow2 k)) = v ==>
  tro f (lk (Lsri d n k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Lsri d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsri_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 k 63 (aget 1 r d) (aget 1 r n)) = UPDATE r d (DIV (r n) (pow2 k))" { apply al_lsri_val >> { assumption | arith } }
    rewrite [Lsri_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsli_o: !v p1 f p d n k r z c A Q ox oy. f p = Lsli d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (WMUL (r n) (pow2 k)) = v ==>
  tro f (lk (Lsli d n k) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Lsli d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsli_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 (DIFF 64 k) (DIFF 63 k) (aget 1 r d) (aget 1 r n)) = UPDATE r d (WMUL (r n) (pow2 k))" { apply al_lsli_val >> { assumption | arith } }
    rewrite [Lsli_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_addw_o: !v p1 f p d n m r z c A Q ox oy. f p = Addw d n m ==> WADD p 4 = p1 ==> d < 31 /\ n < 31 /\ m < 31 ==>
  (MOD (r n + r m) 4294967296) = v ==>
  tro f (lk (Addw d n m) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Addw d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Addw_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 0 r d (asum 0 0 (aget 0 r n) (ashift 0 0 (aget 0 r m) 0) F) = UPDATE r d (MOD (r n + r m) 4294967296)" { apply al_addw_val >> { assumption | arith } }
    rewrite [Addw_def, go_def, ago_def, aadd_def]; simp [e, h2, h6] } }
qed

theorem cs_fmd1_o: !p1 f p d n r z c A Q ox oy. f p = Fmd d n ==> WADD p 4 = p1 ==>
  tro f (lk (Fmd d n) r p ox) oy (cst p1 (setv r d (dput (r n))) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Fmd d n" "r" "z" "c" "A" "p1" "setv r d (dput (r n))" "z" "c" "A" >> { assumption | { simp [Fmd_def, tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [Fmd_def, go_def, vgo_def]; simp [h2] } }
qed

theorem cs_fmx1_o: !v p1 f p d n r z c A Q ox oy. f p = Fmx d n ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> dget r n = v) ==>
  tro f (lk (Fmx d n) r p ox) oy (cst p1 (UPDATE r d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Fmx d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Fmx_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "dget r n = v" { apply h3; assumption }
    rewrite [Fmx_def, go_def, vgo_def]; simp [h2, e] } }
qed

theorem cs_fad1_o: !v p1 f p d n m r z c A Q ox oy. f p = Fad d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fadd (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  tro f (lk (Fad d n m) r p ox) oy (cst p1 (setv r d (dput v)) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Fad d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fad_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fadd (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fad_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fad0_o: !v p4 m d f p n r z c A Q ox oy. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fadd (r n) (r m) = v ==> r 32 = 0 ==>
  tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fad 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have w8 "WADD (WADD p 4) 4 = WADD p 8" { have x "WADD (WADD p 4) 4 = WADD p (4 + 4)" { apply wadd_twice }; have y "4 + 4 = 8" { arith }; unfold_at x [y]; assumption }
  have w12 "WADD (WADD p 8) 4 = WADD p 12" { have x "WADD (WADD p 8) 4 = WADD p (8 + 4)" { apply wadd_twice }; have y "8 + 4 = 12" { arith }; unfold_at x [y]; assumption }
  have w16 "WADD (WADD p 12) 4 = WADD p 16" { have x "WADD (WADD p 12) 4 = WADD p (12 + 4)" { apply wadd_twice }; have y "12 + 4 = 16" { arith }; unfold_at x [y]; assumption }
  have e1 "setv r 0 (dput (r n)) m = r m" { apply setv_other; left; arith }
  have k1 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n = r n" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n = setv r 0 (dput (r n)) n" { apply setv_other; left; arith }
    have b "setv r 0 (dput (r n)) n = r n" { apply setv_other; left; arith }
    rewrite [a, b] }
  have k2 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m = r m" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m = setv r 0 (dput (r n)) m" { apply setv_other; left; arith }
    rewrite [a, e1] }
  have k32 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) 32 = 0" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) 32 = setv r 0 (dput (r n)) 32" { apply setv_other; left; arith }
    have b "setv r 0 (dput (r n)) 32 = r 32" { apply setv_other; left; arith }
    rewrite [a, b]; assumption }
  have kn "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) n = r n" { have q "fclob r (r n) (r m) v n = r n" { apply fclob_keep; left; arith }; unfold_at q [fclob_def]; assumption }
  have km "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) m = r m" { have q "fclob r (r n) (r m) v m = r m" { apply fclob_keep; left; arith }; unfold_at q [fclob_def]; assumption }
  have o1 "(!y. setv (setv r 0 (dput (r n))) 1 (dput (r m)) y < WORD) ==> fadd (dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0) (dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 1) = v" {
    intro
    have fin "!y. setv (setv r 0 (dput (r n))) 1 (dput (r m)) y < WORD" { assumption }
    have wn "r n < WORD" { have q "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n < WORD" { apply fin }; arith }
    have wm "r m < WORD" { have q "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m < WORD" { apply fin }; arith }
    have g0 "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 = r n" {
      have a "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 = dget (setv r 0 (dput (r n))) 0" { apply dget_other; arith }
      have b "dget (setv r 0 (dput (r n))) 0 = r n" { apply dget_dput; assumption }
      rewrite [a, b] }
    have g1 "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 1 = r m" { apply dget_dput; assumption }
    rewrite [g0, g1]; assumption }
  have o2 "(!y. setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) y < WORD) ==> dget (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) 0 = v" {
    intro
    have fin "!y. setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) y < WORD" { assumption }
    have wn "r n < WORD" { have q "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) n < WORD" { apply fin }; arith }
    have wm "r m < WORD" { have q "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) m < WORD" { apply fin }; arith }
    have sm "fadd (r n) (r m) < WORD" { apply fadd_small >> assumption }
    have vs "v < WORD" { arith }
    apply dget_dput; assumption }
  have t "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fad 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1_o "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1_o "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fad1_o "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1_o "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem cs_fml1_o: !v p1 f p d n m r z c A Q ox oy. f p = Fml d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fmul (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  tro f (lk (Fml d n m) r p ox) oy (cst p1 (setv r d (dput v)) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  apply cst_go_o "f" "p" "Fml d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fml_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fmul (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fml_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fml0_o: !v p4 m d f p n r z c A Q ox oy. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fmul (r n) (r m) = v ==> r 32 = 0 ==>
  tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fml 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have w8 "WADD (WADD p 4) 4 = WADD p 8" { have x "WADD (WADD p 4) 4 = WADD p (4 + 4)" { apply wadd_twice }; have y "4 + 4 = 8" { arith }; unfold_at x [y]; assumption }
  have w12 "WADD (WADD p 8) 4 = WADD p 12" { have x "WADD (WADD p 8) 4 = WADD p (8 + 4)" { apply wadd_twice }; have y "8 + 4 = 12" { arith }; unfold_at x [y]; assumption }
  have w16 "WADD (WADD p 12) 4 = WADD p 16" { have x "WADD (WADD p 12) 4 = WADD p (12 + 4)" { apply wadd_twice }; have y "12 + 4 = 16" { arith }; unfold_at x [y]; assumption }
  have e1 "setv r 0 (dput (r n)) m = r m" { apply setv_other; left; arith }
  have k1 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n = r n" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n = setv r 0 (dput (r n)) n" { apply setv_other; left; arith }
    have b "setv r 0 (dput (r n)) n = r n" { apply setv_other; left; arith }
    rewrite [a, b] }
  have k2 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m = r m" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m = setv r 0 (dput (r n)) m" { apply setv_other; left; arith }
    rewrite [a, e1] }
  have k32 "setv (setv r 0 (dput (r n))) 1 (dput (r m)) 32 = 0" {
    have a "setv (setv r 0 (dput (r n))) 1 (dput (r m)) 32 = setv r 0 (dput (r n)) 32" { apply setv_other; left; arith }
    have b "setv r 0 (dput (r n)) 32 = r 32" { apply setv_other; left; arith }
    rewrite [a, b]; assumption }
  have kn "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) n = r n" { have q "fclob r (r n) (r m) v n = r n" { apply fclob_keep; left; arith }; unfold_at q [fclob_def]; assumption }
  have km "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) m = r m" { have q "fclob r (r n) (r m) v m = r m" { apply fclob_keep; left; arith }; unfold_at q [fclob_def]; assumption }
  have o1 "(!y. setv (setv r 0 (dput (r n))) 1 (dput (r m)) y < WORD) ==> fmul (dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0) (dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 1) = v" {
    intro
    have fin "!y. setv (setv r 0 (dput (r n))) 1 (dput (r m)) y < WORD" { assumption }
    have wn "r n < WORD" { have q "setv (setv r 0 (dput (r n))) 1 (dput (r m)) n < WORD" { apply fin }; arith }
    have wm "r m < WORD" { have q "setv (setv r 0 (dput (r n))) 1 (dput (r m)) m < WORD" { apply fin }; arith }
    have g0 "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 = r n" {
      have a "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 = dget (setv r 0 (dput (r n))) 0" { apply dget_other; arith }
      have b "dget (setv r 0 (dput (r n))) 0 = r n" { apply dget_dput; assumption }
      rewrite [a, b] }
    have g1 "dget (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 1 = r m" { apply dget_dput; assumption }
    rewrite [g0, g1]; assumption }
  have o2 "(!y. setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) y < WORD) ==> dget (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) 0 = v" {
    intro
    have fin "!y. setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) y < WORD" { assumption }
    have wn "r n < WORD" { have q "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) n < WORD" { apply fin }; arith }
    have wm "r m < WORD" { have q "setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v) m < WORD" { apply fin }; arith }
    have sm "fmul (r n) (r m) < WORD" { apply fmul_small >> assumption }
    have vs "v < WORD" { arith }
    apply dget_dput; assumption }
  have t "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fml 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1_o "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1_o "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fml1_o "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1_o "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem cs_fad_o: !v p4 m d a b f p n r z c A Q ox oy. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fadd a b = v ==> r 32 = 0 ==>
  tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v)) (WADD p 12) (lk (Fad 0 0 1) (setv (setv r 0 (dput a)) 1 (dput b)) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput a)) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fadd (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v)) (WADD p 12) (lk (Fad 0 0 1) (setv (setv r 0 (dput a)) 1 (dput b)) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput a)) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fad 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fad0_o "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed

theorem cs_fml_o: !v p4 m d a b f p n r z c A Q ox oy. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fmul a b = v ==> r 32 = 0 ==>
  tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v)) (WADD p 12) (lk (Fml 0 0 1) (setv (setv r 0 (dput a)) 1 (dput b)) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput a)) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fmul (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v)) (WADD p 12) (lk (Fml 0 0 1) (setv (setv r 0 (dput a)) 1 (dput b)) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput a)) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "tro f (lk (Fmx d 0) (setv (setv (setv r 0 (dput (r n))) 1 (dput (r m))) 0 (dput v)) (WADD p 12) (lk (Fml 0 0 1) (setv (setv r 0 (dput (r n))) 1 (dput (r m))) (WADD p 8) (lk (Fmd 1 m) (setv r 0 (dput (r n))) (WADD p 4) (lk (Fmd 0 n) r p ox)))) oy (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fml0_o "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed

theorem cs_mem_o: !f p r z c A B Q ox oy. (!D E h. A D E h ==> B D E h) ==> tro f ox oy (cst p r z c B) Q ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have i "!D E h. A D E h ==> B D E h" { assumption }
  apply tro_conseq "f" "cst p r z c B" "Q" >> { assumption | { intro; unfold_at h3 [cst_def]; unfold [cst_def]; conjs >> { assumption | { apply i; assumption } } } | { intro; assumption } }
qed

theorem cs_lift_o: !xs zs m ys f p r z c U V Q ox oy. (!D E h. stars xs U V D E h ==> stars zs U V D E h) ==> tro f ox oy (cst p r z c (stars (Pcons m (pcat zs ys)) U V)) Q ==> tro f ox oy (cst p r z c (stars (Pcons m (pcat xs ys)) U V)) Q
proof
  intro
  have i "!D E h. stars xs U V D E h ==> stars zs U V D E h" { assumption }
  apply cs_mem_o "f" "p" "r" "z" "c" "stars (Pcons m (pcat xs ys)) U V" "stars (Pcons m (pcat zs ys)) U V" "Q" >> { assumption | { intro; apply stars_tail "m" "pcat xs ys" >> { assumption | { intro; apply stars_front "xs" >> { assumption | { intro; apply i; assumption } } } } } }
qed

theorem cs_mu_split2_o: !x n s l m ys f p r z c U V Q ox oy. l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Mu x n s) Pend" "Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply mu_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join2_o: !x n l s1 s2 m ys f p r z c U V Q ox oy. l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)" "Pcons (Mu x n (sq_cat s1 s2)) Pend" >> { { intro; apply mu_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_split2_o: !x n s l m ys f p r z c U V Q ox oy. l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Ro x n s) Pend" "Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply ro_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join2_o: !x n l s1 s2 m ys f p r z c U V Q ox oy. l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)" "Pcons (Ro x n (sq_cat s1 s2)) Pend" >> { { intro; apply ro_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_split3_o: !x n s a l m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Mu x n s) Pend" "Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply mu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join3_o: !x n a l s1 s2 s3 m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply mu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wbytes_o: !x k w m ys f p r z c U V Q ox oy. (!t. tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q) ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have hh "!t. tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q" { assumption }
  have te "tro f ox oy (sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))) Q" { apply tro_ex; intro; simp []; apply hh }
  apply tro_conseq "f" "sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))" "Q" >> { assumption | { intro; unfold_at h2 [cst_def]; unfold [sex_def, cst_def]; exists "sq_of (8 * k) (\i. memory s (x + i))"; conjs >> { assumption | {
     have e1 "Pcons (Wmu x k w) ys = pcat (Pcons (Wmu x k w) Pend) ys" { simp [pcat_def] }
     have e2 "Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) ys = pcat (Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) Pend) ys" { simp [pcat_def] }
     have a "stars (Pcons m (Pcons (Wmu x k w) ys)) U V D E (memory s)" { assumption }
     rewrite [e2]; unfold_at a [e1]
     apply stars_tail "m" "pcat (Pcons (Wmu x k w) Pend) ys" >> { assumption | { intro; apply stars_front "Pcons (Wmu x k w) Pend" >> { assumption | { intro; apply wmu_bytes "x" "k" "w"; assumption } } } } } } } | { intro; assumption } }
qed

theorem cs_ro_split3_o: !x n s a l m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Ro x n s) Pend" "Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply ro_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join3_o: !x n a l s1 s2 s3 m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply ro_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_split3_o: !x n s a l m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Wmu x n s) ys = pcat (Pcons (Wmu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Wmu x n s) Pend" "Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply wmu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_name_o: !x f p r z c A Q ox oy. (!v. r x = v ==> tro f ox oy (cst p r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have hh "!v. r x = v ==> tro f ox oy (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_rebase_o: !y x m ys f p r z c U V Q ox oy. x = y ==> tro f ox oy (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> tro f ox oy (cst p r z c (stars (Pcons m (Pcons x ys)) U V)) Q
proof
  intro
  have e "x = y" { assumption }
  rewrite [e]; assumption
qed

theorem cs_seq_o: !k m xs f p r z c U V Q ox oy. (!t. t = pseq (pnth xs k) ==> tro f ox oy (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q) ==>
  tro f ox oy (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have hh "!t. t = pseq (pnth xs k) ==> tro f ox oy (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q" { assumption }
  have e "pset xs k (pwith (pnth xs k) (pseq (pnth xs k))) = xs" { rewrite [pwith_same, pset_same] }
  have t "tro f ox oy (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) (pseq (pnth xs k))))) U V)) Q" { apply hh "pseq (pnth xs k)"; simp [] }
  unfold_at t [e]; assumption
qed

theorem cs_namel_o: !x f p r z c A Q ox oy. (!v. v = r x ==> tro f ox oy (cst p r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro
  have hh "!v. v = r x ==> tro f ox oy (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_list_o: !ys m xs f p r z c U V Q ox oy. xs = ys ==> tro f ox oy (cst p r z c (stars (Pcons m ys) U V)) Q ==> tro f ox oy (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "xs = ys" { assumption }
  rewrite [e]; assumption
qed

theorem cs_bound_o: !k a n s xs f p r z c U V Q ox oy. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> (a + n < WORD ==> sq_len s = n ==> tro f ox oy (cst p r z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + n < WORD /\ sq_len s = n" >> { { intro; simp_at h3 []; apply h2 >> assumption } | assumption |  { intro; apply stars_bound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_mu_split3e_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_mu_split3_o "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_split3e_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_ro_split3_o "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_split3e_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_wmu_split3_o "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_mu_join3e_o: !x n a l e s1 s2 s3 m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_mu_join3_o "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_join3e_o: !x n a l e s1 s2 s3 m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_ro_join3_o "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_mu_join3s_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==> sq_len s = n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_mu_join3e_o "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join3s_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==> sq_len s = n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_ro_join3e_o "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_mu_join2s_o: !x n s l m ys f p r z c U V Q ox oy. l <= n ==> sq_len s = n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_mu_join2_o "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join2s_o: !x n s l m ys f p r z c U V Q ox oy. l <= n ==> sq_len s = n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_ro_join2_o "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_wbytese_o: !x k l w m ys f p r z c U V Q ox oy. 8 * k = l ==> (!t. tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Mu x l t) ys)) U V)) Q) ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have ee "l = 8 * k" { arith }
  unfold_at h2 [ee]
  apply cs_wbytes_o "x" "k" "w"
  assumption
qed

theorem cs_wmu_join3_o: !x n a l s1 s2 s3 m ys f p r z c U V Q ox oy. a + l <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_o "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply wmu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_join3e_o: !x n a l e s1 s2 s3 m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_wmu_join3_o "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_join3s_o: !x n s a l e m ys f p r z c U V Q ox oy. a + l = e ==> e <= n ==> sq_len s = n ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q ==>
  tro f ox oy (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_wmu_join3e_o "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_wlen_o: !k a n s xs f p r z c U V Q ox oy. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (sq_len s = n ==> tro f ox oy (cst p r z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_len s = n" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wlen "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_wbound_o: !k a n s xs f p r z c U V Q ox oy. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (a + 8 * n < WORD ==> tro f ox oy (cst p r z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + 8 * n < WORD" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wbound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_words_o: !f p r z c A Q ox oy. ((!y. r y < WORD) ==> tro f ox oy (cst p r z c A) Q) ==> tro f ox oy (cst p r z c A) Q
proof
  intro; unfold [tro_def]; intro
  have a "cst p r z c A s K D E" { assumption }
  have fs "fines s" { assumption }
  have w "!y. r y < WORD" {
    intro
    use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    unfold_at fs [se, fines_def, fine_def]
    unfold_at a [cst_def, se, regs_def]
    have er "x0 = r" { assumption }
    have ww "!y. x0 y < WORD" { assumption }
    use ww "y"; have g "x0 y < WORD" { assumption }; unfold_at g [er]; assumption }
  apply tro_at "f" "cst p r z c A" >> { { apply h1; assumption } | assumption }
qed

theorem cs_bytes_o: !k a n s xs f p r z c U V Q ox oy. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> ((!i. i < n ==> sq_at s i < 256) ==> tro f ox oy (cst p r z c (stars xs U V)) Q) ==> tro f ox oy (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_o "f" "p" "r" "z" "c" "stars xs U V" "Q" "!i. i < n ==> sq_at s i < 256" >> { assumption | { intro; apply stars_bytes "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

define obs_any (a:num -> num) (h:num -> num) (t:seq) (t1:seq) = T;

define obs_z (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) (L:(num -> num) -> seq -> seq) U V a h (t:seq) (Q:num -> (num -> num) -> seq -> bool) =
  Z U V a h (\v h1. Q v h1 (L a t));

theorem evs_oarm_fines: !f R W G (P:mach -> seq -> bool) s t. (!p. tame (f p)) ==> fines s ==> evs (oarm f R W) G P s t ==> evs (oarm f R W) G (\u x. P u x /\ fines u) s t
proof
  intro; apply evs_keep >> { assumption | {
    intro; have a "oarm f R W s' t' s1 (t1:seq)" { assumption }; unfold_at a [oarm_def]
    have e "s1 = step s' f R W" { assumption }
    use mach_cases "s'"
    have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have fs "fines s'" { assumption }
    rewrite [e, se, step_def]; apply go_fine >> { apply h1 | { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; unfold_at fs [se]; assumption } } } }
qed

theorem tro_callmid: !f p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> bool) (L:(num -> num) -> seq -> seq) ox.
  meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==> (!q. tame (f q)) ==> f p = Blr x ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  tro f ox (L (UPDATE r 30 (WADD p 4)) (lk (Blr x) r p ox)) (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post)
proof
  intro
  have mt "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc" { assumption }
  have tm "!q. tame (f q)" { assumption }
  have fp "f p = Blr x" { assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { assumption }
  unfold [tro_def]; intro
  have pm "rwperm R W D E" { assumption }
  have pre "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V) s K D E" { assumption }
  unfold_at pre [cst_def]
  have ek "K = (\i. T)" { assumption }
  have ps "mpc s = p" { assumption }
  have rg "regs s = r" { assumption }
  have st "stars (Pcons (Mu b n s0) (pcat ys ws)) U V D E (memory s)" { assumption }
  unfold_at st [stars_def, star_def, one_mu]
  have ed "D = cup D1 D2" { assumption }
  have ee "E = cup E1 E2" { assumption }
  have sp "seps D1 E1 D2 E2" { assumption }
  have rm "rep_mut U V b n s0 D1 E1 (memory s)" { assumption }
  have sw "stars (pcat ys ws) U V D2 E2 (memory s)" { assumption }
  have rm2 "rep_mut U V b n s0 D1 E1 (memory s)" { assumption }
  unfold_at rm2 [rep_mut_def, reads_def]
  have d1 "D1 = rng b n" { assumption }
  have e1 "E1 = nob" { assumption }
  have bw "b + n < WORD" { assumption }
  have ub "!i. i < n ==> U (b + i) /\ memory s (b + i) = sq_at s0 i" { assumption }
  have vb "!i. i < n ==> V (b + i)" { assumption }
  have fd2 "D2 = feet_d (pcat ys ws)" { apply stars_foot "pcat ys ws" "U" "V" "D2" "E2" "memory s"; assumption }
  have fe2 "E2 = feet_e (pcat ys ws)" { apply stars_feet_e "pcat ys ws" "U" "V" "D2" "E2" "memory s"; assumption }
  have sw2 "star (stars ys U V) (stars ws U V) D2 E2 (memory s)" { unfold_at sw [stars_pcat]; assumption }
  unfold_at sw2 [star_def]
  have ed2 "D2 = cup D1' D2'" { assumption }
  have ee2 "E2 = cup E1' E2'" { assumption }
  have sp2 "seps D1' E1' D2' E2'" { assumption }
  have sy "stars ys U V D1' E1' (memory s)" { assumption }
  have sws "stars ws U V D2' E2' (memory s)" { assumption }
  have fdy "D1' = feet_d ys" { apply stars_foot "ys" "U" "V" "D1'" "E1'" "memory s"; assumption }
  have fey "E1' = feet_e ys" { apply stars_feet_e "ys" "U" "V" "D1'" "E1'" "memory s"; assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have xp "x3 = p" { unfold_at ps [se, mpc_def]; assumption }
  have x0r "x0 = r" { unfold_at rg [se, regs_def]; assumption }
  have hx "memory s = x4" { rewrite [se, memory_def] }
  have stp "step s f R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { rewrite [se, step_def, xp, fp, go_def, x0r, rx] }
  have fs1 "fines (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)"
    { have a "fines (step s f R W)" { rewrite [se, step_def]; apply go_fine >> { apply tm | { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have b "fines s" { assumption }; unfold_at b [se]; assumption } } }
      unfold_at a [stp]; assumption }
  have r31 "UPDATE r 30 (WADD p 4) 31 = b + n" { have u "UPDATE r 30 (WADD p 4) 31 = r 31" { apply update_same; arith }; rewrite [u, rb] }
  have pd "!q. D q ==> R q /\ W q" { unfold_at pm [rwperm_def]; assumption }
  have pe "!q. E q ==> R q" { have pm2 "rwperm R W D E" { assumption }; unfold_at pm2 [rwperm_def]; assumption }
  have sp3 "seps D1 E1 D2 E2" { assumption }
  unfold_at sp3 [seps_def]
  have spd "!q. ~(D1 q /\ D2 q)" { assumption }
  have spe "!q. ~(D1 q /\ E2 q)" { assumption }
  have sp4 "seps D1' E1' D2' E2'" { assumption }
  unfold_at sp4 [seps_def]
  have spd2 "!q. ~(D1' q /\ D2' q)" { assumption }
  have spe2 "!q. ~(D1' q /\ E2' q)" { assumption }
  have hs "holds (stars (pcat ys ws) U V) x4" { unfold [holds_def]; exists "D2" "E2"; unfold_at sw [hx]; assumption }
  have zz "Z (\p. R p /\ ~(b + n <= p + n /\ p < b + n)) (\p. W p /\ ~(b + n <= p + n /\ p < b + n)) (UPDATE r 30 (WADD p 4)) x4 (\v h1. ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)"
    { apply ch >> { assumption
      | { intro; have dq "feet_d (pcat ys ws) q" { assumption }
          have d2q "D2 q" { rewrite [fd2]; assumption }
          have dd "D q" { rewrite [ed, cup_at]; right; assumption }
          have x "R q /\ W q" { apply pd; assumption }
          have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spd "q"; have z "D1 q /\ D2 q" { split >> assumption }; absurd }
          cases x; conjs >> assumption }
      | { intro; have eq "feet_e (pcat ys ws) q" { assumption }
          have e2q "E2 q" { rewrite [fe2]; assumption }
          have dd "E q" { rewrite [ee, cup_at]; right; assumption }
          have x "R q" { apply pe; assumption }
          have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spe "q"; have z "D1 q /\ E2 q" { split >> assumption }; absurd }
          split >> assumption } } }
  have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (lk (Blr x) r p ox)) (\u t1. c_leave arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 (t2:seq). t2 = L (UPDATE r 30 (WADD p 4)) (lk (Blr x) r p ox) /\ (?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) (c_result arm_std u) (c_mem arm_std u) t1 /\ (!q. ~c_own arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem arm_std u q = c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (lk (Blr x) r p ox)"
    { apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "lk (Blr x) r p ox" "\v h1 (t2:seq). t2 = L (UPDATE r 30 (WADD p 4)) (lk (Blr x) r p ox) /\ (?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold [stack_def]; rewrite [r31]; conjs
          { rewrite [rb]; assumption }
          { arith }
          { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } }
      | { rewrite [arm_std_parts, regs_def, memory_def, obs_z_def, r31]; simp []; unfold_at zz [rb]; assumption } } }
  simp_at run [arm_std_parts, regs_def, memory_def, r31]
  have run2 "evs (oarm f R W) (obs_any (UPDATE r 30 (WADD p 4)) x4 (lk (Blr x) r p ox)) (\u t1. ((mpc u = WADD p 4 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (t1 = L (UPDATE r 30 (WADD p 4)) (lk (Blr x) r p ox) /\ (?zs. (Post:num -> pieces -> bool) (regs u 0) zs /\ stars zs U V (feet_d ys) (feet_e ys) (memory u))) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ fines u) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (lk (Blr x) r p ox)"
    { apply evs_oarm_fines >> assumption }
  apply evs_rule2; conjs >> { simp | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) ox"; simp } | {
    intro; have a "oarm f R W s ox s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et0 "t1 = lk (f (mpc s)) (regs s) (mpc s) ox" { assumption }
    have et1 "t1 = lk (Blr x) r p ox" { rewrite [et0, ps, rg, fp] }
    rewrite [es1, et1, stp]
    apply evs_weak "oarm f R W" "obs_any (UPDATE r 30 (WADD p 4)) x4 (lk (Blr x) r p ox)" "\x:seq. T" "(\u t1. ((mpc u = WADD p 4 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (t1 = L (UPDATE r 30 (WADD p 4)) (lk (Blr x) r p ox) /\ (?zs. (Post:num -> pieces -> bool) (regs u 0) zs /\ stars zs U V (feet_d ys) (feet_e ys) (memory u))) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ fines u)" >> { { intro; simp [] } | assumption | {
      intro
      have ab "abi (regs s') (UPDATE r 30 (WADD p 4))" { assumption }
      have un "!q. ~(r 31 <= q + n /\ q < r 31) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory s' q = x4 q" { assumption }
      have szs "stars zs U V (feet_d ys) (feet_e ys) (memory s')" { assumption }
      have ky "kregs (UPDATE r 30 (WADD p 4)) (regs s') = regs s'" { apply kregs_abi; assumption }
      have out "!q. ~D q ==> memory s' q = x4 q"
        { intro; apply un
          { intro; have y "D q" { rewrite [ed, cup_at, d1, rng_at]; left; arith }; absurd }
          { intro; have y "D q" { rewrite [ed, cup_at, ed2, cup_at, fdy]; right; left; apply mw; assumption }; absurd } }
      conjs >> { assumption | {
        exists "K" "D" "E"
        conjs
        { unfold [cmid_def]; exists "regs s'" "zf s'" "cf s'" "zs" "sq_of n (\i. memory s' (b + i))"
          conjs
          { assumption }
          { simp [] }
          { unfold [cst_def]; rewrite [ky]; conjs
            { assumption } { assumption } { simp } { simp } { simp }
            { rewrite [stars_cons, one_mu]; unfold [star_def]; exists "D1" "E1" "D2" "E2"
              conjs
              { assumption } { assumption } { assumption }
              { unfold [rep_mut_def, reads_def]; conjs
                { assumption } { assumption } { simp [] } { assumption }
                { intro; split { have y "U (b + i) /\ memory s (b + i) = sq_at s0 i" { apply ub; assumption }; cases y; assumption } { rewrite [sq_at_of_if]; simp [h6] } }
                { assumption } }
              { rewrite [stars_pcat]; unfold [star_def]; exists "D1'" "E1'" "D2'" "E2'"
                conjs
                { assumption } { assumption } { assumption }
                { rewrite [fdy, fey]; assumption }
                { apply frame_mem_only "stars ws U V" "D2'" "E2'" "x4" "memory s'" >> { apply stars_onlyin | { unfold_at sws [hx]; assumption } | {
                    intro1; intro
                    have ww "D2' p' \/ E2' p'" { assumption }
                    apply un
                    { intro
                      have x "D1 p'" { rewrite [d1, rng_at]; arith }
                      cases ww
                      { have y "D2 p'" { rewrite [ed2, cup_at]; right; assumption }; use spd "p'"; have z "D1 p' /\ D2 p'" { split >> assumption }; absurd }
                      { have y "E2 p'" { rewrite [ee2, cup_at]; right; assumption }; use spe "p'"; have z "D1 p' /\ E2 p'" { split >> assumption }; absurd } }
                    { intro
                      have x "D1' p'" { rewrite [fdy]; apply mw; assumption }
                      cases ww
                      { use spd2 "p'"; have z "D1' p' /\ D2' p'" { split >> assumption }; absurd }
                      { use spe2 "p'"; have z "D1' p' /\ E2' p'" { split >> assumption }; absurd } } } } } } } } }
        { apply inside_refl }
        { rewrite [ek]; apply keeps_all; rewrite [hx]; assumption } } } } } } }
qed

theorem cs_call_o: !p1 f p x qc n M Z r z c b s0 ys ws U V Q (Post:num -> pieces -> bool) (L:(num -> num) -> seq -> seq) ox oy.
  f p = Blr x ==> WADD p 4 = p1 ==> meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> tro f (L (UPDATE r 30 p1) (lk (Blr x) r p ox)) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  tro f ox oy (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) Q
proof
  intro
  have e1 "WADD p 4 = p1" { assumption }
  have kk "!k z1 c1 zs s1. (Post:num -> pieces -> bool) (k 0) zs ==> sq_len s1 = n ==> tro f (L (UPDATE r 30 p1) (lk (Blr x) r p ox)) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { assumption }
  apply tro_seq "f" "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)" "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post" "Q" "ox" "L (UPDATE r 30 p1) (lk (Blr x) r p ox)" "oy"
  { have e2 "p1 = WADD p 4" { rewrite [e1] }; rewrite [e2]; apply tro_callmid "f" "p" "x" "qc" "n" "M" "Z" >> { assumption | { rewrite [e1]; assumption } } }
  { unfold [tro_def]; intro
    have m "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post s K D E" { assumption }
    unfold_at m [cmid_def, e1]
    have t "tro f (L (UPDATE r 30 p1) (lk (Blr x) r p ox)) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { apply kk >> assumption }
    apply tro_at "f" "cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)" "Q" >> assumption }
qed

theorem cs_callp_o: !ys ws (Post:num -> pieces -> bool) qc n M Z (L:(num -> num) -> seq -> seq) p1 x xs f p r z c b s0 U V Q ox oy.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets2 (oarm f) arm_std n M obs_any (obs_z Z L) qc ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> tro f (L (UPDATE r 30 p1) (lk (Blr x) r p ox)) oy (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  tro f ox oy (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) Q
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_call_o "p1" "f" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Q" "Post" "L" "ox" "oy" >> assumption
qed

theorem tro_meets2: !f q n M Z (Lk:(num -> num) -> seq -> seq) (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q.
  (!s0 G o. tro f o (Lk (regs s0) o) (P s0 G) (Q s0 G)) ==>
  (!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\
     Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==>
     ?K D E. P s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u K D E. Q s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)) ==>
  meets2 (oarm f) arm_std n M obs_any (obs_z Z Lk) q
proof
  intro
  have tr "!s0 G o. tro f o (Lk (regs s0) o) ((P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G) (Q s0 G)" { assumption }
  have en "!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==> ?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u K D E. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)" { assumption }
  unfold [meets2_def, arm_std_parts, obs_z_def]; intro
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 (Lk (regs s) t)) s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en; conjs >> assumption }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
  have e "evs (oarm f R W) (\x. T) (\u x. x = Lk (regs s) t /\ fines u /\ (?K1 D1 E1. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 (Lk (regs s) t)) u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t"
    { apply tro_at "f" "P s (\v h1. Q' v h1 (Lk (regs s) t))" "Q s (\v h1. Q' v h1 (Lk (regs s) t))" "t" "Lk (regs s) t" >> { apply tr | assumption } }
  apply evs_weak "oarm f R W" "\x:seq. T" "obs_any (regs s) (memory s) t" "\u x. x = Lk (regs s) t /\ fines u /\ (?K1 D1 E1. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 (Lk (regs s) t)) u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" >> { assumption | { intro; simp [obs_any_def] } | {
    intro
    have qq "(Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 (Lk (regs s) t)) s' K1 D1 E1" { assumption }
    have xx "mpc s' = regs s 30 /\ abi (regs s') (regs s) /\ Q' (regs s' 0) (memory s') (Lk (regs s) t)" { apply ex "s" "\v h1. Q' v h1 (Lk (regs s) t)" "s'" "K1" "D1" "E1"; assumption }
    have kp "keeps K D s s'" { assumption }; unfold_at kp [keeps_def]
    have km "!p. ~D p ==> memory s' p = memory s p" { assumption }
    have tt "t' = Lk (regs s) t" { assumption }
    cases xx; rewrite [tt]; conjs >> { assumption | { simp []; assumption } | {
      intro; apply km; intro; have y "(regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { apply dm; assumption }
      cases y { have x "regs s 31 <= p + n /\ p < regs s 31" { split >> assumption }; absurd } { absurd } } } } }
qed

theorem tro_fn: !f q n N M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (Lk:(num -> num) -> seq -> seq).
  (!r z c x U V G b cs fr o. B r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==>
     tro f o (Lk r o) (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (fpost r G)) ==>
  (!U V r h G. Z U V r h G ==> ?x. holds (stars (L r x) U V) h /\ B r x G) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets2 (oarm f) arm_std (n + 8 * N) M obs_any (obs_z Z Lk) q
proof
  intro
  have t1 "!r z c x U V G b cs fr o. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==> tro f o (Lk r o) (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) r x))) U V)) (fpost r G)" { assumption }
  have t2 "!U V r h G. Z U V r h G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  have m "meets2 (oarm f) arm_std (n + 8 * N) M obs_any (obs_z Z Lk) q" {
    apply tro_meets2 "f" "q" "n + 8 * N" "M" "Z" "Lk" "\s0 G s K D E. ?x U V b cs fr. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s0) x G /\ regs s0 31 = b + n + 8 * N /\ MOD (regs s0 31) 16 = 0 /\ regs s0 31 < WORD /\ sq_len cs = n /\ sq_len fr = N /\ cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V) s K D E" "\s0 G. fpost (regs s0) G"
    { intro1; intro1; intro1; unfold [tro_def]; intro
      apply tro_at "f" "cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V)" "fpost (regs s0) G" "o" "Lk (regs s0) o" >> { { apply t1 >> assumption } | assumption } }
    { intro
      have zz "Z (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (regs s) (memory s) G" { assumption }
      have fn "fine (regs s) (memory s)" { assumption }
      unfold_at fn [fine_def]
      have rw "!y. regs s y < WORD" { assumption }
      have hb "!q. memory s q < 256" { assumption }
      have sk "stack R W (regs s) (n + 8 * N)" { assumption }
      unfold_at sk [stack_def]
      have al "MOD (regs s 31) 16 = 0" { assumption }
      have le "n + 8 * N <= regs s 31" { assumption }
      have rs "!q. regs s 31 <= q + (n + 8 * N) /\ q < regs s 31 ==> R q /\ W q" { assumption }
      have tw "regs s 31 < WORD" { apply rw }
      have rr "!a. regs s 31 <= a + (n + 8 * N) /\ a < regs s 31 ==> R a" { intro; have y "R a /\ W a" { apply rs >> assumption }; cases y; assumption }
      have ww "!a. regs s 31 <= a + (n + 8 * N) /\ a < regs s 31 ==> W a" { intro; have y "R a /\ W a" { apply rs >> assumption }; cases y; assumption }
      obtain "?x. holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31))) (memory s) /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s) x G" { apply t2; assumption }
      have hh "holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31))) (memory s)" { assumption }
      unfold_at hh [holds_def]
      have st "stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) D E (memory s)" { assumption }
      have pm "(!p. D p ==> (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) p /\ (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) p) /\ (!p. E p ==> (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) p)" { apply stars_perm "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      simp_at pm []
      have pd "!p. D p ==> (R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) /\ W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { assumption }
      have pe "!p. E p ==> R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { assumption }
      have pdn "!p. D p ==> ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { intro1; intro; have y "(R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) /\ W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pd; assumption }; cases y; have z "regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" { split >> assumption }; absurd }
      have pen "!p. E p ==> ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { intro1; intro; have y "R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pe; assumption }; cases y; have z "regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" { split >> assumption }; absurd }
      have fd "D = feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x)" { apply stars_foot "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      have fe "E = feet_e ((L:(num -> num) -> 'a -> pieces) (regs s) x)" { apply stars_feet_e "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      have sg "stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) R W D E (memory s)" { apply stars_grow "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" >> { assumption | { simp [] } | { intro; simp [] } } }
      have sgi "D = feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x) /\ E = feet_e ((L:(num -> num) -> 'a -> pieces) (regs s) x) /\ all_ok ((L:(num -> num) -> 'a -> pieces) (regs s) x) R W (memory s) /\ spread ((L:(num -> num) -> 'a -> pieces) (regs s) x)" { unfold_at sg [stars_iff]; conjs >> assumption }
      have bb "regs s 31 = DIFF (regs s 31) (n + 8 * N) + n + 8 * N" { have d "regs s 31 = (n + 8 * N) + DIFF (regs s 31) (n + 8 * N)" { apply diff_spec; assumption }; arith }
      exists "\i:num. T" "feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x)))" "feet_e (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x)))"
      have big "stars (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) R W (feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x)))) (feet_e (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x)))) (memory s)"
        { rewrite [stars_iff]; conjs
          { simp }
          { simp }
          { rewrite [all_ok_def, pok_def]; conjs
            { simp [] }
            { unfold [reads_def]; conjs { arith } { intro; split { apply rr >> arith } { rewrite [sq_at_of_if]; simp [h1] } } }
            { intro; apply ww >> arith }
            { simp [] }
            { unfold [readq_def]; conjs { arith } { intro; apply rr >> arith } { intro; rewrite [sq_at_of_if]; simp [h1] } }
            { intro; apply ww >> arith }
            { cases sgi; assumption } }
          { rewrite [spread_def, sunders_def]; conjs
            { unfold [sunder_def, mutable_def, pbase_def, plen_def, afar_def]; simp []; intro; arith }
            { apply sunders_out "L (regs s) x" "Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))" "\p. regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" >> { { intro; have o "feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x) p \/ feet_e ((L:(num -> num) -> 'a -> pieces) (regs s) x) p" { assumption }; have z "regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" { split >> assumption }; cases o { have dp "D p" { rewrite [fd]; assumption }; have n0 "~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pdn; assumption }; absurd } { have ep "E p" { rewrite [fe]; assumption }; have n0 "~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pen; assumption }; absurd } } | { simp [mutable_def] } | { unfold [rng_at, pbase_def, plen_def]; intro; split >> arith } } }
            { apply sunders_out "L (regs s) x" "Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))" "\p. regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" >> { { intro; have o "feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x) p \/ feet_e ((L:(num -> num) -> 'a -> pieces) (regs s) x) p" { assumption }; have z "regs s 31 <= p + (n + 8 * N) /\ p < regs s 31" { split >> assumption }; cases o { have dp "D p" { rewrite [fd]; assumption }; have n0 "~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pdn; assumption }; absurd } { have ep "E p" { rewrite [fe]; assumption }; have n0 "~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" { apply pen; assumption }; absurd } } | { simp [mutable_def] } | { unfold [rng_at, pbase_def, plen_def]; intro; split >> arith } } }
            { cases sgi; assumption } } }
      conjs
      { exists "x" "R" "W" "DIFF (regs s 31) (n + 8 * N)" "sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i))" "sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i))"
        conjs >> { assumption | { simp [] } | { unfold [cst_def]; conjs >> { assumption | simp } } } }
      { have sp "(!p. feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p ==> R p /\ W p) /\ (!p. feet_e (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p ==> R p)" { apply_some stars_perm >> assumption }
        unfold [rwperm_def]; assumption }
      { intro; have dp "feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p" { assumption }
        have d2 "(DIFF (regs s 31) (n + 8 * N) <= p /\ p < DIFF (regs s 31) (n + 8 * N) + n + 8 * N) \/ feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x) p" { apply fn_feet "DIFF (regs s 31) (n + 8 * N)" "n" "sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i))" "N" "sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i))"; assumption }
        cases d2 { left; split >> arith } { right; apply t3 "regs s" "x"; assumption } } }
    { intro; have y "fpost (regs s) G u K D E" { assumption }; unfold_at y [fpost_def]; conjs >> assumption } }
  assumption
qed

theorem far_o: !f q k n M Z (L:(num -> num) -> seq -> seq). installed (Cons (Branch k) Nil) f q /\ q + k < WORD /\
  meets2 (oarm f) arm_std n M obs_any (obs_z Z L) (q + k) ==> meets2 (oarm f) arm_std n M obs_any (obs_z Z (\a o. L a (SCons q o))) q
proof
  intro
  have ins "installed (Cons (Branch k) Nil) f q" { assumption }
  unfold_at ins [installed_def]
  have i1 "f q = Branch k" { assumption }
  have m "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) (q + k)" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  have en "mpc s = q" { assumption }
  have fn "fine (regs s) (memory s)" { assumption }
  have rm "stack R W (regs s) n" { assumption }
  have zz "obs_z Z (\a o. L a (SCons q o)) (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have xq "x3 = q" { unfold_at en [se, mpc_def]; assumption }
  have w "WADD q k = q + k" { apply wadd_small { simp } { assumption } }
  have st "step s f R W = Mach x0 x1 x2 (q + k) x4 x5 x6" { rewrite [se, step_def, xq, i1, go_def, w] }
  have rs "regs s = x0" { rewrite [se, regs_def] }
  have ms "memory s = x4" { rewrite [se, memory_def] }
  have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) (c_mem arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) (SCons q t)) (\u t1. c_leave arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) n p /\ ~M (c_args arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) p ==> c_mem arm_std u p = c_mem arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) p)) (Mach x0 x1 x2 (q + k) x4 x5 x6) (SCons q t)"
    { apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "q + k" "R" "W" "Mach x0 x1 x2 (q + k) x4 x5 x6" "SCons q t" "Q" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; unfold_at fn [rs, ms]; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold_at rm [rs]; assumption }
      | { rewrite [arm_std_parts, regs_def, memory_def]; unfold_at zz [rs, ms, obs_z_def]; unfold [obs_z_def]; assumption } } }
  simp_at run [arm_std_parts, regs_def, memory_def]
  apply evs_rule2; conjs >> { { simp [obs_any_def] } | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) t"; simp } | {
    intro; have a "oarm f R W s t s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et0 "t1 = lk (f (mpc s)) (regs s) (mpc s) t" { assumption }
    have et1 "t1 = SCons q t" { rewrite [et0, en, i1, lk_def, la_def] }
    rewrite [es1, et1, st, rs, ms]
    apply evs_weak "oarm f R W" "obs_any x0 x4 (SCons q t)" "obs_any x0 x4 t" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> memory u p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | { intro; conjs >> assumption } } } }
qed

theorem evs_ostep: !f R W (G:seq -> bool) (P:mach -> seq -> bool) s t. G t ==>
  evs (oarm f R W) G P (step s f R W) (lk (f (mpc s)) (regs s) (mpc s) t) ==> evs (oarm f R W) G P s t
proof
  intro
  apply evs_rule2; conjs >> { assumption | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) t"; simp } | {
    intro; have a "oarm f R W s t s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et1 "t1 = lk (f (mpc s)) (regs s) (mpc s) t" { assumption }
    rewrite [es1, et1]; assumption } }
qed

theorem deeper_o: !f q n m M Z (L:(num -> num) -> seq -> seq). meets2 (oarm f) arm_std n M obs_any (obs_z Z L) q /\ n <= m /\ grows Z ==>
  meets2 (oarm f) arm_std m M obs_any (obs_z Z L) q
proof
  intro
  have mt "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) q" { assumption }
  have le "n <= m" { assumption }
  have gr "grows Z" { assumption }
  unfold_at gr [grows_def]
  have g2 "!U V U1 V1 r h Q. Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  have sk "stack R W (regs s) m" { assumption }
  unfold_at sk [stack_def]
  have al "MOD (regs s 31) 16 = 0" { assumption }
  have lm "m <= regs s 31" { assumption }
  have rs "!q. regs s 31 <= q + m /\ q < regs s 31 ==> R q /\ W q" { assumption }
  have zz "obs_z Z L (\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  unfold_at zz [obs_z_def]
  have z2 "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) (\v h1. Q v h1 (L (regs s) t))"
    { apply g2 "\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)"; conjs >> { assumption | { intro; simp []; intro; have y "regs s 31 <= q' + m /\ q' < regs s 31" { split >> arith }; absurd } } }
  have run "evs (oarm f R W) (obs_any (c_args arm_std s) (c_mem arm_std s) t) (\u t1. c_leave arm_std s u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std s n p /\ ~M (c_args arm_std s) p ==> c_mem arm_std u p = c_mem arm_std s p)) s t"
    { apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "q" "R" "W" "s" "t" "Q" >> { assumption
      | { simp [arm_std_parts]; conjs >> assumption }
      | { simp [arm_std_parts]; unfold [stack_def]; conjs >> { assumption | arith | { intro; apply rs; arith } } }
      | { simp [arm_std_parts]; unfold [obs_z_def]; assumption } } }
  simp_at run [arm_std_parts]
  apply evs_weak "oarm f R W" "obs_any (regs s) (memory s) t" "obs_any (regs s) (memory s) t" "\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~M (regs s) p ==> memory u p = memory s p)" >> { { intro; assumption } | assumption | {
    intro
    have fr "!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~M (regs s) p ==> memory s' p = memory s p" { assumption }
    conjs >> { assumption | { intro1; intro; apply fr { intro; have y "regs s 31 <= p + m /\ p < regs s 31" { split >> arith }; absurd } { assumption } } } } }
qed

theorem pick_o: !f q s n M1 M2 Z Y (L1:(num -> num) -> seq -> seq) (L2:(num -> num) -> seq -> seq).
  selector s f q /\ q + 12 + s < WORD /\
  meets2 (oarm f) arm_std n M1 obs_any (obs_z Z L1) (q + 12) /\ meets2 (oarm f) arm_std n M2 obs_any (obs_z Y L2) (q + 12 + s) ==>
  meets2 (oarm f) arm_std n (pickm M1 M2) obs_any (obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))))) q
proof
  intro
  have code "selector s f q" { assumption }
  unfold_at code [selector_def, installed_def]
  have i1 "f q = Cbz 7 12" { assumption }
  have e2 "q + 4 + 4 = q + 8" { arith }
  have i2 "f (q + 4) = Subi 7 7 1" { assumption }
  have i3a "f (q + 4 + 4) = Branch (4 + s)" { assumption }
  unfold_at i3a [e2]
  have i3 "f (q + 8) = Branch (4 + s)" { assumption }
  have mz "meets2 (oarm f) arm_std n M1 obs_any (obs_z Z L1) (q + 12)" { assumption }
  have my "meets2 (oarm f) arm_std n M2 obs_any (obs_z Y L2) (q + 12 + s)" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  use mach_cases "s'"
  have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s' = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s') (memory s')" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s') n" { assumption }; unfold_at a [se, regs_def]; assumption }
  have pk "obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o))))) (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have a "obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o))))) (\p. R p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (\p. W p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (regs s') (memory s') t Q" { assumption }
      unfold_at a [se, regs_def, memory_def]; assumption }
  unfold_at pk [obs_z_def, pick_def]
  have pk2 "(x0 7 = 0 /\ Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))) \/ (~(x0 7 = 0) /\ Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t)))" { assumption }
  have words "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  rewrite [se, regs_def, memory_def, pq]
  cases "x0 7 = 0"
  { have zero "x0 7 = 0" { assumption }
    have pz "pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t = L1 x0 (SCons q t)" { simp [pickl_def, zero] }
    have zz0 "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))" { cases pk2 { assumption } { absurd } }
    unfold_at zz0 [pz]
    have zz "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (L1 x0 (SCons q t)))" { assumption }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, i1, go_def, zero, w]; simp }
    have l1 "lk (f q) x0 q t = SCons q t" { rewrite [i1, lk_def, la_def] }
    have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (SCons q t)) (\u t1. c_leave arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) n p /\ ~M1 (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) p ==> c_mem arm_std u p = c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) (SCons q t)"
      { apply meets2_at "oarm f" "arm_std" "n" "M1" "obs_any" "obs_z Z L1" "q + 12" "R" "W" "Mach x0 x1 x2 (q + 12) x4 x5 x6" "SCons q t" "Q" >> { assumption
        | { simp [arm_std_parts, mpc_def, regs_def, memory_def]; assumption }
        | { simp [arm_std_parts, regs_def]; assumption }
        | { simp [arm_std_parts, regs_def, memory_def, obs_z_def]; assumption } } }
    simp_at run [arm_std_parts, regs_def, memory_def]
    apply evs_ostep >> { { simp [obs_any_def] } | {
      rewrite [mpc_def, regs_def, s1, l1]
      apply evs_weak "oarm f R W" "obs_any x0 x4 (SCons q t)" "obs_any x0 x4 t" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory u p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | {
        intro
        have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory s'' p = x4 p" { assumption }
        conjs >> { assumption | { intro1; intro; apply fr { assumption } { intro; have no "~pickm M1 M2 x0 p" { assumption }; simp_at no [pickm_def, zero] } } } } } } }
  }
  { have nf "~(x0 7 = 0)" { assumption }
    have one "1 <= x0 7" { note zo zero_or_more "x0 7"; cases zo { absurd } { assumption } }
    note dd diff_spec "x0 7" "1"
    note r7 words "7"
    have sub "WSUB (x0 7) 1 = DIFF (x0 7) 1" { apply wsub_small { arith } { assumption } }
    have dl "DIFF (x0 7) 1 < WORD" { arith }
    clear dd
    have pz "pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t = L2 (UPDATE x0 7 (DIFF (x0 7) 1)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))" { simp [pickl_def, nf] }
    have yy0 "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))" { cases pk2 { absurd } { assumption } }
    unfold_at yy0 [pz]
    have yy "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (L2 (UPDATE x0 7 (DIFF (x0 7) 1)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))))" { assumption }
    obtain "?u. u = UPDATE x0 7 (DIFF (x0 7) 1)" { exists "UPDATE x0 7 (DIFF (x0 7) 1)"; simp }
    have ud "u = UPDATE x0 7 (DIFF (x0 7) 1)" { assumption }
    have back "UPDATE x0 7 (DIFF (x0 7) 1) = u" { rewrite [ud] }
    unfold_at yy [back]
    have uo "!y. ~(y = 7) ==> u y = x0 y" { intro; rewrite [ud]; apply update_same; assumption }
    have u31 "u 31 = x0 31" { apply uo; simp }
    have u30 "u 30 = x0 30" { apply uo; simp }
    have fu "fine u x4"
      { unfold_at fn [fine_def]; unfold [fine_def]; split
        { intro; cases "y = 7"
          { have e "y = 7" { assumption }; rewrite [e, ud, update_at]; assumption }
          { note e uo "y"; rewrite [e]; apply words } }
        { assumption } }
    have su "stack R W u n" { unfold_at st [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
    have abu "abi u x0" { rewrite [ud]; apply abi_upd; arith }
    clear ud
    have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
    have w3 "WADD (q + 8) (4 + s) = q + 12 + s" { apply wadd_small { arith } { assumption } }
    have no "x0 7 = 0 <=> F" { split { intro; absurd } { intro; absurd } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 4) x4 x5 x6" { rewrite [step_def, i1, go_def, no, cond_false, w1] }
    have s2 "step (Mach x0 x1 x2 (q + 4) x4 x5 x6) f R W = Mach u x1 x2 (q + 8) x4 x5 x6" { rewrite [step_def, i2, go_def, sub, back, w2] }
    have s3 "step (Mach u x1 x2 (q + 8) x4 x5 x6) f R W = Mach u x1 x2 (q + 12 + s) x4 x5 x6" { rewrite [step_def, i3, go_def, w3] }
    have l1 "lk (f q) x0 q t = SCons q t" { rewrite [i1, lk_def, la_def] }
    have l2 "lk (f (q + 4)) x0 (q + 4) (SCons q t) = SCons (q + 4) (SCons q t)" { rewrite [i2, lk_def, la_def] }
    have l3 "lk (f (q + 8)) u (q + 8) (SCons (q + 4) (SCons q t)) = SCons (q + 8) (SCons (q + 4) (SCons q t))" { rewrite [i3, lk_def, la_def] }
    have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))) (\v t1. c_leave arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) v /\ Q (c_result arm_std v) (c_mem arm_std v) t1 /\ (!p. ~c_own arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) n p /\ ~M2 (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) p ==> c_mem arm_std v p = c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (SCons (q + 8) (SCons (q + 4) (SCons q t)))"
      { apply meets2_at "oarm f" "arm_std" "n" "M2" "obs_any" "obs_z Y L2" "q + 12 + s" "R" "W" "Mach u x1 x2 (q + 12 + s) x4 x5 x6" "SCons (q + 8) (SCons (q + 4) (SCons q t))" "Q" >> { assumption
        | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; conjs >> { assumption | arith } }
        | { rewrite [arm_std_parts, regs_def]; assumption }
        | { rewrite [arm_std_parts, regs_def, memory_def, obs_z_def, u31]; assumption } } }
    unfold_at run [arm_std_parts, regs_def, memory_def]
    have run2 "evs (oarm f R W) (obs_any u x4 (SCons (q + 8) (SCons (q + 4) (SCons q t)))) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (SCons (q + 8) (SCons (q + 4) (SCons q t)))" { assumption }
    apply evs_ostep >> { { simp [obs_any_def] } | {
      rewrite [mpc_def, regs_def, s1, l1]
      apply evs_ostep >> { { simp [obs_any_def] } | {
        rewrite [mpc_def, regs_def, s2, l2]
        apply evs_ostep >> { { simp [obs_any_def] } | {
          rewrite [mpc_def, regs_def, s3, l3]
          apply evs_weak "oarm f R W" "obs_any u x4 (SCons (q + 8) (SCons (q + 4) (SCons q t)))" "obs_any x0 x4 t" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | {
            intro
            have pc "mpc s'' = u 30" { assumption }
            have fr "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory s'' p = x4 p" { assumption }
            conjs
            { rewrite [pc, u30] }
            { apply abi_link "regs s''" "u" "x0" >> assumption }
            { assumption }
            { intro1; intro; apply fr { rewrite [u31]; assumption } { intro; have np "~pickm M1 M2 x0 p" { assumption }; have yes "pickm M1 M2 x0 p" { unfold [pickm_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } } } } } } } } }
  }
qed

theorem obs_depth: !n m N C M A Z q. meets2 N C n M A Z q ==> n = m ==> meets2 N C m M A Z q
proof
  intro
  have e "m = n" { simp [h2] }
  rewrite [e]; assumption
qed
