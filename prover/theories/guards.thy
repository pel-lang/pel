define rperm (lim0:num -> bool) (R:num -> bool) (W:num -> bool) (D:num -> bool) (E:num -> bool) =
  (rwperm (cup R W) W D E /\ (!p. lim0 p ==> W p ==> R p));

theorem rperm_inside: !lim0 R W D E K1 D1 E1 K. rperm lim0 R W D E ==> inside K1 D1 E1 K D E ==> rperm lim0 R W D1 E1
proof
  intro; unfold_at h1 [rperm_def]; unfold [rperm_def]
  split { apply perm_inside "cup R W" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption } { assumption }
qed

theorem rperm_read: !lim0 R W D E p. rperm lim0 R W D E ==> lim0 p ==> D p \/ E p ==> R p
proof
  intro; unfold_at h1 [rperm_def]; have a "!q. lim0 q ==> W q ==> R q" { assumption }
  have b "cup R W p" { apply perm_read "cup R W" "W" "D" "E" >> assumption }
  have e "R p \/ W p" { unfold_at b [cup_at]; assumption }
  cases e { assumption } { apply a >> assumption }
qed

theorem rperm_write: !lim0 R W D E p. rperm lim0 R W D E ==> D p ==> W p
proof
  intro; unfold_at h1 [rperm_def]; apply perm_write "cup R W" "W" "D" "E" >> assumption
qed

define rtri (f:num -> instr) (lim0:num -> bool) (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !R W s (t:elog) K D E. fines s /\ P s K D E /\ rperm lim0 R W D E ==>
    evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t;

theorem tri_step_r: !f P Q lim0. (!R W s K D E. fines s /\ P s K D E /\ rperm lim0 R W D E ==>
    fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))) ==> rtri f lim0 P Q
proof
  intro; unfold [rtri_def]; intro
  have st "fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))" { apply h1; conjs >> assumption }
  apply evs_rule2; conjs >> { { unfold [canstep_def, arm_def]; exists "step s f R W" "t"; simp } | {
    intro; have a "arm f R W s (t:elog) s1 t1" { assumption }; unfold_at a [arm_def]
    have e1 "s1 = step s f R W" { assumption }
    have e2 "t1 = (t:elog)" { assumption }
    rewrite [e1, e2]; apply evs_rule1; simp []; cases st; conjs >> assumption } }
qed

theorem tri_skip_r: !f P lim0. rtri f lim0 P P
proof
  intro; unfold [rtri_def]; intro; apply evs_rule1 >> { assumption | simp | { exists "K" "D" "E"; conjs >> { assumption | apply inside_refl | apply keeps_refl } } }
qed

theorem tri_at_r: !lim0 f P Q R W s (t:elog) K D E. rtri f lim0 P Q ==> fines s ==> P s K D E ==> rperm lim0 R W D E ==>
  evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t
proof
  intro; unfold_at h1 [rtri_def]; apply h1; conjs >> assumption
qed

theorem tri_post_r: !f P Q Q1 lim0. rtri f lim0 P Q ==>
  (!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E) ==> rtri f lim0 P Q1
proof
  intro; have b "!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E" { assumption }
  unfold [rtri_def]; intro
  have e "evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t"
    { apply tri_at_r "lim0" "f" "P" >> assumption }
  apply evs_weak "arm f R W" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
    >> { assumption | { intro; assumption } | {
      intro
      obtain "?K2 D2 E2. Q1 s' K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1" { apply b; assumption }
      conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption } } } } } }
qed

theorem tri_pre_r: !f P P1 Q lim0. rtri f lim0 P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> rtri f lim0 P1 Q
proof
  intro; have b "!s K D E. P1 s K D E ==> P s K D E" { assumption }
  unfold [rtri_def]; intro; apply tri_at_r "lim0" "f" "P" >> { assumption | { apply b; assumption } }
qed

theorem tri_conseq_r: !f P Q P1 Q1 lim0. rtri f lim0 P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> (!u K D E. Q u K D E ==> Q1 u K D E) ==> rtri f lim0 P1 Q1
proof
  intro; apply tri_post_r "f" "P1" "Q"
  { apply tri_pre_r "f" "P" >> assumption }
  { intro; exists "K" "D" "E"; conjs >> { { apply h3; assumption } | apply inside_refl } }
qed

theorem tri_seq_r: !f P Q S lim0. rtri f lim0 P Q ==> rtri f lim0 Q S ==> rtri f lim0 P S
proof
  intro; have b "rtri f lim0 Q S" { assumption }
  unfold [rtri_def]; intro
  apply evs_seq "arm f R W" "\x. x = t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
  { apply tri_at_r "lim0" "f" "P" >> assumption }
  { intro
    have tt "t1 = (t:elog)" { assumption }
    have pm "rperm lim0 R W D1 E1" { apply rperm_inside "lim0" "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
    have ins "inside K1 D1 E1 K D E" { assumption }
    have kp "keeps K D s s1" { assumption }
    have e "evs (arm f R W) (\x. x = t1) (\u x. x = t1 /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)) s1 t1"
      { apply tri_at_r "lim0" "f" "Q" >> assumption }
    unfold_at e [tt]; rewrite [tt]
    apply evs_weak "arm f R W" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)"
      >> { assumption | { intro; assumption } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "s1" >> assumption } } } } } } }
qed

theorem tri_or_r: !f P1 P2 Q lim0. rtri f lim0 P1 Q ==> rtri f lim0 P2 Q ==> rtri f lim0 (sor P1 P2) Q
proof
  intro; unfold [rtri_def]; intro; have o "P1 s K D E \/ P2 s K D E" { have x "sor P1 P2 s K D E" { assumption }; unfold_at x [sor_def]; assumption }
  cases o
  { apply tri_at_r "lim0" "f" "P1" >> assumption }
  { apply tri_at_r "lim0" "f" "P2" >> assumption }
qed

theorem tri_or2_r: !f P1 P2 Q1 Q2 lim0. rtri f lim0 P1 Q1 ==> rtri f lim0 P2 Q2 ==> rtri f lim0 (sor P1 P2) (sor Q1 Q2)
proof
  intro; apply tri_or_r
  { apply tri_conseq_r "f" "P1" "Q1" >> { assumption | { intro; assumption } | { intro; unfold [sor_def]; left; assumption } } }
  { apply tri_conseq_r "f" "P2" "Q2" >> { assumption | { intro; assumption } | { intro; unfold [sor_def]; right; assumption } } }
qed

theorem tri_ex_r: !f (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q lim0. (!x. rtri f lim0 (P x) Q) ==> rtri f lim0 (sex P) Q
proof
  intro; unfold [rtri_def]; intro; obtain "?x. (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) x s K D E" { have o "sex (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E" { assumption }; unfold_at o [sex_def]; exists "x"; assumption }
  apply tri_at_r "lim0" "f" "P x" >> { assumption | apply h1 }
qed

theorem tri_loop_r: !f I Q (m:mach -> num) lim0. (!n. rtri f lim0 (\s K D E. I s K D E /\ m s = n) (sor Q (\u K D E. I u K D E /\ m u < n))) ==> rtri f lim0 I Q
proof
  intro
  have body "!n. rtri f lim0 (\s K D E. I s K D E /\ (m:mach -> num) s = n) (sor Q (\u K D E. I u K D E /\ m u < n))" { assumption }
  have all "!n. rtri f lim0 (\s K D E. I s K D E /\ (m:mach -> num) s = n) Q"
    { apply measure_induct "\n:num. n"; intro
      have ih "!y. y < x ==> rtri f lim0 (\s K D E. I s K D E /\ (m:mach -> num) s = y) Q" { intro; apply h2; simp []; assumption }
      apply tri_seq_r "f" "\s K D E. I s K D E /\ (m:mach -> num) s = x" "sor Q (\u K D E. I u K D E /\ (m:mach -> num) u < x)"
      { apply body }
      { apply tri_or_r
        { apply tri_skip_r }
        { unfold [rtri_def]; intro
          have lt "(m:mach -> num) s < x" { assumption }
          apply tri_at_r "lim0" "f" "\s1 K1 D1 E1. I s1 K1 D1 E1 /\ (m:mach -> num) s1 = m s" >> { { apply ih; assumption } | assumption | { simp []; assumption } } } } }
  unfold [rtri_def]; intro
  apply tri_at_r "lim0" "f" "\s1 K1 D1 E1. I s1 K1 D1 E1 /\ (m:mach -> num) s1 = m s" >> { apply all | assumption | { simp []; assumption } }
qed

theorem tri_go_r: !f p i P Q lim0. f p = i ==> (!s K D E. P s K D E ==> mpc s = p) ==>
  (!R W ra za ca ha K D E nfa vfa. fine ra ha /\ P (Mach ra za ca p ha nfa vfa) K D E /\ rperm lim0 R W D E ==>
    fines (go i R W ra za ca p ha nfa vfa) /\ (?K1 D1 E1. Q (go i R W ra za ca p ha nfa vfa) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D (Mach ra za ca p ha nfa vfa) (go i R W ra za ca p ha nfa vfa))) ==>
  rtri f lim0 P Q
proof
  intro; apply tri_step_r; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pp "mpc s = p" { apply h2 "s" "K" "D" "E"; assumption }
  have xp "x3 = p" { unfold_at pp [se, mpc_def]; assumption }
  have st "step s f R W = go i R W x0 x1 x2 p x4 x5 x6" { rewrite [se, step_def, xp, h1] }
  have fn "fine x0 x4" { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have a "fines s" { assumption }; unfold_at a [se]; assumption }
  rewrite [st]; rewrite [se]; rewrite [xp]
  apply h3 >> { assumption | { have a "P s K D E" { assumption }; unfold_at a [se, xp]; assumption } }
qed

theorem cst_go_r: !f p i r z c A p1 r1 z1 c1 A1 Q lim0. f p = i ==> tame i ==>
  ((!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rperm lim0 R W D E ==>
    ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)) ==>
  rtri f lim0 (cst p1 r1 z1 c1 A1) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have gg "(!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rperm lim0 R W D E ==> ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)" { assumption }
  apply tri_seq_r "f" "cst p r z c A" "cst p1 r1 z1 c1 A1" "Q" >> { assumption | {
  apply tri_go_r "f" "p" "i" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
    intro
    have a "cst p r z c A (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    obtain "?h1 nf1 vf1. go i R W r z c p ha nfa vfa = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { apply gg >> assumption }
    have g "go i R W r z c p ha nfa vfa = Mach r1 z1 c1 p1 h1 nf1 vf1" { assumption }
    have out "!q. ~D q ==> h1 q = ha q" { assumption }
    have fs "fines (go i R W r z c p ha nfa vfa)" { apply go_fine; conjs >> { assumption | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { unfold [cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; intro; apply out; assumption } } } } } }
qed

theorem cs_movz_r: !v p1 f p d n r z c A Q lim0. f p = Movz d n ==> n < WORD ==> WADD p 4 = p1 ==> (n) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Movz d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { unfold [tame_def]; assumption } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mov_r: !v p1 f p d n r z c A Q lim0. f p = Mov d n ==> WADD p 4 = p1 ==> (r n) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Mov d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_add_r: !v p1 f p d n m r z c A Q lim0. f p = Add d n m ==> WADD p 4 = p1 ==> (WADD (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Add d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_sub_r: !v p1 f p d n m r z c A Q lim0. f p = Sub d n m ==> WADD p 4 = p1 ==> (WSUB (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Sub d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mul_r: !v p1 f p d n m r z c A Q lim0. f p = Mul d n m ==> WADD p 4 = p1 ==> (WMUL (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Mul d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_udiv_r: !v p1 f p d n m r z c A Q lim0. f p = Udiv d n m ==> WADD p 4 = p1 ==> (WDIV (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Udiv d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_andx_r: !v p1 f p d n m r z c A Q lim0. f p = Andx d n m ==> WADD p 4 = p1 ==> (BAND (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Andx d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_orr_r: !v p1 f p d n m r z c A Q lim0. f p = Orr d n m ==> WADD p 4 = p1 ==> (BOR (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Orr d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_eor_r: !v p1 f p d n m r z c A Q lim0. f p = Eor d n m ==> WADD p 4 = p1 ==> (BXOR (r n) (r m)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Eor d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_lsr8_r: !v p1 f p d n r z c A Q lim0. f p = Lsr8 d n ==> WADD p 4 = p1 ==> (DIV (r n) 256) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Lsr8 d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addi_r: !v p1 f p d n k r z c A Q lim0. f p = Addi d n k ==> WADD p 4 = p1 ==> (WADD (r n) k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Addi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subi_r: !v p1 f p d n k r z c A Q lim0. f p = Subi d n k ==> WADD p 4 = p1 ==> (WSUB (r n) k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Subi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_spadd_r: !v p1 f p d k r z c A Q lim0. f p = Spadd d k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Spadd d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_adr_r: !v p1 f p d k r z c A Q lim0. f p = Adr d k ==> WADD p 4 = p1 ==> (WADD p k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Adr d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subsp_r: !v p1 f p k r z c A Q lim0. f p = Subsp k ==> WADD p 4 = p1 ==> (WSUB (r 31) k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r 31 v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Subsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addsp_r: !v p1 f p k r z c A Q lim0. f p = Addsp k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  rtri f lim0 (cst p1 (UPDATE r 31 v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Addsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cseteq_r: !v p1 f p d r z c A Q lim0. f p = CsetEq d ==> WADD p 4 = p1 ==> (if z then 1 else 0) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "CsetEq d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_csetlo_r: !v p1 f p d r z c A Q lim0. f p = CsetLo d ==> WADD p 4 = p1 ==> (if c then 0 else 1) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "CsetLo d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cmp_r: !z1 c1 p1 f p n m r z c A Q lim0. f p = Cmp n m ==> WADD p 4 = p1 ==> ((r n = r m) <=> z1) ==> ((r m <= r n) <=> c1) ==>
  rtri f lim0 (cst p1 r z1 c1 A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Cmp n m" "r" "z" "c" "A" "p1" "r" "z1" "c1" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def, h2, h3, h4]; simp [] } }
qed

theorem cs_branch_r: !pt f p k r z c A Q lim0. f p = Branch k ==> WADD p k = pt ==>
  rtri f lim0 (cst pt r z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Branch k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [] } }
qed

theorem cs_beq_r: !p1 pt f p k r z c A Q lim0. f p = Ext (Bcond 0 k) ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> rtri f lim0 (cst pt r z c A) Q) ==> (~z ==> rtri f lim0 (cst p1 r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go_r "f" "p" "Ext (Bcond 0 k)" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; simp [go_def, ago_def, aholds_def, h3, zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go_r "f" "p" "Ext (Bcond 0 k)" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; simp [go_def, ago_def, aholds_def, h2, zz] } | { apply h5; assumption } } }
qed

theorem cs_bne_r: !p1 pt f p k r z c A Q lim0. f p = Bne k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> rtri f lim0 (cst p1 r z c A) Q) ==> (~z ==> rtri f lim0 (cst pt r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go_r "f" "p" "Bne k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go_r "f" "p" "Bne k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_blo_r: !p1 pt f p k r z c A Q lim0. f p = Blo k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> rtri f lim0 (cst p1 r z c A) Q) ==> (~c ==> rtri f lim0 (cst pt r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go_r "f" "p" "Blo k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go_r "f" "p" "Blo k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_bhs_r: !p1 pt f p k r z c A Q lim0. f p = Bhs k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> rtri f lim0 (cst pt r z c A) Q) ==> (~c ==> rtri f lim0 (cst p1 r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go_r "f" "p" "Bhs k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go_r "f" "p" "Bhs k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_cbz_r: !p1 pt f p n k r z c A Q lim0. f p = Cbz n k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (r n = 0 ==> rtri f lim0 (cst pt r z c A) Q) ==> (~(r n = 0) ==> rtri f lim0 (cst p1 r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  cases "r n = 0"
  { have zz "r n = 0" { assumption }
    apply cst_go_r "f" "p" "Cbz n k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(r n = 0)" { assumption }
    apply cst_go_r "f" "p" "Cbz n k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_ret_r: !f p r z c A Q lim0. f p = Ret ==> (!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E) ==>
  rtri f lim0 (cst p r z c A) Q
proof
  intro
  have qq "!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E" { assumption }
  apply tri_go_r "f" "p" "Ret" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
    intro
    have a "cst p r z c A (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    have fs "fines (go Ret R W r z c p ha nfa vfa)" { apply go_fine; conjs >> { simp [tame_def] | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [go_def]; exists "K" "D" "E"
      conjs
      { rewrite [ek]; apply qq >> assumption }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; intro; simp [] } } } }
qed

theorem cs_ldrb0_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==> lim0 (a + i) ==>
  rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_r "f" "p" "Ldrb t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | arith } }
    have rr "R (a + i)" { apply rperm_read "lim0" "R" "W" "D" "E" >> { assumption | { cases rd; assumption } } }
    exists "h" "nf" "vf"; rewrite [go_def, ad, h2]; simp [rr]; cases rd; conjs >> { assumption | { intro; simp } } } }
qed

theorem cs_know_r: !f p r z c A Q X lim0. (!D E h. A D E h ==> (!q. h q < 256) ==> X) ==> (X ==> rtri f lim0 (cst p r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have k "!D E h. A D E h ==> (!q. h q < 256) ==> X" { assumption }
  have t "X ==> rtri f lim0 (cst p r z c A) Q" { assumption }
  unfold [rtri_def]; intro
  have a "cst p r z c A s K D E" { assumption }
  unfold_at a [cst_def]
  have x "X" { apply k "D" "E" "memory s" >> { assumption | { apply fines_mem; assumption } } }
  have tt "rtri f lim0 (cst p r z c A) Q" { apply t; assumption }
  apply tri_at_r "lim0" "f" "cst p r z c A" "Q" >> { assumption | { unfold [cst_def]; conjs >> assumption } }
qed

theorem cs_ldrb_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==> lim0 (a + i) ==>
  (sq_at s i < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \/ pnth xs k = Ro a n s" { assumption }
  have nx "sq_at s i < 256 ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256"
  { intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have hb "!q. h q < 256" { assumption }
    have b "h (a + i) < 256" { apply hb }
    cases rd; arith }
  { intro; apply cs_ldrb0_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strb_r: !k a n s i ys p1 f p t b x r z c xs U V Q lim0. f p = Strb t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i < n ==> pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys" { assumption }
  apply cst_go_r "f" "p" "Strb t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "D (a + i) /\ stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { apply stars_wr >> assumption }
    have wy "stars ys U V D E (UPDATE h (a + i) (MOD (r t) 256))" { have w0 "stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases rd; arith } } }
    have ww "W (a + i)" { apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { cases wr; assumption } } }
    exists "UPDATE h (a + i) (MOD (r t) 256)" "nf" "vf"; rewrite [go_def, ad, h2]; simp [ww]; cases wr; conjs >> { assumption | { intro; apply update_same; intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd } } } }
qed

theorem cs_ldrq0_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==> (!j. j < 8 ==> lim0 (a + 8 * i + j)) ==>
  rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_r "f" "p" "Ldrq t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r b + 8 * r x = a + 8 * i" { assumption }
    have access "(!j. j < 8 ==> lim0 (a + 8 * i + j))" { assumption }
    have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { split { cases rd; arith } { intro; apply rperm_read "lim0" "R" "W" "D" "E" >> { assumption | { apply access; assumption } | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrq_r: !k a n s i p1 f p t b x r z c xs U V Q lim0. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==> (!j. j < 8 ==> lim0 (a + 8 * i + j)) ==>
  (sq_at s i < WORD ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrq0_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strq_r: !k a n s i ys p1 f p t b x r z c xs U V Q lim0. f p = Strq t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Wmu a n s ==> r b + 8 * r x = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r b + 8 * r x = a + 8 * i" { assumption }
  apply cst_go_r "f" "p" "Strq t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have tw "r t < WORD" { apply rw }
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "(!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { apply stars_wrq >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j)" { cases wr; assumption }
    have wy "stars ys U V D E (store 8 h (a + 8 * i) (r t))" { have w0 "stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> W (a + 8 * i + j))" { split { cases rd; arith } { intro; apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    exists "store 8 h (a + 8 * i) (r t)" "nf" "vf"; conjs
    { rewrite [go_def, h2, ea]; simp [ok] }
    { assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem cs_ldrx0_r: !k a n s i p1 f p t o r z c xs U V Q lim0. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==> (!j. j < 8 ==> lim0 (a + 8 * i + j)) ==>
  rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go_r "f" "p" "Ldrx t o" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r 31 + o = a + 8 * i" { assumption }
    have access "(!j. j < 8 ==> lim0 (a + 8 * i + j))" { assumption }
    have ok "MOD (r 31) 16 = 0 /\ a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { conjs { assumption } { cases rd; arith } { intro; apply rperm_read "lim0" "R" "W" "D" "E" >> { assumption | { apply access; assumption } | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrx_r: !k a n s i p1 f p t o r z c xs U V Q lim0. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==> (!j. j < 8 ==> lim0 (a + 8 * i + j)) ==>
  (sq_at s i < WORD ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> rtri f lim0 (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrx0_r "k" "a" "n" "s" "i" "p1" "f" "p" "t" "o" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strx_r: !k a n s i ys p1 f p t o r z c xs U V Q lim0. f p = Strx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  pnth xs k = Wmu a n s ==> r 31 + o = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  rtri f lim0 (cst p1 r z c (stars ys U V)) Q ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r 31 + o = a + 8 * i" { assumption }
  apply cst_go_r "f" "p" "Strx t o" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rw "!y. r y < WORD" { assumption }
    have tw "r t < WORD" { apply rw }
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "(!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { apply stars_wrq >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j)" { cases wr; assumption }
    have wy "stars ys U V D E (store 8 h (a + 8 * i) (r t))" { have w0 "stars (pset xs k (Wmu a n (sq_put s i (r t)))) U V D E (store 8 h (a + 8 * i) (r t))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ok "MOD (r 31) 16 = 0 /\ a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> W (a + 8 * i + j))" { conjs { assumption } { cases rd; arith } { intro; apply rperm_write "lim0" "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    exists "store 8 h (a + 8 * i) (r t)" "nf" "vf"; conjs
    { rewrite [go_def, h2, ea]; simp [ok] }
    { assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem cs_pull_r: !k y ys xs m f p r z c U V Q lim0. k < pcount xs ==> pnth xs k = y ==> pdel xs k = ys ==> rtri f lim0 (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> rtri f lim0 (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "stars (Pcons m xs) U V = stars (Pcons m (Pcons y ys)) U V" { ext; ext; ext; rewrite [stars_cons]; have e1 "stars xs U V = stars (Pcons (pnth xs k) (pdel xs k)) U V" { apply stars_pull; assumption }; rewrite [e1, stars_cons, h2, h3] }
  rewrite [e]; assumption
qed

theorem cs_low_r: !v p1 f p d n k r z c A Q lim0. f p = Low d n k ==> WADD p 4 = p1 ==> 0 < k /\ k <= 64 /\ d < 31 /\ n < 31 ==>
  (MOD (r n) (pow2 k)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Low d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Low_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 0 (DIFF k 1) (aget 1 r d) (aget 1 r n)) = UPDATE r d (MOD (r n) (pow2 k))" { apply al_low_val >> { assumption | arith } }
    rewrite [Low_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsri_r: !v p1 f p d n k r z c A Q lim0. f p = Lsri d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (DIV (r n) (pow2 k)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Lsri d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsri_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 k 63 (aget 1 r d) (aget 1 r n)) = UPDATE r d (DIV (r n) (pow2 k))" { apply al_lsri_val >> { assumption | arith } }
    rewrite [Lsri_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsli_r: !v p1 f p d n k r z c A Q lim0. f p = Lsli d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (WMUL (r n) (pow2 k)) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Lsli d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsli_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 (DIFF 64 k) (DIFF 63 k) (aget 1 r d) (aget 1 r n)) = UPDATE r d (WMUL (r n) (pow2 k))" { apply al_lsli_val >> { assumption | arith } }
    rewrite [Lsli_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_addw_r: !v p1 f p d n m r z c A Q lim0. f p = Addw d n m ==> WADD p 4 = p1 ==> d < 31 /\ n < 31 /\ m < 31 ==>
  (MOD (r n + r m) 4294967296) = v ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Addw d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Addw_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 0 r d (asum 0 0 (aget 0 r n) (ashift 0 0 (aget 0 r m) 0) F) = UPDATE r d (MOD (r n + r m) 4294967296)" { apply al_addw_val >> { assumption | arith } }
    rewrite [Addw_def, go_def, ago_def, aadd_def]; simp [e, h2, h6] } }
qed

theorem cs_fmd1_r: !p1 f p d n r z c A Q lim0. f p = Fmd d n ==> WADD p 4 = p1 ==>
  rtri f lim0 (cst p1 (setv r d (dput (r n))) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Fmd d n" "r" "z" "c" "A" "p1" "setv r d (dput (r n))" "z" "c" "A" >> { assumption | { simp [Fmd_def, tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [Fmd_def, go_def, vgo_def]; simp [h2] } }
qed

theorem cs_fmx1_r: !v p1 f p d n r z c A Q lim0. f p = Fmx d n ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> dget r n = v) ==>
  rtri f lim0 (cst p1 (UPDATE r d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Fmx d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Fmx_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "dget r n = v" { apply h3; assumption }
    rewrite [Fmx_def, go_def, vgo_def]; simp [h2, e] } }
qed

theorem cs_fad1_r: !v p1 f p d n m r z c A Q lim0. f p = Fad d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fadd (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  rtri f lim0 (cst p1 (setv r d (dput v)) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Fad d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fad_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fadd (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fad_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fad0_r: !v p4 m d f p n r z c A Q lim0. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fadd (r n) (r m) = v ==> r 32 = 0 ==>
  rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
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
  have t "rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1_r "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1_r "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fad1_r "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1_r "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem cs_fml1_r: !v p1 f p d n m r z c A Q lim0. f p = Fml d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fmul (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  rtri f lim0 (cst p1 (setv r d (dput v)) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  apply cst_go_r "f" "p" "Fml d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fml_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fmul (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fml_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fml0_r: !v p4 m d f p n r z c A Q lim0. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fmul (r n) (r m) = v ==> r 32 = 0 ==>
  rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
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
  have t "rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1_r "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1_r "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fml1_r "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1_r "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem cs_fad_r: !v p4 m d a b f p n r z c A Q lim0. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fadd a b = v ==> r 32 = 0 ==>
  rtri f lim0 (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fadd (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "rtri f lim0 (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fad0_r "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed

theorem cs_fml_r: !v p4 m d a b f p n r z c A Q lim0. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fmul a b = v ==> r 32 = 0 ==>
  rtri f lim0 (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fmul (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "rtri f lim0 (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "rtri f lim0 (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fml0_r "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed

theorem cs_mem_r: !f p r z c A B Q lim0. (!D E h. A D E h ==> B D E h) ==> rtri f lim0 (cst p r z c B) Q ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have i "!D E h. A D E h ==> B D E h" { assumption }
  apply tri_conseq_r "f" "cst p r z c B" "Q" >> { assumption | { intro; unfold_at h3 [cst_def]; unfold [cst_def]; conjs >> { assumption | { apply i; assumption } } } | { intro; assumption } }
qed

theorem cs_lift_r: !xs zs m ys f p r z c U V Q lim0. (!D E h. stars xs U V D E h ==> stars zs U V D E h) ==> rtri f lim0 (cst p r z c (stars (Pcons m (pcat zs ys)) U V)) Q ==> rtri f lim0 (cst p r z c (stars (Pcons m (pcat xs ys)) U V)) Q
proof
  intro
  have i "!D E h. stars xs U V D E h ==> stars zs U V D E h" { assumption }
  apply cs_mem_r "f" "p" "r" "z" "c" "stars (Pcons m (pcat xs ys)) U V" "stars (Pcons m (pcat zs ys)) U V" "Q" >> { assumption | { intro; apply stars_tail "m" "pcat xs ys" >> { assumption | { intro; apply stars_front "xs" >> { assumption | { intro; apply i; assumption } } } } } }
qed

theorem cs_mu_split2_r: !x n s l m ys f p r z c U V Q lim0. l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Mu x n s) Pend" "Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply mu_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join2_r: !x n l s1 s2 m ys f p r z c U V Q lim0. l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Mu x l s1) (Pcons (Mu (x + l) (DIFF n l) s2) Pend)" "Pcons (Mu x n (sq_cat s1 s2)) Pend" >> { { intro; apply mu_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_split2_r: !x n s l m ys f p r z c U V Q lim0. l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Ro x n s) Pend" "Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) Pend)" >> { { intro; apply ro_split2; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join2_r: !x n l s1 s2 m ys f p r z c U V Q lim0. l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 s2)) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys))) U V)) Q
proof
  intro
  have e "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) ys) = pcat (Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Ro x l s1) (Pcons (Ro (x + l) (DIFF n l) s2) Pend)" "Pcons (Ro x n (sq_cat s1 s2)) Pend" >> { { intro; apply ro_join2 "x" "n" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_split3_r: !x n s a l m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Mu x n s) ys = pcat (Pcons (Mu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Mu x n s) Pend" "Pcons (Mu (x + a) l (sq_sub s a (a + l))) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply mu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_mu_join3_r: !x n a l s1 s2 s3 m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply mu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wbytes_r: !x k w m ys f p r z c U V Q lim0. (!t. rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have hh "!t. rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V)) Q" { assumption }
  have te "rtri f lim0 (sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))) Q" { apply tri_ex_r; intro; simp []; apply hh }
  apply tri_conseq_r "f" "sex (\t. cst p r z c (stars (Pcons m (Pcons (Mu x (8 * k) t) ys)) U V))" "Q" >> { assumption | { intro; unfold_at h2 [cst_def]; unfold [sex_def, cst_def]; exists "sq_of (8 * k) (\i. memory s (x + i))"; conjs >> { assumption | {
     have e1 "Pcons (Wmu x k w) ys = pcat (Pcons (Wmu x k w) Pend) ys" { simp [pcat_def] }
     have e2 "Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) ys = pcat (Pcons (Mu x (8 * k) (sq_of (8 * k) (\i. memory s (x + i)))) Pend) ys" { simp [pcat_def] }
     have a "stars (Pcons m (Pcons (Wmu x k w) ys)) U V D E (memory s)" { assumption }
     rewrite [e2]; unfold_at a [e1]
     apply stars_tail "m" "pcat (Pcons (Wmu x k w) Pend) ys" >> { assumption | { intro; apply stars_front "Pcons (Wmu x k w) Pend" >> { assumption | { intro; apply wmu_bytes "x" "k" "w"; assumption } } } } } } } | { intro; assumption } }
qed

theorem cs_ro_split3_r: !x n s a l m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Ro x n s) ys = pcat (Pcons (Ro x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Ro x n s) Pend" "Pcons (Ro (x + a) l (sq_sub s a (a + l))) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply ro_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_ro_join3_r: !x n a l s1 s2 s3 m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply ro_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_split3_r: !x n s a l m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have e "Pcons (Wmu x n s) ys = pcat (Pcons (Wmu x n s) Pend) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Wmu x n s) Pend" "Pcons (Wmu (x + 8 * a) l (sq_sub s a (a + l))) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) (sq_sub s (a + l) n)) Pend))" >> { { intro; apply wmu_split3; assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_name_r: !x f p r z c A Q lim0. (!v. r x = v ==> rtri f lim0 (cst p r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have hh "!v. r x = v ==> rtri f lim0 (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_rebase_r: !y x m ys f p r z c U V Q lim0. x = y ==> rtri f lim0 (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> rtri f lim0 (cst p r z c (stars (Pcons m (Pcons x ys)) U V)) Q
proof
  intro
  have e "x = y" { assumption }
  rewrite [e]; assumption
qed

theorem cs_seq_r: !k m xs f p r z c U V Q lim0. (!t. t = pseq (pnth xs k) ==> rtri f lim0 (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have hh "!t. t = pseq (pnth xs k) ==> rtri f lim0 (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) t))) U V)) Q" { assumption }
  have e "pset xs k (pwith (pnth xs k) (pseq (pnth xs k))) = xs" { rewrite [pwith_same, pset_same] }
  have t "rtri f lim0 (cst p r z c (stars (Pcons m (pset xs k (pwith (pnth xs k) (pseq (pnth xs k))))) U V)) Q" { apply hh "pseq (pnth xs k)"; simp [] }
  unfold_at t [e]; assumption
qed

theorem cs_namel_r: !x f p r z c A Q lim0. (!v. v = r x ==> rtri f lim0 (cst p r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro
  have hh "!v. v = r x ==> rtri f lim0 (cst p r z c A) Q" { assumption }
  apply hh "r x"; simp []
qed

theorem cs_list_r: !ys m xs f p r z c U V Q lim0. xs = ys ==> rtri f lim0 (cst p r z c (stars (Pcons m ys) U V)) Q ==> rtri f lim0 (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "xs = ys" { assumption }
  rewrite [e]; assumption
qed

theorem cs_bound_r: !k a n s xs f p r z c U V Q lim0. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> (a + n < WORD ==> sq_len s = n ==> rtri f lim0 (cst p r z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + n < WORD /\ sq_len s = n" >> { { intro; simp_at h3 []; apply h2 >> assumption } | assumption |  { intro; apply stars_bound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_mu_split3e_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_mu_split3_r "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_split3e_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_ro_split3_r "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_split3e_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  unfold_at h3 [ee]
  apply cs_wmu_split3_r "x" "n" "s" "a" "l" >> { arith | assumption }
qed

theorem cs_mu_join3e_r: !x n a l e s1 s2 s3 m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l s2) (Pcons (Mu x a s1) (Pcons (Mu (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_mu_join3_r "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_ro_join3e_r: !x n a l e s1 s2 s3 m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l s2) (Pcons (Ro x a s1) (Pcons (Ro (x + e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_ro_join3_r "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_mu_join3s_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==> sq_len s = n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu (x + a) l (sq_sub s a e)) (Pcons (Mu x a (sq_sub s 0 a)) (Pcons (Mu (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_mu_join3e_r "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join3s_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==> sq_len s = n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro (x + a) l (sq_sub s a e)) (Pcons (Ro x a (sq_sub s 0 a)) (Pcons (Ro (x + e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_ro_join3e_r "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_mu_join2s_r: !x n s l m ys f p r z c U V Q lim0. l <= n ==> sq_len s = n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x n s) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x l (sq_sub s 0 l)) (Pcons (Mu (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_mu_join2_r "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_ro_join2s_r: !x n s l m ys f p r z c U V Q lim0. l <= n ==> sq_len s = n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x n s) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Ro x l (sq_sub s 0 l)) (Pcons (Ro (x + l) (DIFF n l) (sq_sub s l n)) ys))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 l) (sq_sub s l n) = s" { apply sq_cat_sub2 >> { arith | assumption } }
  apply cs_ro_join2_r "x" "n" "l" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_wbytese_r: !x k l w m ys f p r z c U V Q lim0. 8 * k = l ==> (!t. rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Mu x l t) ys)) U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x k w) ys)) U V)) Q
proof
  intro
  have ee "l = 8 * k" { arith }
  unfold_at h2 [ee]
  apply cs_wbytes_r "x" "k" "w"
  assumption
qed

theorem cs_wmu_join3_r: !x n a l s1 s2 s3 m ys f p r z c U V Q lim0. a + l <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)))) U V)) Q
proof
  intro
  have e "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) ys)) = pcat (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))) ys" { simp [pcat_def] }
  rewrite [e]
  apply cs_lift_r "Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * (a + l)) (DIFF n (a + l)) s3) Pend))" "Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) Pend" >> { { intro; apply wmu_join3 "x" "n" "a" "l" >> assumption } | { simp [pcat_def]; assumption } }
qed

theorem cs_wmu_join3e_r: !x n a l e s1 s2 s3 m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x n (sq_cat s1 (sq_cat s2 s3))) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l s2) (Pcons (Wmu x a s1) (Pcons (Wmu (x + 8 * e) (DIFF n e) s3) ys)))) U V)) Q
proof
  intro
  have ee "e = a + l" { arith }
  rewrite [ee]
  apply cs_wmu_join3_r "x" "n" "a" "l" >> { arith | assumption }
qed

theorem cs_wmu_join3s_r: !x n s a l e m ys f p r z c U V Q lim0. a + l = e ==> e <= n ==> sq_len s = n ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu x n s) ys)) U V)) Q ==>
  rtri f lim0 (cst p r z c (stars (Pcons m (Pcons (Wmu (x + 8 * a) l (sq_sub s a e)) (Pcons (Wmu x a (sq_sub s 0 a)) (Pcons (Wmu (x + 8 * e) (DIFF n e) (sq_sub s e n)) ys)))) U V)) Q
proof
  intro
  have q "sq_cat (sq_sub s 0 a) (sq_cat (sq_sub s a e) (sq_sub s e n)) = s" { apply sq_cat_sub3 >> { arith | assumption } }
  apply cs_wmu_join3e_r "x" "n" "a" "l" "e" >> { arith | assumption | { rewrite [q]; assumption } }
qed

theorem cs_wlen_r: !k a n s xs f p r z c U V Q lim0. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (sq_len s = n ==> rtri f lim0 (cst p r z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_len s = n" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wlen "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_wbound_r: !k a n s xs f p r z c U V Q lim0. (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> (a + 8 * n < WORD ==> rtri f lim0 (cst p r z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "a + 8 * n < WORD" >> { { intro; apply h2; assumption } | assumption | { intro; apply stars_wbound "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem cs_words_r: !f p r z c A Q lim0. ((!y. r y < WORD) ==> rtri f lim0 (cst p r z c A) Q) ==> rtri f lim0 (cst p r z c A) Q
proof
  intro; unfold [rtri_def]; intro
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
  apply tri_at_r "lim0" "f" "cst p r z c A" >> { { apply h1; assumption } | assumption }
qed

theorem cs_bytes_r: !k a n s xs f p r z c U V Q lim0. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> ((!i. i < n ==> sq_at s i < 256) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q) ==> rtri f lim0 (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know_r "f" "p" "r" "z" "c" "stars xs U V" "Q" "!i. i < n ==> sq_at s i < 256" >> { assumption | { intro; apply stars_bytes "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

define rlive (Y:(num -> num) -> num -> bool) n (r:num -> num) p =
  ((r 31 <= p + n /\ p < r 31) \/ Y r p);

define rmask (Y:(num -> num) -> (num -> num) -> num -> bool) (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V r h Q =
  (Z (cup U V) V r h Q /\ (!p. Y r h p ==> V p ==> U p));

theorem rsafe_cup: !R W sp n.
  cup (\p. R p /\ ~(sp <= p + n /\ p < sp)) (\p. W p /\ ~(sp <= p + n /\ p < sp)) =
  (\p. cup R W p /\ ~(sp <= p + n /\ p < sp))
proof
  intro; unfold [cup_def]; ext; split >> { intro; auto }
qed

theorem rstack_cup: !R W r n. stack R W r n ==> stack (cup R W) W r n
proof
  intro; unfold_at h1 [stack_def]; unfold [stack_def]
  have a "!p. r 31 <= p + n /\ p < r 31 ==> R p /\ W p" { assumption }
  conjs >> { assumption | { intro; have q0 "R q /\ W q" { apply a >> assumption }
    cases q0; split { rewrite [cup_at]; left; assumption } { assumption } } }
qed

theorem rperm_from: !R W r n Y D E. stack R W r n ==> (!p. Y r p ==> W p /\ ~(r 31 <= p + n /\ p < r 31) ==> R p /\ ~(r 31 <= p + n /\ p < r 31)) ==>
  rwperm (cup R W) W D E ==> rperm (rlive Y n r) R W D E
proof
  intro; unfold_at h1 [stack_def]; unfold [rperm_def]
  have a "!p. r 31 <= p + n /\ p < r 31 ==> R p /\ W p" { assumption }
  split { assumption } { intro; have l "rlive Y n r p" { assumption }; unfold_at l [rlive_def]
    cases "r 31 <= p + n /\ p < r 31"
      { have x "R p /\ W p" { apply a >> assumption }; cases x; assumption }
      { have active "Y r p" { auto }
        have x "R p /\ ~(r 31 <= p + n /\ p < r 31)" { apply h2 >> assumption }; cases x; assumption } }
qed

theorem tri_meets2_r: !Y f q n M Z (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q.
  (!s0 G. rtri f (rlive (\g. Y (regs s0) (memory s0)) n (regs s0)) (P s0 G) (Q s0 G)) ==>
  (!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\
     Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==>
     ?K D E. P s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u K D E. Q s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)) ==>
  meets2 (arm f) arm_std n M quiet (lift_z (rmask Y Z)) q
proof
  intro
  have tr "!s0 G. rtri f (rlive (\g. Y (regs s0) (memory s0)) n (regs s0)) ((P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G) (Q s0 G)" { assumption }
  have en "!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==> ?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u K D E. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)" { assumption }
  unfold [meets2_def, arm_std_parts, lift_z_def]; intro
  have zz "rmask Y Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) (\v h1. Q' v h1 t)" { assumption }
  unfold_at zz [rmask_def, rsafe_cup]
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) s K D E /\ rwperm (cup R W) W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en "cup R W" "W"; conjs >> { assumption | { apply rstack_cup; assumption } } }
  have permitted "rperm (rlive (\g. Y (regs s) (memory s)) n (regs s)) R W D E" { apply rperm_from "R" "W" "regs s" "n" "\g. Y (regs s) (memory s)" >> { assumption | { intro; simp []; assumption } } }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
  have e "evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t"
    { apply tri_at_r "rlive (\g. Y (regs s) (memory s)) n (regs s)" "f" "P s (\v h1. Q' v h1 t)" >> { apply tr | assumption } }
  apply evs_weak "arm f R W" "\x. x = t" "quiet (regs s) (memory s) t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" >> { assumption | { intro; unfold [quiet_def]; assumption } | {
    intro
    have qq "(Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) s' K1 D1 E1" { assumption }
    have xx "mpc s' = regs s 30 /\ abi (regs s') (regs s) /\ Q' (regs s' 0) (memory s') t" { apply ex "s" "\v h1. Q' v h1 t" "s'" "K1" "D1" "E1"; assumption }
    have kp "keeps K D s s'" { assumption }; unfold_at kp [keeps_def]
    have km "!p. ~D p ==> memory s' p = memory s p" { assumption }
    have tt "t' = t" { assumption }
    cases xx; rewrite [tt]; conjs >> { assumption | { simp []; assumption } | {
      intro; apply km; intro; have y "(regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { apply dm; assumption }
      cases y { have x "regs s 31 <= p + n /\ p < regs s 31" { split >> assumption }; absurd } { absurd } } } } }
qed

theorem tri_fn_r: !Y f q n N M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool).
  (!r z c x U V G b cs fr h. B r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==>
     holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h ==> rtri f (rlive (\g. Y r h) (n + 8 * N) r) (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (fpost r G)) ==>
  (!U V r h G. Z U V r h G ==> ?x. holds (stars (L r x) U V) h /\ B r x G) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets f q (n + 8 * N) M (rmask Y Z)
proof
  intro
  have t1 "!r z c x U V G b cs fr h. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==> holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h ==> rtri f (rlive (\g. Y r h) (n + 8 * N) r) (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) r x))) U V)) (fpost r G)" { assumption }
  have t2 "!U V r h G. Z U V r h G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  apply any_meets
  have m "meets2 (arm f) arm_std (n + 8 * N) M quiet (lift_z (rmask Y Z)) q" {
    apply tri_meets2_r "Y" "f" "q" "n + 8 * N" "M" "Z" "\s0 G s K D E. ?x U V b cs fr. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s0) x G /\ regs s0 31 = b + n + 8 * N /\ MOD (regs s0 31) 16 = 0 /\ regs s0 31 < WORD /\ sq_len cs = n /\ sq_len fr = N /\ holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s0) x) U V) (memory s0) /\ cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V) s K D E" "\s0 G. fpost (regs s0) G"
    { intro1; intro1; unfold [rtri_def]; intro
      apply tri_at_r "rlive (\g. Y (regs s0) (memory s0)) (n + 8 * N) (regs s0)" "f" "cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V)" "fpost (regs s0) G" >> { { apply t1 >> assumption } | assumption } }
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
        conjs >> { assumption | { simp [] } | { unfold [holds_def]; exists "D" "E"; assumption } | { unfold [cst_def]; conjs >> { assumption | simp } } } }
      { have sp "(!p. feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p ==> R p /\ W p) /\ (!p. feet_e (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p ==> R p)" { apply_some stars_perm >> assumption }
        unfold [rwperm_def]; assumption }
      { intro; have dp "feet_d (Pcons (Mu (DIFF (regs s 31) (n + 8 * N)) n (sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i)))) (Pcons (Wmu (DIFF (regs s 31) (n + 8 * N) + n) N (sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i)))) ((L:(num -> num) -> 'a -> pieces) (regs s) x))) p" { assumption }
        have d2 "(DIFF (regs s 31) (n + 8 * N) <= p /\ p < DIFF (regs s 31) (n + 8 * N) + n + 8 * N) \/ feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x) p" { apply fn_feet "DIFF (regs s 31) (n + 8 * N)" "n" "sq_of n (\i. memory s (DIFF (regs s 31) (n + 8 * N) + i))" "N" "sq_of N (\i. load 8 (memory s) (DIFF (regs s 31) (n + 8 * N) + n + 8 * i))"; assumption }
        cases d2 { left; split >> arith } { right; apply t3 "regs s" "x"; assumption } } }
    { intro; have y "fpost (regs s) G u K D E" { assumption }; unfold_at y [fpost_def]; conjs >> assumption } }
  unfold_at m [arm_any]; assumption
qed

theorem tri_callmid_r: !f p x qc n M Z Y r z c b s0 ys ws U V (Post:num -> pieces -> bool) lim0.
  meets f qc n M (rmask Y Z) ==> (!q. tame (f q)) ==> f p = Blr x ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!heap. holds (stars (pcat ys ws) U V) heap ==> !a. rlive (\g. Y (UPDATE r 30 (WADD p 4)) heap) n (UPDATE r 30 (WADD p 4)) a ==> lim0 a) ==>
  (!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  rtri f lim0 (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post)
proof
  intro
  have mt0 "meets f qc n M (rmask Y Z)" { assumption }
  have mt "meets2 (arm f) arm_std n M quiet (lift_z (rmask Y Z)) qc" { apply lift2; assumption }
  have tm "!q. tame (f q)" { assumption }
  have fp "f p = Blr x" { assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { assumption }
  unfold [rtri_def]; intro
  have bounded "!heap. holds (stars (pcat ys ws) U V) heap ==> !a. rlive (\g. Y (UPDATE r 30 (WADD p 4)) heap) n (UPDATE r 30 (WADD p 4)) a ==> lim0 a" { assumption }
  have pm0 "rperm lim0 R W D E" { assumption }; unfold_at pm0 [rperm_def]
  have pm "rwperm (cup R W) W D E" { assumption }
  have pr "!a. lim0 a ==> W a ==> R a" { assumption }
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
  have pd "!q. D q ==> cup R W q /\ W q" { unfold_at pm [rwperm_def]; assumption }
  have pe "!q. E q ==> cup R W q" { have pm2 "rwperm (cup R W) W D E" { assumption }; unfold_at pm2 [rwperm_def]; assumption }
  have sp3 "seps D1 E1 D2 E2" { assumption }
  unfold_at sp3 [seps_def]
  have spd "!q. ~(D1 q /\ D2 q)" { assumption }
  have spe "!q. ~(D1 q /\ E2 q)" { assumption }
  have sp4 "seps D1' E1' D2' E2'" { assumption }
  unfold_at sp4 [seps_def]
  have spd2 "!q. ~(D1' q /\ D2' q)" { assumption }
  have spe2 "!q. ~(D1' q /\ E2' q)" { assumption }
  have hs "holds (stars (pcat ys ws) U V) x4" { unfold [holds_def]; exists "D2" "E2"; unfold_at sw [hx]; assumption }
  have zz "Z (\p. cup R W p /\ ~(b + n <= p + n /\ p < b + n)) (\p. W p /\ ~(b + n <= p + n /\ p < b + n)) (UPDATE r 30 (WADD p 4)) x4 (\v h1. ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)"
    { apply ch >> { assumption
      | { intro; have dq "feet_d (pcat ys ws) q" { assumption }
          have d2q "D2 q" { rewrite [fd2]; assumption }
          have dd "D q" { rewrite [ed, cup_at]; right; assumption }
          have x "cup R W q /\ W q" { apply pd; assumption }
          have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spd "q"; have z "D1 q /\ D2 q" { split >> assumption }; absurd }
          cases x; conjs >> assumption }
      | { intro; have eq "feet_e (pcat ys ws) q" { assumption }
          have e2q "E2 q" { rewrite [fe2]; assumption }
          have dd "E q" { rewrite [ee, cup_at]; right; assumption }
          have x "cup R W q" { apply pe; assumption }
          have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spe "q"; have z "D1 q /\ E2 q" { split >> assumption }; absurd }
          split >> assumption } } }
  have run "evs (arm f R W) (quiet (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) t) (\u t1. c_leave arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 (t2:elog). ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1) (c_result arm_std u) (c_mem arm_std u) t1 /\ (!q. ~c_own arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem arm_std u q = c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) t"
    { apply meets2_at "arm f" "arm_std" "n" "M" "quiet" "lift_z (rmask Y Z)" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t" "\v h1 (t2:elog). ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold [stack_def]; rewrite [r31]; conjs
          { rewrite [rb]; assumption }
          { arith }
          { intro
            have a "cup R W q /\ W q" { apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith }
            cases a; split { apply pr >> { assumption | { apply bounded "x4" { assumption } { unfold [rlive_def]; rewrite [r31]; left; split >> arith } } } } { assumption } } }
      | { rewrite [arm_std_parts, regs_def, memory_def, lift_z_def, r31, rmask_def, rsafe_cup]; split
          { apply zz }
          { intro; split { apply pr >> { assumption | { apply bounded "x4" { assumption } { unfold [rlive_def]; right; assumption } } } } { assumption } } } } }
  simp_at run [arm_std_parts, regs_def, memory_def, r31]
  have run2 "evs (arm f R W) (quiet (UPDATE r 30 (WADD p 4)) x4 t) (\u t1. (((mpc u = WADD p 4 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. (Post:num -> pieces -> bool) (regs u 0) zs /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ t1 = t) /\ fines u) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) t"
    { apply evs_arm_fines >> { assumption | { apply evs_arm_log; assumption } } }
  apply evs_rule2; conjs >> { { unfold [canstep_def, arm_def]; exists "step s f R W" "t"; simp } | {
    intro; have a "arm f R W s (t:elog) s1 t1" { assumption }; unfold_at a [arm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et1 "t1 = (t:elog)" { assumption }
    rewrite [es1, et1, stp]
    apply evs_weak "arm f R W" "quiet (UPDATE r 30 (WADD p 4)) x4 t" "\x. x = t" "\u t1. (((mpc u = WADD p 4 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. (Post:num -> pieces -> bool) (regs u 0) zs /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(r 31 <= q + n /\ q < r 31) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ t1 = t) /\ fines u" >> { { intro1; take "qq"; unfold_at qq [quiet_def]; assumption } | assumption | {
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

theorem cs_call_r: !p1 f p x qc n M Z Y r z c b s0 ys ws U V Q (Post:num -> pieces -> bool) lim0.
  f p = Blr x ==> WADD p 4 = p1 ==> meets f qc n M (rmask Y Z) ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!heap. holds (stars (pcat ys ws) U V) heap ==> !a. rlive (\g. Y (UPDATE r 30 p1) heap) n (UPDATE r 30 p1) a ==> lim0 a) ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> rtri f lim0 (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) Q
proof
  intro
  have e1 "WADD p 4 = p1" { assumption }
  have kk "!k z1 c1 zs s1. (Post:num -> pieces -> bool) (k 0) zs ==> sq_len s1 = n ==> rtri f lim0 (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { assumption }
  apply tri_seq_r "f" "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)" "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post" "Q"
  { apply tri_callmid_r "f" "p" "x" "qc" "n" "M" "Z" "Y" >> { assumption | { rewrite [e1]; assumption } } }
  { unfold [rtri_def]; intro
    have m "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post s K D E" { assumption }
    unfold_at m [cmid_def, e1]
    have t "rtri f lim0 (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { apply kk >> assumption }
    apply tri_at_r "lim0" "f" "cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)" >> assumption }
qed

theorem cs_callp_r: !ys ws (Post:num -> pieces -> bool) qc n M Z Y p1 x xs f p r z c b s0 U V Q lim0.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets f qc n M (rmask Y Z) ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!heap. holds (stars (pcat ys ws) U V) heap ==> !a. rlive (\g. Y (UPDATE r 30 p1) heap) n (UPDATE r 30 p1) a ==> lim0 a) ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> rtri f lim0 (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  rtri f lim0 (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) Q
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_call_r "p1" "f" "p" "x" "qc" "n" "M" "Z" "Y" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Q" "Post" >> assumption
qed

theorem rmask_plain: !Y f q n M Z. grows Z ==>
  (!U V r h Q. Z U V r h Q ==> !p. Y r h p ==> U p) ==>
  meets2 (arm f) arm_std n M quiet (lift_z (rmask Y Z)) q ==>
  meets2 (arm f) arm_std n M quiet (lift_z Z) q
proof
  intro
  have strong "!U V r h Q. Z U V r h Q ==> !p. Y r h p ==> U p" { assumption }
  unfold_at h1 [grows_def]
  have mono "!U V U1 V1 r h Q. Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q" { assumption }
  apply meets2_weak "arm f" "arm_std" "n" "M" "M" "quiet" "lift_z (rmask Y Z)" >> { assumption | { intro; assumption } | {
    unfold [lift_z_def, rmask_def]; intro
    split
    { apply mono "U" "V" >> { assumption | { intro; rewrite [cup_at]; left; assumption } | { intro; assumption } } }
    { intro; apply strong "U" "V" "a" "h" "\v m. Q v m t" >> assumption } } }
qed

theorem reads_byte_range: !U h a n s. reads U h a n s ==> !p. a <= p /\ p < a + n ==> U p
proof
  intro; unfold_at h1 [reads_def]
  have v "!i. i < n ==> U (a + i) /\ h (a + i) = s i" { assumption }
  have e "a + DIFF p a = p" { diffs; arith }
  have z "U (a + DIFF p a) /\ h (a + DIFF p a) = s (DIFF p a)" { apply v; arith }
  unfold_at z [e]; assumption
qed

theorem reads_word_range: !U h a n s. readq U h a n s ==> !p. a <= p /\ p < a + 8 * n ==> U p
proof
  intro; unfold_at h1 [readq_def]
  have v "!i. a <= i /\ i < a + 8 * n ==> U i" { assumption }
  apply v >> assumption
qed

theorem rheld_word: !xs k a n s i U V h. holds (stars xs U V) h ==> pnth xs k = Wmu a n s ==>
  i < n ==> load 8 h (a + 8 * i) = sq_at s i
proof
  intro; unfold_at h1 [holds_def]
  have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
  cases rd; assumption
qed

theorem rheld_byte: !xs k a n s i U V h. holds (stars xs U V) h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==>
  i < n ==> h (a + i) = sq_at s i
proof
  intro; unfold_at h1 [holds_def]
  have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
  cases rd; assumption
qed

theorem rmask_intro: !Y Z R W r n h Q.
  Z (safe (cup R W) r n) (safe W r n) r h Q ==> (!x. Y r h x ==> R x) ==>
  rmask Y Z (safe R r n) (safe W r n) r h Q
proof
  intro
  have live "!x. Y r h x ==> R x" { assumption }
  unfold [rmask_def, safe_def, rsafe_cup]
  split { unfold_at h1 [safe_def]; assumption } { intro; split { apply live; assumption } { assumption } }
qed

define rpick (A:(num -> num) -> (num -> num) -> num -> bool) B (r:num -> num) h p =
  (r 7 = 0 /\ A r h p) \/ (~(r 7 = 0) /\ B (UPDATE r 7 (DIFF (r 7) 1)) h p);

theorem rmask_pick: !A B Z Y. pick (rmask A Z) (rmask B Y) = rmask (rpick A B) (pick Z Y)
proof
  intro; ext; ext; ext; ext; ext; unfold [pick_def, rmask_def, rpick_def]
  cases "x'' 7 = 0" >> simp
qed
