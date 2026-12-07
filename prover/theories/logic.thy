primrec zf: (!r z c p h. zf (Mach r z c p h) <=> z);

primrec cf: (!r z c p h. cf (Mach r z c p h) <=> c);

define fkey = 4096;

define perm (R:num -> bool) (W:num -> bool) (D:num -> bool) (E:num -> bool) = ((!p. D p ==> R p /\ W p) /\ (!p. E p ==> R p));

define inside (K1:num -> bool) (D1:num -> bool) (E1:num -> bool) (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  ((!i. K1 i ==> K i) /\ (!p. D1 p ==> D p) /\ (!p. E1 p ==> D p \/ E p));

define keeps (K:num -> bool) (D:num -> bool) s u =
  ((!i. ~K i ==> regs u i = regs s i) /\ (~K fkey ==> zf u = zf s /\ cf u = cf s) /\ (!p. ~D p ==> memory u p = memory s p));

define tri (f:num -> instr) (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !R W s (t:elog) K D E. fines s /\ P s K D E /\ perm R W D E ==>
    evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t;

define sstar (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E =
  ?K1 D1 E1 K2 D2 E2. K = cup K1 K2 /\ D = cup D1 D2 /\ E = cup E1 E2 /\ (!i. ~(K1 i /\ K2 i)) /\ seps D1 E1 D2 E2 /\ P s K1 D1 E1 /\ Q s K2 D2 E2;

define slocal (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !s u K D E. P s K D E /\ (!i. K i ==> regs u i = regs s i) /\ (K fkey ==> zf u = zf s /\ cf u = cf s) /\
    (!p. D p \/ E p ==> memory u p = memory s p) ==> P u K D E;

define sor (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E =
  (P s K D E \/ Q s K D E);

define sex (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E = ?x. P x s K D E;

define pc_is p s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (mpc s = p /\ K = nob /\ D = nob /\ E = nob);

define pur b (s:mach) (K:num -> bool) (D:num -> bool) (E:num -> bool) = (b /\ K = nob /\ D = nob /\ E = nob);

define rgs K0 (r:num -> num) s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (K = K0 /\ D = nob /\ E = nob /\ (!i. K0 i ==> regs s i = r i));

define flg z c s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (K = (\i. i = fkey) /\ D = nob /\ E = nob /\ (zf s <=> z) /\ (cf s <=> c));

define mc (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) s (K:num -> bool) D E = (K = nob /\ A D E (memory s));

define blank b n (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = rng b n /\ E = nob);

theorem perm_inside: !R W D E K1 D1 E1 K. perm R W D E ==> inside K1 D1 E1 K D E ==> perm R W D1 E1
proof
  intro; unfold_at h1 [perm_def]; unfold_at h2 [inside_def]; unfold [perm_def]
  have a "!p. D p ==> R p /\ W p" { assumption }
  have b "!p. E p ==> R p" { assumption }
  have c "!p. D1 p ==> D p" { assumption }
  have d "!p. E1 p ==> D p \/ E p" { assumption }
  split
  { intro; apply a; apply c; assumption }
  { intro; have x "D p \/ E p" { apply d; assumption }
    cases x { have y "R p /\ W p" { apply a; assumption }; cases y; assumption } { apply b; assumption } }
qed

theorem inside_refl: !K D E. inside K D E K D E
proof intro; unfold [inside_def]; conjs >> { intro; assumption | { intro; right; assumption } } qed

theorem inside_trans: !K2 D2 E2 K1 D1 E1 K D E. inside K2 D2 E2 K1 D1 E1 ==> inside K1 D1 E1 K D E ==> inside K2 D2 E2 K D E
proof
  intro; unfold_at h1 [inside_def]; unfold_at h2 [inside_def]; unfold [inside_def]
  have a "!i. K2 i ==> K1 i" { assumption }
  have b "!p. D2 p ==> D1 p" { assumption }
  have c "!p. E2 p ==> D1 p \/ E1 p" { assumption }
  have a1 "!i. K1 i ==> K i" { assumption }
  have b1 "!p. D1 p ==> D p" { assumption }
  have c1 "!p. E1 p ==> D p \/ E p" { assumption }
  conjs
  { intro; apply a1; apply a; assumption }
  { intro; apply b1; apply b; assumption }
  { intro; have x "D1 p \/ E1 p" { apply c; assumption }
    cases x { left; apply b1; assumption } { apply c1; assumption } }
qed

theorem keeps_refl: !K D s. keeps K D s s
proof intro; unfold [keeps_def]; conjs >> { intro; simp } qed

theorem keeps_trans: !K1 D1 K D s u v. (!i. K1 i ==> K i) ==> (!p. D1 p ==> D p) ==> keeps K D s u ==> keeps K1 D1 u v ==> keeps K D s v
proof
  intro; unfold_at h3 [keeps_def]; unfold_at h4 [keeps_def]; unfold [keeps_def]
  have k1 "!i. K1 i ==> K i" { assumption }
  have d1 "!p. D1 p ==> D p" { assumption }
  have r1 "!i. ~K i ==> regs u i = regs s i" { assumption }
  have f1 "~K fkey ==> zf u = zf s /\ cf u = cf s" { assumption }
  have m1 "!p. ~D p ==> memory u p = memory s p" { assumption }
  have r2 "!i. ~K1 i ==> regs v i = regs u i" { assumption }
  have f2 "~K1 fkey ==> zf v = zf u /\ cf v = cf u" { assumption }
  have m2 "!p. ~D1 p ==> memory v p = memory u p" { assumption }
  conjs
  { intro; have n1 "~K1 i" { intro; have x "K i" { apply k1; assumption }; absurd }
    have e1 "regs v i = regs u i" { apply r2; assumption }
    have e2 "regs u i = regs s i" { apply r1; assumption }
    rewrite [e1, e2] }
  { intro; have n1 "~K1 fkey" { intro; have x "K fkey" { apply k1; assumption }; absurd }
    have e1 "zf v = zf u /\ cf v = cf u" { apply f2; assumption }
    have e2 "zf u = zf s /\ cf u = cf s" { apply f1; assumption }
    cases e1; cases e2; split >> simp }
  { intro; have n1 "~D1 p" { intro; have x "D p" { apply d1; assumption }; absurd }
    have e1 "memory v p = memory u p" { apply m2; assumption }
    have e2 "memory u p = memory s p" { apply m1; assumption }
    rewrite [e1, e2] }
qed

theorem tri_step: !f P Q. (!R W s K D E. fines s /\ P s K D E /\ perm R W D E ==>
    fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))) ==> tri f P Q
proof
  intro; unfold [tri_def]; intro
  have st "fines (step s f R W) /\ (?K1 D1 E1. Q (step s f R W) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s (step s f R W))" { apply h1; conjs >> assumption }
  apply evs_rule2; conjs >> { { unfold [canstep_def, arm_def]; exists "step s f R W" "t"; simp } | {
    intro; have a "arm f R W s (t:elog) s1 t1" { assumption }; unfold_at a [arm_def]
    have e1 "s1 = step s f R W" { assumption }
    have e2 "t1 = (t:elog)" { assumption }
    rewrite [e1, e2]; apply evs_rule1; simp []; cases st; conjs >> assumption } }
qed

theorem tri_skip: !f P. tri f P P
proof
  intro; unfold [tri_def]; intro; apply evs_rule1 >> { assumption | simp | { exists "K" "D" "E"; conjs >> { assumption | apply inside_refl | apply keeps_refl } } }
qed

theorem tri_at: !f P Q R W s (t:elog) K D E. tri f P Q ==> fines s ==> P s K D E ==> perm R W D E ==>
  evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t
proof
  intro; unfold_at h1 [tri_def]; apply h1; conjs >> assumption
qed

theorem tri_post: !f P Q Q1. tri f P Q ==>
  (!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E) ==> tri f P Q1
proof
  intro; have b "!u K D E. Q u K D E ==> ?K1 D1 E1. Q1 u K1 D1 E1 /\ inside K1 D1 E1 K D E" { assumption }
  unfold [tri_def]; intro
  have e "evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t"
    { apply tri_at "f" "P" >> assumption }
  apply evs_weak "arm f R W" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
    >> { assumption | { intro; assumption } | {
      intro
      obtain "?K2 D2 E2. Q1 s' K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1" { apply b; assumption }
      conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption } } } } } }
qed

theorem tri_pre: !f P P1 Q. tri f P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> tri f P1 Q
proof
  intro; have b "!s K D E. P1 s K D E ==> P s K D E" { assumption }
  unfold [tri_def]; intro; apply tri_at "f" "P" >> { assumption | { apply b; assumption } }
qed

theorem tri_conseq: !f P Q P1 Q1. tri f P Q ==> (!s K D E. P1 s K D E ==> P s K D E) ==> (!u K D E. Q u K D E ==> Q1 u K D E) ==> tri f P1 Q1
proof
  intro; apply tri_post "f" "P1" "Q"
  { apply tri_pre "f" "P" >> assumption }
  { intro; exists "K" "D" "E"; conjs >> { { apply h3; assumption } | apply inside_refl } }
qed

theorem tri_seq: !f P Q S. tri f P Q ==> tri f Q S ==> tri f P S
proof
  intro; have b "tri f Q S" { assumption }
  unfold [tri_def]; intro
  apply evs_seq "arm f R W" "\x. x = t" "\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)"
  { apply tri_at "f" "P" >> assumption }
  { intro
    have tt "t1 = (t:elog)" { assumption }
    have pm "perm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
    have ins "inside K1 D1 E1 K D E" { assumption }
    have kp "keeps K D s s1" { assumption }
    have e "evs (arm f R W) (\x. x = t1) (\u x. x = t1 /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)) s1 t1"
      { apply tri_at "f" "Q" >> assumption }
    unfold_at e [tt]; rewrite [tt]
    apply evs_weak "arm f R W" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?K2 D2 E2. S u K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 s1 u)"
      >> { assumption | { intro; assumption } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "s1" >> assumption } } } } } } }
qed

theorem tri_or: !f P1 P2 Q. tri f P1 Q ==> tri f P2 Q ==> tri f (sor P1 P2) Q
proof
  intro; unfold [tri_def]; intro; have o "P1 s K D E \/ P2 s K D E" { have x "sor P1 P2 s K D E" { assumption }; unfold_at x [sor_def]; assumption }
  cases o
  { apply tri_at "f" "P1" >> assumption }
  { apply tri_at "f" "P2" >> assumption }
qed

theorem tri_or2: !f P1 P2 Q1 Q2. tri f P1 Q1 ==> tri f P2 Q2 ==> tri f (sor P1 P2) (sor Q1 Q2)
proof
  intro; apply tri_or
  { apply tri_conseq "f" "P1" "Q1" >> { assumption | { intro; assumption } | { intro; unfold [sor_def]; left; assumption } } }
  { apply tri_conseq "f" "P2" "Q2" >> { assumption | { intro; assumption } | { intro; unfold [sor_def]; right; assumption } } }
qed

theorem tri_ex: !f (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q. (!x. tri f (P x) Q) ==> tri f (sex P) Q
proof
  intro; unfold [tri_def]; intro; obtain "?x. (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) x s K D E" { have o "sex (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E" { assumption }; unfold_at o [sex_def]; exists "x"; assumption }
  apply tri_at "f" "P x" >> { assumption | apply h1 }
qed

theorem keeps_mono: !K1 D1 K D s u. (!i. K1 i ==> K i) ==> (!p. D1 p ==> D p) ==> keeps K1 D1 s u ==> keeps K D s u
proof
  intro; apply keeps_trans "K1" "D1" "K" "D" "s" "s" "u" >> { assumption | apply keeps_refl }
qed

theorem inside_left: !K1 D1 E1 K2 D2 E2. inside K1 D1 E1 (cup K1 K2) (cup D1 D2) (cup E1 E2)
proof intro; unfold [inside_def, cup_def]; conjs >> { intro; simp } qed

theorem inside_cup: !Ka Da Ea K1 D1 E1 K2 D2 E2. inside Ka Da Ea K1 D1 E1 ==>
  inside (cup Ka K2) (cup Da D2) (cup Ea E2) (cup K1 K2) (cup D1 D2) (cup E1 E2)
proof
  intro; unfold_at h1 [inside_def]; unfold [inside_def, cup_at]
  have a "!i. Ka i ==> K1 i" { assumption }
  have b "!p. Da p ==> D1 p" { assumption }
  have c "!p. Ea p ==> D1 p \/ E1 p" { assumption }
  conjs
  { intro; cases h4 { left; apply a; assumption } { right; assumption } }
  { intro; cases h4 { left; apply b; assumption } { right; assumption } }
  { intro; cases h4
    { have x "D1 p \/ E1 p" { apply c; assumption }; cases x { left; left; assumption } { right; left; assumption } }
    { right; right; assumption } }
qed

theorem seps_inside: !D1 E1 D2 E2 Da Ea. seps D1 E1 D2 E2 ==> (!p. Da p ==> D1 p) ==> (!p. Ea p ==> D1 p \/ E1 p) ==> seps Da Ea D2 E2
proof
  intro; unfold_at h1 [seps_def]; unfold [seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have a2 "!p. ~(D1 p /\ E2 p)" { assumption }
  have a3 "!p. ~(D2 p /\ E1 p)" { assumption }
  have b "!p. Da p ==> D1 p" { assumption }
  have c "!p. Ea p ==> D1 p \/ E1 p" { assumption }
  conjs
  { intro; have d "D1 p" { apply b; assumption }; use a1 "p"; have x "D1 p /\ D2 p" { split >> assumption }; absurd }
  { intro; have d "D1 p" { apply b; assumption }; use a2 "p"; have x "D1 p /\ E2 p" { split >> assumption }; absurd }
  { intro; have d "D1 p \/ E1 p" { apply c; assumption }
    cases d { use a1 "p"; have x "D1 p /\ D2 p" { split >> assumption }; absurd } { use a3 "p"; have x "D2 p /\ E1 p" { split >> assumption }; absurd } }
qed

theorem slocal_keeps: !G s u K1 D1 E1 K2 D2 E2. slocal G ==> G s K2 D2 E2 ==> keeps K1 D1 s u ==>
  (!i. ~(K1 i /\ K2 i)) ==> seps D1 E1 D2 E2 ==> G u K2 D2 E2
proof
  intro; have l "slocal G" { assumption }; unfold_at l [slocal_def]
  have kp "keeps K1 D1 s u" { assumption }; unfold_at kp [keeps_def]
  have r1 "!i. ~K1 i ==> regs u i = regs s i" { assumption }
  have f1 "~K1 fkey ==> zf u = zf s /\ cf u = cf s" { assumption }
  have m1 "!p. ~D1 p ==> memory u p = memory s p" { assumption }
  have dk "!i. ~(K1 i /\ K2 i)" { assumption }
  have sp "seps D1 E1 D2 E2" { assumption }; unfold_at sp [seps_def]
  have a1 "!p. ~(D1 p /\ D2 p)" { assumption }
  have a2 "!p. ~(D1 p /\ E2 p)" { assumption }
  apply h6 "s" >> { assumption
    | { intro; apply r1; intro; use dk "i"; have x "K1 i /\ K2 i" { split >> assumption }; absurd }
    | { intro; apply f1; intro; use dk "fkey"; have x "K1 fkey /\ K2 fkey" { split >> assumption }; absurd }
    | { intro; apply m1; intro; cases h13 { use a1 "p"; have x "D1 p /\ D2 p" { split >> assumption }; absurd } { use a2 "p"; have x "D1 p /\ E2 p" { split >> assumption }; absurd } } }
qed

theorem perm_left: !R W D1 E1 D2 E2. perm R W (cup D1 D2) (cup E1 E2) ==> perm R W D1 E1
proof
  intro; apply perm_inside "R" "W" "cup D1 D2" "cup E1 E2" "K" "D1" "E1" "cup K K" >> { assumption | { unfold [inside_def, cup_at]; conjs >> { intro; simp } } }
qed

theorem tri_frame: !f P Q G. tri f P Q ==> slocal G ==> tri f (sstar P G) (sstar Q G)
proof
  intro; have lf "slocal G" { assumption }
  unfold [tri_def]; intro
  have st "sstar P G s K D E" { assumption }; unfold_at st [sstar_def]
  have ek "K = cup K1 K2" { assumption }
  have ed "D = cup D1 D2" { assumption }
  have ee "E = cup E1 E2" { assumption }
  have dk "!i. ~(K1 i /\ K2 i)" { assumption }
  have sp "seps D1 E1 D2 E2" { assumption }
  have fs "G s K2 D2 E2" { assumption }
  have pm "perm R W D1 E1" { apply perm_left "R" "W" "D1" "E1" "D2" "E2"; have x "perm R W D E" { assumption }; unfold_at x [ed, ee]; assumption }
  have e "evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?Ka Da Ea. Q u Ka Da Ea /\ inside Ka Da Ea K1 D1 E1 /\ keeps K1 D1 s u)) s t"
    { apply tri_at "f" "P" >> assumption }
  rewrite [ek, ed, ee]
  apply evs_weak "arm f R W" "\x. x = t" "\x. x = t" "\u x. x = t /\ fines u /\ (?Ka Da Ea. Q u Ka Da Ea /\ inside Ka Da Ea K1 D1 E1 /\ keeps K1 D1 s u)"
    >> { assumption | { intro; assumption } | {
      intro
      have ins "inside Ka Da Ea K1 D1 E1" { assumption }
      have kp "keeps K1 D1 s s'" { assumption }
      have i2 "inside Ka Da Ea K1 D1 E1" { assumption }; unfold_at i2 [inside_def]
      have ka "!i. Ka i ==> K1 i" { assumption }
      conjs >> { assumption | {
        exists "cup Ka K2" "cup Da D2" "cup Ea E2"
        conjs
        { unfold [sstar_def]; exists "Ka" "Da" "Ea" "K2" "D2" "E2"
          conjs >> { simp
            | { intro; intro; have x "K1 i" { apply ka; assumption }; use dk "i"; have y "K1 i /\ K2 i" { split >> assumption }; absurd }
            | { apply seps_inside "D1" "E1" >> assumption }
            | assumption
            | { apply slocal_keeps "G" "s" "s'" "K1" "D1" "E1" >> assumption } } }
        { apply inside_cup >> assumption }
        { apply keeps_mono "K1" "D1" >> { assumption | { intro; unfold [cup_at]; left; assumption } } } } } } }
qed

theorem tri_loop: !f I Q (m:mach -> num). (!n. tri f (\s K D E. I s K D E /\ m s = n) (sor Q (\u K D E. I u K D E /\ m u < n))) ==> tri f I Q
proof
  intro
  have body "!n. tri f (\s K D E. I s K D E /\ (m:mach -> num) s = n) (sor Q (\u K D E. I u K D E /\ m u < n))" { assumption }
  have all "!n. tri f (\s K D E. I s K D E /\ (m:mach -> num) s = n) Q"
    { apply measure_induct "\n:num. n"; intro
      have ih "!y. y < x ==> tri f (\s K D E. I s K D E /\ (m:mach -> num) s = y) Q" { intro; apply h2; simp []; assumption }
      apply tri_seq "f" "\s K D E. I s K D E /\ (m:mach -> num) s = x" "sor Q (\u K D E. I u K D E /\ (m:mach -> num) u < x)"
      { apply body }
      { apply tri_or
        { apply tri_skip }
        { unfold [tri_def]; intro
          have lt "(m:mach -> num) s < x" { assumption }
          apply tri_at "f" "\s1 K1 D1 E1. I s1 K1 D1 E1 /\ (m:mach -> num) s1 = m s" >> { { apply ih; assumption } | assumption | { simp []; assumption } } } } }
  unfold [tri_def]; intro
  apply tri_at "f" "\s1 K1 D1 E1. I s1 K1 D1 E1 /\ (m:mach -> num) s1 = m s" >> { apply all | assumption | { simp []; assumption } }
qed

theorem sstar_pur: !b P s K D E. sstar (pur b) P s K D E <=> b /\ P s K D E
proof
  intro; split
  { intro; have a "sstar (pur b) P s K D E" { assumption }; unfold_at a [sstar_def, pur_def]
    have e1 "K = cup K1 K2" { assumption }
    have e2 "D = cup D1 D2" { assumption }
    have e3 "E = cup E1 E2" { assumption }
    have z1 "K1 = nob" { assumption }
    have z2 "D1 = nob" { assumption }
    have z3 "E1 = nob" { assumption }
    split { assumption } { rewrite [e1, e2, e3, z1, z2, z3, nob_cup]; assumption } }
  { intro; unfold [sstar_def, pur_def]
    exists "nob" "nob" "nob" "K" "D" "E"
    conjs >> { rewrite [nob_cup] | apply seps_nob | assumption | { unfold [nob_def]; simp } | simp } }
qed

theorem tri_pur: !f b P Q. (b ==> tri f P Q) ==> tri f (sstar (pur b) P) Q
proof
  intro; unfold [tri_def]; intro
  have a "b /\ P s K D E" { have x "sstar (pur b) P s K D E" { assumption }; unfold_at x [sstar_pur]; split >> assumption }
  apply tri_at "f" "P" >> { { apply h1; cases a; assumption } | assumption | { cases a; assumption } }
qed

theorem kdis_cupl: !K1 K2 K3. (!i. ~(cup K1 K2 i /\ K3 i)) <=> (!i. ~(K1 i /\ K3 i)) /\ (!i. ~(K2 i /\ K3 i))
proof intro; unfold [cup_def]; split >> { intro; auto } qed

theorem kdis_cupr: !K1 K2 K3. (!i. ~(K3 i /\ cup K1 K2 i)) <=> (!i. ~(K3 i /\ K1 i)) /\ (!i. ~(K3 i /\ K2 i))
proof intro; unfold [cup_def]; split >> { intro; auto } qed

theorem kdis_comm: !K1 K2. (!i. ~(K1 i /\ K2 i)) ==> (!i. ~(K2 i /\ K1 i))
proof intro; use h1 "i"; intro; have x "K1 i /\ K2 i" { split >> assumption }; absurd qed

theorem sstar_comm: !P Q s K D E. sstar P Q s K D E ==> sstar Q P s K D E
proof
  intro; unfold_at h1 [sstar_def]; unfold [sstar_def]
  exists "K2" "D2" "E2" "K1" "D1" "E1"
  have e0 "K = cup K1 K2" { assumption }
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  have c0 "cup K1 K2 = cup K2 K1" { apply cup_comm }
  have c1 "cup D1 D2 = cup D2 D1" { apply cup_comm }
  have c2 "cup E1 E2 = cup E2 E1" { apply cup_comm }
  conjs
  { rewrite [e0, c0] }
  { rewrite [e1, c1] }
  { rewrite [e2, c2] }
  { apply kdis_comm; assumption }
  { apply seps_comm; assumption }
  { assumption }
  { assumption }
qed

theorem sstar_comm_iff: !P Q s K D E. sstar P Q s K D E <=> sstar Q P s K D E
proof intro; split >> { intro; apply sstar_comm; assumption } qed

theorem sstar_assoc1: !A B C s K D E. sstar (sstar A B) C s K D E ==> sstar A (sstar B C) s K D E
proof
  intro; unfold_at h1 [sstar_def]
  have sp "seps D1 E1 D2 E2" { assumption }
  have kd "!i. ~(K1 i /\ K2 i)" { assumption }
  have e0 "K = cup K1 K2" { assumption }
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  have f0 "K1 = cup K1' K2'" { assumption }
  have f1 "D1 = cup D1' D2'" { assumption }
  have f2 "E1 = cup E1' E2'" { assumption }
  unfold_at sp [f1, f2, seps_cupl]
  unfold_at kd [f0, kdis_cupl]
  unfold [sstar_def]
  exists "K1'" "D1'" "E1'" "cup K2' K2" "cup D2' D2" "cup E2' E2"
  conjs
  { rewrite [e0, f0, cup_assoc] }
  { rewrite [e1, f1, cup_assoc] }
  { rewrite [e2, f2, cup_assoc] }
  { rewrite [kdis_cupr]; split >> assumption }
  { rewrite [seps_cupr]; split >> assumption }
  { assumption }
  { exists "K2'" "D2'" "E2'" "K2" "D2" "E2"; conjs >> { assumption | simp } }
qed

theorem sstar_assoc: !A B C s K D E. sstar (sstar A B) C s K D E <=> sstar A (sstar B C) s K D E
proof
  intro; split
  { intro; apply sstar_assoc1; assumption }
  { intro
    have s1 "sstar (sstar B C) A s K D E" { apply sstar_comm; assumption }
    have s2 "sstar B (sstar C A) s K D E" { apply sstar_assoc1; assumption }
    have s3 "sstar (sstar C A) B s K D E" { apply sstar_comm; assumption }
    have s4 "sstar C (sstar A B) s K D E" { apply sstar_assoc1; assumption }
    apply sstar_comm; assumption }
qed

theorem sstar_mono: !A A2 B s K D E. (!K1 D1 E1. A s K1 D1 E1 ==> A2 s K1 D1 E1) ==> sstar A B s K D E ==> sstar A2 B s K D E
proof
  intro; unfold_at h2 [sstar_def]; unfold [sstar_def]
  exists "K1" "D1" "E1" "K2" "D2" "E2"
  conjs >> { assumption | { apply h1; assumption } }
qed

theorem sstar_mono2: !A A2 B B2 s K D E. (!K1 D1 E1. A s K1 D1 E1 ==> A2 s K1 D1 E1) ==> (!K1 D1 E1. B s K1 D1 E1 ==> B2 s K1 D1 E1) ==> sstar A B s K D E ==> sstar A2 B2 s K D E
proof
  intro; unfold_at h3 [sstar_def]; unfold [sstar_def]
  exists "K1" "D1" "E1" "K2" "D2" "E2"
  conjs >> { assumption | { apply h1; assumption } | { apply h2; assumption } }
qed

theorem slocal_at: !A s u K D E. slocal A ==> A s K D E ==> (!i. K i ==> regs u i = regs s i) ==> (K fkey ==> zf u = zf s /\ cf u = cf s) ==>
  (!p. D p \/ E p ==> memory u p = memory s p) ==> A u K D E
proof intro; unfold_at h1 [slocal_def]; apply h1 "s" >> assumption qed

theorem slocal_sstar: !A B. slocal A ==> slocal B ==> slocal (sstar A B)
proof
  intro; have la "slocal A" { assumption }; have lb "slocal B" { assumption }
  unfold [slocal_def]; intro
  have st "sstar A B s K D E" { assumption }; unfold_at st [sstar_def]
  have e0 "K = cup K1 K2" { assumption }
  have e1 "D = cup D1 D2" { assumption }
  have e2 "E = cup E1 E2" { assumption }
  have rr "!i. K i ==> regs u i = regs s i" { assumption }
  have ff "K fkey ==> zf u = zf s /\ cf u = cf s" { assumption }
  have mm "!p. D p \/ E p ==> memory u p = memory s p" { assumption }
  unfold [sstar_def]; exists "K1" "D1" "E1" "K2" "D2" "E2"
  conjs
  { assumption } { assumption } { assumption } { assumption } { assumption }
  { apply slocal_at "A" "s" >> { assumption
      | { intro; apply rr; rewrite [e0, cup_at]; left; assumption }
      | { intro; apply ff; rewrite [e0, cup_at]; left; assumption }
      | { intro1; take "w"; apply mm; rewrite [e1, e2, cup_at]; cases w { left; left; assumption } { right; left; assumption } } } }
  { apply slocal_at "B" "s" >> { assumption
      | { intro; apply rr; rewrite [e0, cup_at]; right; assumption }
      | { intro; apply ff; rewrite [e0, cup_at]; right; assumption }
      | { intro1; take "w"; apply mm; rewrite [e1, e2, cup_at]; cases w { left; right; assumption } { right; right; assumption } } } }
qed

theorem slocal_mc: !A. onlyin A ==> slocal (mc A)
proof
  intro; unfold_at h1 [onlyin_def]; unfold [slocal_def, mc_def]; intro
  conjs >> { assumption | { apply h1 "D" "E" "memory s" >> assumption } }
qed

theorem slocal_rgs: !K0 r. slocal (rgs K0 r)
proof
  intro; unfold [slocal_def, rgs_def]; intro
  have e "K = K0" { assumption }
  conjs >> { assumption | { intro; have a "regs u i = regs s i" { apply h5; rewrite [e]; assumption }; rewrite [a]; apply h4; assumption } }
qed

theorem slocal_pur: !b. slocal (pur b)
proof intro; unfold [slocal_def, pur_def]; intro; conjs >> assumption qed

theorem slocal_flg: !z c. slocal (flg z c)
proof
  intro; unfold [slocal_def, flg_def]; intro
  have e "K = (\i. i = fkey)" { assumption }
  have k "K fkey" { rewrite [e] }
  have a "zf u = zf s /\ cf u = cf s" { apply h7; assumption }
  cases a; conjs >> { assumption | simp }
qed

theorem sstar_pc: !p A s K D E. sstar (pc_is p) A s K D E <=> mpc s = p /\ A s K D E
proof
  intro; split
  { intro; have a "sstar (pc_is p) A s K D E" { assumption }; unfold_at a [sstar_def, pc_is_def]
    have e1 "K = cup K1 K2" { assumption }
    have e2 "D = cup D1 D2" { assumption }
    have e3 "E = cup E1 E2" { assumption }
    have z1 "K1 = nob" { assumption }
    have z2 "D1 = nob" { assumption }
    have z3 "E1 = nob" { assumption }
    split { assumption } { rewrite [e1, e2, e3, z1, z2, z3, nob_cup]; assumption } }
  { intro; unfold [sstar_def, pc_is_def]
    exists "nob" "nob" "nob" "K" "D" "E"
    conjs >> { rewrite [nob_cup] | apply seps_nob | assumption | { unfold [nob_def]; simp } | simp } }
qed

theorem rgs_mc: !K0 r A s K D E. sstar (rgs K0 r) (mc A) s K D E <=> K = K0 /\ (!i. K0 i ==> regs s i = r i) /\ A D E (memory s)
proof
  intro; split
  { intro; have a "sstar (rgs K0 r) (mc A) s K D E" { assumption }; unfold_at a [sstar_def, rgs_def, mc_def]
    have e1 "K = cup K1 K2" { assumption }
    have e2 "D = cup D1 D2" { assumption }
    have e3 "E = cup E1 E2" { assumption }
    have z1 "K2 = nob" { assumption }
    have z2 "D1 = nob" { assumption }
    have z3 "E1 = nob" { assumption }
    have z4 "K1 = K0" { assumption }
    conjs >> { { rewrite [e1, z1, z4, cup_nob] } | assumption | { rewrite [e2, e3, z2, z3, nob_cup]; assumption } } }
  { intro; unfold [sstar_def, rgs_def, mc_def]
    exists "K0" "nob" "nob" "nob" "D" "E"
    conjs >> { { rewrite [cup_nob]; assumption } | rewrite [nob_cup] | apply seps_nob | assumption | { unfold [nob_def]; simp } | simp } }
qed

theorem fines_fine: !r z c p h. fines (Mach r z c p h) ==> fine r h
proof intro; unfold_at h1 [fines_def]; assumption qed

theorem tri_go: !f p i P Q. f p = i ==> (!s K D E. P s K D E ==> mpc s = p) ==>
  (!R W ra za ca ha K D E. fine ra ha /\ P (Mach ra za ca p ha) K D E /\ perm R W D E ==>
    fines (go i R W ra za ca p ha) /\ (?K1 D1 E1. Q (go i R W ra za ca p ha) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D (Mach ra za ca p ha) (go i R W ra za ca p ha))) ==>
  tri f P Q
proof
  intro; apply tri_step; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4" { assumption }
  have pp "mpc s = p" { apply h2 "s" "K" "D" "E"; assumption }
  have xp "x3 = p" { unfold_at pp [se, mpc_def]; assumption }
  have st "step s f R W = go i R W x0 x1 x2 p x4" { rewrite [se, step_def, xp, h1] }
  have fn "fine x0 x4" { apply fines_fine "x0" "x1" "x2" "x3" "x4"; have a "fines s" { assumption }; unfold_at a [se]; assumption }
  rewrite [st]; rewrite [se]; rewrite [xp]
  apply h3 >> { assumption | { have a "P s K D E" { assumption }; unfold_at a [se, xp]; assumption } }
qed

theorem pc_rgs: !p K0 r s K D E. sstar (pc_is p) (rgs K0 r) s K D E <=> mpc s = p /\ K = K0 /\ D = nob /\ E = nob /\ (!i. K0 i ==> regs s i = r i)
proof intro; rewrite [sstar_pc, rgs_def] qed

theorem tri_set: !f p i d (v:(num -> num) -> num) K0 r. f p = i ==> tame i ==> K0 d ==>
  (!R W ra za ca ha. go i R W ra za ca p ha = Mach (UPDATE ra d (v ra)) za ca (WADD p 4) ha) ==>
  (!ra. (!j. K0 j ==> ra j = r j) ==> v ra = v r) ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (v r))))
proof
  intro
  have kd "K0 d" { assumption }
  have vv "!ra. (!j. K0 j ==> ra j = r j) ==> (v:(num -> num) -> num) ra = v r" { assumption }
  have tm "tame i" { assumption }
  have gg "!R W ra za ca ha. go i R W ra za ca p ha = Mach (UPDATE ra d ((v:(num -> num) -> num) ra)) za ca (WADD p 4) ha" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (rgs K0 r) s K D E" { assumption }; unfold_at a [pc_rgs]; assumption } | {
    intro
    have a "sstar (pc_is p) (rgs K0 r) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [pc_rgs, regs_def]
    have ek "K = K0" { assumption }
    have ed "D = nob" { assumption }
    have ee "E = nob" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g "go i R W ra za ca p ha = Mach (UPDATE ra d ((v:(num -> num) -> num) ra)) za ca (WADD p 4) ha" { apply gg }
    have fv "(v:(num -> num) -> num) ra = v r" { apply vv; assumption }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g]; exists "K0" "nob" "nob"
      conjs
      { rewrite [pc_rgs, mpc_def, regs_def]; conjs >> { simp | { intro; cases "i' = (d:num)"
        { have e "i' = (d:num)" { assumption }; rewrite [e, update_at, fv] }
        { have u1 "UPDATE ra d ((v:(num -> num) -> num) ra) i' = ra i'" { apply update_same; assumption }
          have u2 "UPDATE r d ((v:(num -> num) -> num) r) i' = r i'" { apply update_same; assumption }
          rewrite [u1, u2]; apply ag; assumption } } } }
      { rewrite [ek, ed, ee]; apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs
        { intro1; rewrite [ek]; intro; have ne "~(i' = (d:num))" { intro; have e "i' = (d:num)" { assumption }; have x "K0 i'" { rewrite [e]; assumption }; absurd }
          apply update_same; assumption }
        { intro; simp }
        { intro; simp } } } } }
qed

theorem tri_movz: !f p d n K0 r. f p = Movz d n ==> n < WORD ==> K0 d ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (n))))
proof
  intro; apply tri_set "f" "p" "Movz d n" "d" "\ra. n" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro; simp } }
qed

theorem tri_mov: !f p d n K0 r. f p = Mov d n ==> K0 d ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (r n))))
proof
  intro; apply tri_set "f" "p" "Mov d n" "d" "\ra. ra n" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_add: !f p d n m K0 r. f p = Add d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WADD (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Add d n m" "d" "\ra. WADD (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_sub: !f p d n m K0 r. f p = Sub d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WSUB (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Sub d n m" "d" "\ra. WSUB (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_mul: !f p d n m K0 r. f p = Mul d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WMUL (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Mul d n m" "d" "\ra. WMUL (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_udiv: !f p d n m K0 r. f p = Udiv d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WDIV (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Udiv d n m" "d" "\ra. WDIV (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_andx: !f p d n m K0 r. f p = Andx d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (BAND (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Andx d n m" "d" "\ra. BAND (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_orr: !f p d n m K0 r. f p = Orr d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (BOR (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Orr d n m" "d" "\ra. BOR (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_eor: !f p d n m K0 r. f p = Eor d n m ==> K0 d ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (BXOR (r n) (r m)))))
proof
  intro; apply tri_set "f" "p" "Eor d n m" "d" "\ra. BXOR (ra n) (ra m)" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; have a1 "ra m = r m" { apply ag; assumption }; rewrite [a0, a1] } }
qed

theorem tri_lsr8: !f p d n K0 r. f p = Lsr8 d n ==> K0 d ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (DIV (r n) 256))))
proof
  intro; apply tri_set "f" "p" "Lsr8 d n" "d" "\ra. DIV (ra n) 256" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_addi: !f p d n k K0 r. f p = Addi d n k ==> K0 d ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WADD (r n) k))))
proof
  intro; apply tri_set "f" "p" "Addi d n k" "d" "\ra. WADD (ra n) k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_subi: !f p d n k K0 r. f p = Subi d n k ==> K0 d ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WSUB (r n) k))))
proof
  intro; apply tri_set "f" "p" "Subi d n k" "d" "\ra. WSUB (ra n) k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra n = r n" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_spadd: !f p d k K0 r. f p = Spadd d k ==> K0 d ==> K0 31 ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WADD (r 31) k))))
proof
  intro; apply tri_set "f" "p" "Spadd d k" "d" "\ra. WADD (ra 31) k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra 31 = r 31" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_adr: !f p d k K0 r. f p = Adr d k ==> K0 d ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (WADD p k))))
proof
  intro; apply tri_set "f" "p" "Adr d k" "d" "\ra. WADD p k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro; simp } }
qed

theorem tri_subsp: !f p k K0 r. f p = Subsp k ==> K0 31 ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r 31 (WSUB (r 31) k))))
proof
  intro; apply tri_set "f" "p" "Subsp k" "31" "\ra. WSUB (ra 31) k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra 31 = r 31" { apply ag; assumption }; rewrite [a0] } }
qed

theorem tri_addsp: !f p k K0 r. f p = Addsp k ==> K0 31 ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r 31 (WADD (r 31) k))))
proof
  intro; apply tri_set "f" "p" "Addsp k" "31" "\ra. WADD (ra 31) k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; have a0 "ra 31 = r 31" { apply ag; assumption }; rewrite [a0] } }
qed

theorem rgs_flg: !K0 r z c s K D E. sstar (rgs K0 r) (flg z c) s K D E <=>
  K = cup K0 (\i. i = fkey) /\ ~K0 fkey /\ D = nob /\ E = nob /\ (!i. K0 i ==> regs s i = r i) /\ (zf s <=> z) /\ (cf s <=> c)
proof
  intro; split
  { intro; have a "sstar (rgs K0 r) (flg z c) s K D E" { assumption }; unfold_at a [sstar_def, rgs_def, flg_def]
    have e1 "K = cup K1 K2" { assumption }
    have e2 "D = cup D1 D2" { assumption }
    have e3 "E = cup E1 E2" { assumption }
    have k1 "K1 = K0" { assumption }
    have k2 "K2 = (\i. i = fkey)" { assumption }
    have z1 "D1 = nob" { assumption }
    have z2 "E1 = nob" { assumption }
    have z3 "D2 = nob" { assumption }
    have z4 "E2 = nob" { assumption }
    have dk "!i. ~(K1 i /\ K2 i)" { assumption }
    conjs >> { { rewrite [e1, k1, k2] } | { intro; use dk "fkey"; have x "K1 fkey /\ K2 fkey" { rewrite [k1, k2]; split >> simp }; absurd }
      | { rewrite [e2, z1, z3, cup_nob] } | { rewrite [e3, z2, z4, cup_nob] } | assumption } }
  { intro; unfold [sstar_def, rgs_def, flg_def]
    exists "K0" "nob" "nob" "\i. i = fkey" "nob" "nob"
    have nk "~K0 fkey" { assumption }
    conjs >> { assumption | { rewrite [cup_nob]; assumption } | apply seps_nob | simp
      | { intro1; cases "i = fkey" { have e "i = fkey" { assumption }; rewrite [e]; intro; have x "K0 fkey" { cases h10; assumption }; absurd } { intro; have x "i = fkey" { cases h10; assumption }; absurd } } } }
qed

theorem tri_cmp: !f p n m K0 r z c. f p = Cmp n m ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (flg (r n = r m) (r m <= r n))))
proof
  intro
  have kn "K0 n" { assumption }
  have km "K0 m" { assumption }
  apply tri_go "f" "p" "Cmp n m" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [sstar_pc, rgs_flg, regs_def]
    have ek "K = cup K0 (\i. i = fkey)" { assumption }
    have ed "D = nob" { assumption }
    have ee "E = nob" { assumption }
    have ag "!i. K0 i ==> ra i = r i" { assumption }
    have an "ra n = r n" { apply ag; assumption }
    have am "ra m = r m" { apply ag; assumption }
    conjs
    { apply go_fine >> { simp [tame_def] | assumption } }
    { rewrite [go_def]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_flg, mpc_def, regs_def, zf_def, cf_def, an, am]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs >> { { intro; simp } | { intro; have x "K fkey" { rewrite [ek, cup_at]; right; simp }; absurd } } } } } }
qed

theorem tri_fset: !f p i d (v:bool -> bool -> num) K0 r z c. f p = i ==> tame i ==> K0 d ==>
  (!R W ra za ca ha. go i R W ra za ca p ha = Mach (UPDATE ra d (v za ca)) za ca (WADD p 4) ha) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d (v z c))) (flg z c)))
proof
  intro
  have kd "K0 d" { assumption }
  have gg "!R W ra za ca ha. go i R W ra za ca p ha = Mach (UPDATE ra d ((v:bool -> bool -> num) za ca)) za ca (WADD p 4) ha" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [sstar_pc, rgs_flg, regs_def, zf_def, cf_def]
    have ek "K = cup K0 (\i. i = fkey)" { assumption }
    have ag "!i. K0 i ==> ra i = r i" { assumption }
    have ez "za <=> z" { assumption }
    have ec "ca <=> c" { assumption }
    have g "go i R W ra za ca p ha = Mach (UPDATE ra d ((v:bool -> bool -> num) za ca)) za ca (WADD p 4) ha" { apply gg }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_flg, mpc_def, regs_def, zf_def, cf_def]; conjs >> { simp | assumption | { intro; cases "i' = (d:num)"
        { have e "i' = (d:num)" { assumption }; rewrite [e, update_at, ez, ec] }
        { have u1 "UPDATE ra d ((v:bool -> bool -> num) za ca) i' = ra i'" { apply update_same; assumption }
          have u2 "UPDATE r d ((v:bool -> bool -> num) z c) i' = r i'" { apply update_same; assumption }
          rewrite [u1, u2]; apply ag; assumption } } } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs
        { intro1; rewrite [ek, cup_at]; intro; have ne "~(i' = (d:num))" { intro; have e "i' = (d:num)" { assumption }; have x "K0 i'" { rewrite [e]; assumption }; have y "K0 i' \/ i' = fkey" { left; assumption }; absurd }
          apply update_same; assumption }
        { intro; simp }
        { intro; simp } } } } }
qed

theorem tri_cseteq: !f p d K0 r z c. f p = CsetEq d ==> K0 d ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d (if z then 1 else 0))) (flg z c)))
proof
  intro; apply tri_fset "f" "p" "CsetEq d" "d" "\z c. if z then 1 else 0" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } }
qed

theorem tri_csetlo: !f p d K0 r z c. f p = CsetLo d ==> K0 d ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d (if c then 0 else 1))) (flg z c)))
proof
  intro; apply tri_fset "f" "p" "CsetLo d" "d" "\z c. if c then 0 else 1" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } }
qed

theorem tri_jump: !f p i (g:(num -> num) -> num) K0 r. f p = i ==> tame i ==>
  (!R W ra za ca ha. go i R W ra za ca p ha = Mach ra za ca (g ra) ha) ==>
  (!ra. (!j. K0 j ==> ra j = r j) ==> g ra = g r) ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (g r)) (rgs K0 r))
proof
  intro
  have vv "!ra. (!j. K0 j ==> ra j = r j) ==> (g:(num -> num) -> num) ra = g r" { assumption }
  have gg "!R W ra za ca ha. go i R W ra za ca p ha = Mach ra za ca ((g:(num -> num) -> num) ra) ha" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (rgs K0 r) s K D E" { assumption }; unfold_at a [pc_rgs]; assumption } | {
    intro
    have a "sstar (pc_is p) (rgs K0 r) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [pc_rgs, regs_def]
    have ek "K = K0" { assumption }
    have ed "D = nob" { assumption }
    have ee "E = nob" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g1 "go i R W ra za ca p ha = Mach ra za ca ((g:(num -> num) -> num) ra) ha" { apply gg }
    have fv "(g:(num -> num) -> num) ra = g r" { apply vv; assumption }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g1]; exists "K0" "nob" "nob"
      conjs
      { rewrite [pc_rgs, mpc_def, regs_def, fv]; conjs >> { simp | { intro; apply ag; assumption } } }
      { rewrite [ek, ed, ee]; apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs >> { intro; simp } } } } }
qed

theorem tri_branch: !f p k K0 r. f p = Branch k ==> tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p k)) (rgs K0 r))
proof
  intro; apply tri_jump "f" "p" "Branch k" "\ra. WADD p k" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro; simp } }
qed

theorem tri_ret: !f p K0 r. f p = Ret ==> K0 30 ==> tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (r 30)) (rgs K0 r))
proof
  intro; apply tri_jump "f" "p" "Ret" "\ra. ra 30" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | { intro1; take "ag"; apply ag; assumption } }
qed

theorem tri_cbz0: !f p n k K0 r. f p = Cbz n k ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (if r n = 0 then WADD p k else WADD p 4)) (rgs K0 r))
proof
  intro; apply tri_jump "f" "p" "Cbz n k" "\ra. if ra n = 0 then WADD p k else WADD p 4" >> { assumption | { simp [tame_def] } | { intro; simp [go_def] } | {
    intro1; take "ag"; have a "ra n = r n" { apply ag; assumption }; rewrite [a] } }
qed

theorem tri_cbz: !f p n k K0 r. f p = Cbz n k ==> K0 n ==>
  tri f (sstar (pc_is p) (rgs K0 r))
    (sor (sstar (pc_is (WADD p k)) (sstar (pur (r n = 0)) (rgs K0 r))) (sstar (pc_is (WADD p 4)) (sstar (pur (~(r n = 0))) (rgs K0 r))))
proof
  intro; apply tri_conseq "f" "sstar (pc_is p) (rgs K0 r)" "sstar (pc_is (if r n = 0 then WADD p k else WADD p 4)) (rgs K0 r)" >> { { apply tri_cbz0 >> assumption } | { intro; assumption } | {
    intro; unfold [sor_def]; rewrite [sstar_pc, sstar_pur]; have a "sstar (pc_is (if r n = 0 then WADD p k else WADD p 4)) (rgs K0 r) u K D E" { assumption }
    unfold_at a [sstar_pc]
    have m "mpc u = (if r n = 0 then WADD p k else WADD p 4)" { assumption }
    cases "r n = 0"
    { left; have z "r n = 0" { assumption }; have m2 "mpc u = WADD p k" { rewrite [m, z]; simp }; conjs >> assumption }
    { right; have z "~(r n = 0)" { assumption }; have m2 "mpc u = WADD p 4" { rewrite [m]; simp [z] }; conjs >> assumption } } }
qed

theorem tri_load: !f p i d x K0 r A. f p = i ==> tame i ==> K0 d ==>
  (!R W ra za ca ha D E. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> perm R W D E ==> go i R W ra za ca p ha = Mach (UPDATE ra d x) za ca (WADD p 4) ha) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d x)) (mc A)))
proof
  intro
  have kd "K0 d" { assumption }
  have gg "!R W ra za ca ha D E. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> perm R W D E ==> go i R W ra za ca p ha = Mach (UPDATE ra d x) za ca (WADD p 4) ha" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [sstar_pc, rgs_mc, regs_def, memory_def]
    have ek "K = K0" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g "go i R W ra za ca p ha = Mach (UPDATE ra d x) za ca (WADD p 4) ha" { apply gg "R" "W" "ra" "za" "ca" "ha" "D" "E" >> assumption }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_mc, mpc_def, regs_def, memory_def]; conjs >> { simp | assumption | { intro; cases "i' = (d:num)"
        { have e "i' = (d:num)" { assumption }; rewrite [e, update_at] }
        { have u1 "UPDATE ra d x i' = ra i'" { apply update_same; assumption }
          have u2 "UPDATE r d x i' = r i'" { apply update_same; assumption }
          rewrite [u1, u2]; apply ag; assumption } } } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs
        { intro1; rewrite [ek]; intro; have ne "~(i' = (d:num))" { intro; have e "i' = (d:num)" { assumption }; have y "K0 i'" { rewrite [e]; assumption }; absurd }
          apply update_same; assumption }
        { intro; simp }
        { intro; simp } } } } }
qed

theorem tri_store: !f p i K0 r A A2. f p = i ==> tame i ==>
  (!R W ra za ca ha D E. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> perm R W D E ==>
    ?h1. go i R W ra za ca p ha = Mach ra za ca (WADD p 4) h1 /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (mc A2)))
proof
  intro
  have gg "!R W ra za ca ha D E. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> perm R W D E ==> ?h1. go i R W ra za ca p ha = Mach ra za ca (WADD p 4) h1 /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [sstar_pc, rgs_mc, regs_def, memory_def]
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    obtain "?h1. go i R W ra za ca p ha = Mach ra za ca (WADD p 4) h1 /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { apply gg "R" "W" "ra" "za" "ca" "ha" "D" "E" >> assumption }
    have g "go i R W ra za ca p ha = Mach ra za ca (WADD p 4) h1" { assumption }
    have out "!q. ~D q ==> h1 q = ha q" { assumption }
    have fs "fines (go i R W ra za ca p ha)" { apply go_fine >> assumption }
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_mc, mpc_def, regs_def, memory_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, memory_def]; conjs >> { { intro; simp } | { intro; apply out; assumption } } } } } }
qed

theorem perm_read: !R W D E a. perm R W D E ==> D a \/ E a ==> R a
proof
  intro; unfold_at h1 [perm_def]
  have a1 "!p. D p ==> R p /\ W p" { assumption }
  have a2 "!p. E p ==> R p" { assumption }
  cases h2 { have x "R a /\ W a" { apply a1; assumption }; cases x; assumption } { apply a2; assumption }
qed

theorem perm_write: !R W D E a. perm R W D E ==> D a ==> W a
proof
  intro; unfold_at h1 [perm_def]
  have a1 "!p. D p ==> R p /\ W p" { assumption }
  have x "R a /\ W a" { apply a1; assumption }; cases x; assumption
qed

theorem store_keep: !D a v h q. (!j. j < 8 ==> D (a + j)) ==> ~D q ==> store 8 h a v q = h q
proof
  intro
  have out "q < a \/ a + 8 <= q"
    { cases "q < a"
      { left; assumption }
      { right; cases "a + 8 <= q"
        { assumption }
        { have le "a <= q" { arith }
          note d diff_spec "q" "a"
          have e "a + DIFF q a = q" { arith }
          have yes "D (a + DIFF q a)" { apply h1; arith }
          unfold_at yes [e]; absurd } } }
  apply store_outside; assumption
qed

theorem tri_ldrb: !f p t n m K0 r A x. f p = Ldrb t n m ==> K0 t ==> K0 n ==> K0 m ==>
  (!D E h. A D E h ==> (D (WADD (r n) (r m)) \/ E (WADD (r n) (r m))) /\ h (WADD (r n) (r m)) = x) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r t x)) (mc A)))
proof
  intro
  have ch "!D E h. A D E h ==> (D (WADD (r n) (r m)) \/ E (WADD (r n) (r m))) /\ h (WADD (r n) (r m)) = x" { assumption }
  apply tri_load "f" "p" "Ldrb t n m" "t" "x" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have an "ra n = r n" { apply ag; assumption }
    have am "ra m = r m" { apply ag; assumption }
    have c "(D (WADD (r n) (r m)) \/ E (WADD (r n) (r m))) /\ ha (WADD (r n) (r m)) = x" { apply ch; assumption }
    have rd "R (WADD (r n) (r m))" { apply perm_read "R" "W" "D" "E" >> { assumption | { cases c; assumption } } }
    have hx "ha (WADD (r n) (r m)) = x" { cases c; assumption }
    rewrite [go_def, an, am]; simp [rd, hx] } }
qed

theorem tri_strb: !f p t n m K0 r A A2. f p = Strb t n m ==> K0 t ==> K0 n ==> K0 m ==>
  (!D E h. A D E h ==> D (WADD (r n) (r m)) /\ A2 D E (UPDATE h (WADD (r n) (r m)) (MOD (r t) 256))) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (mc A2)))
proof
  intro
  have ch "!D E h. A D E h ==> D (WADD (r n) (r m)) /\ A2 D E (UPDATE h (WADD (r n) (r m)) (MOD (r t) 256))" { assumption }
  apply tri_store "f" "p" "Strb t n m" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have an "ra n = r n" { apply ag; assumption }
    have am "ra m = r m" { apply ag; assumption }
    have at "ra t = r t" { apply ag; assumption }
    have c "D (WADD (r n) (r m)) /\ A2 D E (UPDATE ha (WADD (r n) (r m)) (MOD (r t) 256))" { apply ch; assumption }
    have dd "D (WADD (r n) (r m))" { cases c; assumption }
    have wr "W (WADD (r n) (r m))" { apply perm_write "R" "W" "D" "E" >> assumption }
    exists "UPDATE ha (WADD (r n) (r m)) (MOD (r t) 256)"
    conjs
    { rewrite [go_def, an, am, at]; simp [wr] }
    { cases c; assumption }
    { intro; have ne "~(q = WADD (r n) (r m))" { intro; have e "q = WADD (r n) (r m)" { assumption }; have y "D q" { rewrite [e]; assumption }; absurd }
      apply update_same; assumption } } }
qed

theorem tri_ldrq: !f p t n m K0 r A x. f p = Ldrq t n m ==> K0 t ==> K0 n ==> K0 m ==> r n + 8 * r m + 8 < WORD ==>
  (!D E h. A D E h ==> (!j. j < 8 ==> D (r n + 8 * r m + j) \/ E (r n + 8 * r m + j)) /\ load 8 h (r n + 8 * r m) = x) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r t x)) (mc A)))
proof
  intro
  have wd "r n + 8 * r m + 8 < WORD" { assumption }
  have ch "!D E h. A D E h ==> (!j. j < 8 ==> D (r n + 8 * r m + j) \/ E (r n + 8 * r m + j)) /\ load 8 h (r n + 8 * r m) = x" { assumption }
  apply tri_load "f" "p" "Ldrq t n m" "t" "x" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have an "ra n = r n" { apply ag; assumption }
    have am "ra m = r m" { apply ag; assumption }
    have c "(!j. j < 8 ==> D (r n + 8 * r m + j) \/ E (r n + 8 * r m + j)) /\ load 8 ha (r n + 8 * r m) = x" { apply ch; assumption }
    have cc "!j. j < 8 ==> D (r n + 8 * r m + j) \/ E (r n + 8 * r m + j)" { cases c; assumption }
    have rd "!j. j < 8 ==> R (r n + 8 * r m + j)" { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply cc; assumption } } }
    have hx "load 8 ha (r n + 8 * r m) = x" { cases c; assumption }
    have ok "r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> R (r n + 8 * r m + j))" { split >> assumption }
    rewrite [go_def, an, am]; simp [ok, hx] } }
qed

theorem tri_strq: !f p t n m K0 r A A2. f p = Strq t n m ==> K0 t ==> K0 n ==> K0 m ==> r n + 8 * r m + 8 < WORD ==>
  (!D E h. A D E h ==> (!j. j < 8 ==> D (r n + 8 * r m + j)) /\ A2 D E (store 8 h (r n + 8 * r m) (r t))) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (mc A2)))
proof
  intro
  have wd "r n + 8 * r m + 8 < WORD" { assumption }
  have ch "!D E h. A D E h ==> (!j. j < 8 ==> D (r n + 8 * r m + j)) /\ A2 D E (store 8 h (r n + 8 * r m) (r t))" { assumption }
  apply tri_store "f" "p" "Strq t n m" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have an "ra n = r n" { apply ag; assumption }
    have am "ra m = r m" { apply ag; assumption }
    have at "ra t = r t" { apply ag; assumption }
    have c "(!j. j < 8 ==> D (r n + 8 * r m + j)) /\ A2 D E (store 8 ha (r n + 8 * r m) (r t))" { apply ch; assumption }
    have dd "!j. j < 8 ==> D (r n + 8 * r m + j)" { cases c; assumption }
    have wr "!j. j < 8 ==> W (r n + 8 * r m + j)" { intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply dd; assumption } } }
    have ok "r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> W (r n + 8 * r m + j))" { split >> assumption }
    exists "store 8 ha (r n + 8 * r m) (r t)"
    conjs
    { rewrite [go_def, an, am, at]; simp [ok] }
    { cases c; assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem tri_ldrx: !f p t k K0 r A x. f p = Ldrx t k ==> K0 t ==> K0 31 ==> MOD (r 31) 16 = 0 ==> r 31 + k + 8 < WORD ==>
  (!D E h. A D E h ==> (!j. j < 8 ==> D (r 31 + k + j) \/ E (r 31 + k + j)) /\ load 8 h (r 31 + k) = x) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r t x)) (mc A)))
proof
  intro
  have al "MOD (r 31) 16 = 0" { assumption }
  have wd "r 31 + k + 8 < WORD" { assumption }
  have ch "!D E h. A D E h ==> (!j. j < 8 ==> D (r 31 + k + j) \/ E (r 31 + k + j)) /\ load 8 h (r 31 + k) = x" { assumption }
  apply tri_load "f" "p" "Ldrx t k" "t" "x" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have as "ra 31 = r 31" { apply ag; assumption }
    have c "(!j. j < 8 ==> D (r 31 + k + j) \/ E (r 31 + k + j)) /\ load 8 ha (r 31 + k) = x" { apply ch; assumption }
    have cc "!j. j < 8 ==> D (r 31 + k + j) \/ E (r 31 + k + j)" { cases c; assumption }
    have rd "!j. j < 8 ==> R (r 31 + k + j)" { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply cc; assumption } } }
    have hx "load 8 ha (r 31 + k) = x" { cases c; assumption }
    have ok "MOD (r 31) 16 = 0 /\ r 31 + k + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + k + j))" { conjs >> assumption }
    rewrite [go_def, as]; simp [ok, hx] } }
qed

theorem tri_strx: !f p t k K0 r A A2. f p = Strx t k ==> K0 t ==> K0 31 ==> MOD (r 31) 16 = 0 ==> r 31 + k + 8 < WORD ==>
  (!D E h. A D E h ==> (!j. j < 8 ==> D (r 31 + k + j)) /\ A2 D E (store 8 h (r 31 + k) (r t))) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (mc A2)))
proof
  intro
  have al "MOD (r 31) 16 = 0" { assumption }
  have wd "r 31 + k + 8 < WORD" { assumption }
  have ch "!D E h. A D E h ==> (!j. j < 8 ==> D (r 31 + k + j)) /\ A2 D E (store 8 h (r 31 + k) (r t))" { assumption }
  apply tri_store "f" "p" "Strx t k" >> { assumption | { simp [tame_def] } | {
    intro; have ag "!j. K0 j ==> ra j = r j" { assumption }
    have as "ra 31 = r 31" { apply ag; assumption }
    have at "ra t = r t" { apply ag; assumption }
    have c "(!j. j < 8 ==> D (r 31 + k + j)) /\ A2 D E (store 8 ha (r 31 + k) (r t))" { apply ch; assumption }
    have dd "!j. j < 8 ==> D (r 31 + k + j)" { cases c; assumption }
    have wr "!j. j < 8 ==> W (r 31 + k + j)" { intro; apply perm_write "R" "W" "D" "E" >> { assumption | { apply dd; assumption } } }
    have ok "MOD (r 31) 16 = 0 /\ r 31 + k + 8 < WORD /\ (!j. j < 8 ==> W (r 31 + k + j))" { conjs >> assumption }
    exists "store 8 ha (r 31 + k) (r t)"
    conjs
    { rewrite [go_def, as, at]; simp [ok] }
    { cases c; assumption }
    { intro; apply store_keep "D" >> assumption } } }
qed

theorem evs_arm_log: !f R W G (P:mach -> elog -> bool) s t. evs (arm f R W) G P s t ==> evs (arm f R W) G (\u x. P u x /\ x = t) s t
proof
  intro1; intro1; intro1; intro1; intro1
  have all "!s t. evs (arm f R W) G (P:mach -> elog -> bool) s t ==> evs (arm f R W) G (\u x. P u x /\ x = t) s t"
    { apply evs_induct
      { intro; apply evs_rule1; simp []; assumption }
      { intro; apply evs_rule2 >> { assumption | {
          intro; have a "arm f R W s t s1 (t1:elog)" { assumption }; unfold_at a [arm_def]
          have e2 "t1 = (t:elog)" { assumption }
          have nx "!s1 t1. arm f R W s t s1 t1 ==> evs (arm f R W) G (\u x. (P:mach -> elog -> bool) u x /\ x = t1) s1 t1" { assumption }
          have r "evs (arm f R W) G (\u x. (P:mach -> elog -> bool) u x /\ x = t1) s1 t1" { apply nx; assumption }
          unfold_at r [e2]; rewrite [e2]; assumption } } } }
  apply all
qed

theorem evs_arm_fines: !f R W G (P:mach -> elog -> bool) s t. (!p. tame (f p)) ==> fines s ==> evs (arm f R W) G P s t ==> evs (arm f R W) G (\u x. P u x /\ fines u) s t
proof
  intro; apply evs_keep >> { assumption | {
    intro; have a "arm f R W s' t' s1 (t1:elog)" { assumption }; unfold_at a [arm_def]
    have e "s1 = step s' f R W" { assumption }
    use mach_cases "s'"
    have se "s' = Mach x0 x1 x2 x3 x4" { assumption }
    have fs "fines s'" { assumption }
    rewrite [e, se, step_def]; apply go_fine >> { apply h1 | { apply fines_fine "x0" "x1" "x2" "x3" "x4"; unfold_at fs [se]; assumption } } } }
qed

theorem mc_star: !A1 A2 s K D E. sstar (mc A1) (mc A2) s K D E <=> mc (star A1 A2) s K D E
proof
  intro; split
  { intro; have a "sstar (mc A1) (mc A2) s K D E" { assumption }; unfold_at a [sstar_def, mc_def]
    have e1 "K = cup K1 K2" { assumption }
    have z1 "K1 = nob" { assumption }
    have z2 "K2 = nob" { assumption }
    unfold [mc_def, star_def]; conjs
    { rewrite [e1, z1, z2, cup_nob] }
    { exists "D1" "E1" "D2" "E2"; conjs >> assumption } }
  { intro; have a "mc (star A1 A2) s K D E" { assumption }; unfold_at a [mc_def, star_def]
    unfold [sstar_def, mc_def]
    exists "nob" "D1" "E1" "nob" "D2" "E2"
    conjs >> { { rewrite [cup_nob]; assumption } | assumption | { unfold [nob_def]; simp } | simp } }
qed

define clob (y:num) = ~(16 <= y /\ y < 64 \/ 192 <= y);

theorem not_clob: !y. ~clob y <=> 16 <= y /\ y < 64 \/ 192 <= y
proof intro; unfold [clob_def]; simp qed

theorem tri_call: !f p x qc n M Z K0 r b A (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool).
  meets2 (arm f) arm_std n M quiet (lift_z Z) qc ==> (!q. tame (f q)) ==>
  f p = Blr x ==> K0 x ==> K0 30 ==> K0 31 ==> K0 fkey ==> (!y. clob y ==> K0 y) ==>
  r x = qc ==> r 31 = b + n ==> MOD (r 31) 16 = 0 ==>
  (!ra D E h. (!j. K0 j ==> ra j = UPDATE r 30 (WADD p 4) j) ==> A D E h ==>
     (!q. M ra q ==> D q) /\ (!U V. (!q. D q ==> U q /\ V q) ==> (!q. E q ==> U q) ==> Z U V ra h (\v. B v D E))) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc (star (blank b n) A))))
    (sex (\k. sstar (pc_is (WADD p 4)) (sstar (pur (!y. K0 y /\ ~clob y ==> k y = UPDATE r 30 (WADD p 4) y)) (sstar (rgs K0 k) (mc (star (blank b n) (B (k 0))))))))
proof
  intro
  have mt "meets2 (arm f) arm_std n M quiet (lift_z Z) qc" { assumption }
  have tm "!q. tame (f q)" { assumption }
  have fp "f p = Blr x" { assumption }
  have kx "K0 x" { assumption }
  have k30 "K0 30" { assumption }
  have k31 "K0 31" { assumption }
  have kf "K0 fkey" { assumption }
  have kc "!y. clob y ==> K0 y" { assumption }
  have rx "r x = qc" { assumption }
  have rb "r 31 = b + n" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have ch "!ra D E h. (!j. K0 j ==> ra j = UPDATE r 30 (WADD p 4) j) ==> A D E h ==> (!q. M ra q ==> D q) /\ (!U V. (!q. D q ==> U q /\ V q) ==> (!q. E q ==> U q) ==> Z U V ra h (\v. (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D E))" { assumption }
  unfold [tri_def]; intro
  have pm "perm R W D E" { assumption }
  have pre "sstar (pc_is p) (sstar (rgs K0 r) (mc (star (blank b n) A))) s K D E" { assumption }
  unfold_at pre [sstar_pc, rgs_mc]
  have ek "K = K0" { assumption }
  have ps "mpc s = p" { assumption }
  have ag0 "!i. K0 i ==> regs s i = r i" { assumption }
  have st "star (blank b n) A D E (memory s)" { assumption }
  unfold_at st [star_def, blank_def]
  have ed "D = cup D1 D2" { assumption }
  have ee "E = cup E1 E2" { assumption }
  have sp "seps D1 E1 D2 E2" { assumption }
  have d1 "D1 = rng b n" { assumption }
  have e1 "E1 = nob" { assumption }
  have a2 "A D2 E2 (memory s)" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4" { assumption }
  have xp "x3 = p" { unfold_at ps [se, mpc_def]; assumption }
  have ag "!i. K0 i ==> x0 i = r i" { intro; have a "regs s i = r i" { apply ag0; assumption }; unfold_at a [se, regs_def]; assumption }
  have hx "memory s = x4" { rewrite [se, memory_def] }
  have xq "x0 x = qc" { have a "x0 x = r x" { apply ag; assumption }; rewrite [a, rx] }
  have stp "step s f R W = Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4" { rewrite [se, step_def, xp, fp, go_def, xq] }
  have fs1 "fines (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4)"
    { have a "fines (step s f R W)" { rewrite [se, step_def]; apply go_fine >> { apply tm | { apply fines_fine "x0" "x1" "x2" "x3" "x4"; have b "fines s" { assumption }; unfold_at b [se]; assumption } } }
      unfold_at a [stp]; assumption }
  have rag "!j. K0 j ==> UPDATE x0 30 (WADD p 4) j = UPDATE r 30 (WADD p 4) j"
    { intro; cases "j = 30" { have e "j = 30" { assumption }; rewrite [e, update_at] }
      { have u1 "UPDATE x0 30 (WADD p 4) j = x0 j" { apply update_same; assumption }
        have u2 "UPDATE r 30 (WADD p 4) j = r j" { apply update_same; assumption }
        rewrite [u1, u2]; apply ag; assumption } }
  have c "(!q. M (UPDATE x0 30 (WADD p 4)) q ==> D2 q) /\ (!U V. (!q. D2 q ==> U q /\ V q) ==> (!q. E2 q ==> U q) ==> Z U V (UPDATE x0 30 (WADD p 4)) x4 (\v. (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2))"
    { apply ch >> { assumption | { unfold_at a2 [hx]; assumption } } }
  have mw "!q. M (UPDATE x0 30 (WADD p 4)) q ==> D2 q" { cases c; assumption }
  have zz "!U V. (!q. D2 q ==> U q /\ V q) ==> (!q. E2 q ==> U q) ==> Z U V (UPDATE x0 30 (WADD p 4)) x4 (\v. (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2)" { cases c; assumption }
  have r31 "UPDATE x0 30 (WADD p 4) 31 = b + n"
    { have u "UPDATE x0 30 (WADD p 4) 31 = x0 31" { apply update_same; arith }; have v "x0 31 = r 31" { apply ag; assumption }; rewrite [u, v, rb] }
 have r31b "UPDATE r 30 (WADD p 4) 31 = b + n" { have u "UPDATE r 30 (WADD p 4) 31 = r 31" { apply update_same; arith }; rewrite [u, rb] }
  have pd "!q. D q ==> R q /\ W q" { unfold_at pm [perm_def]; assumption }
  have pe "!q. E q ==> R q" { have pm2 "perm R W D E" { assumption }; unfold_at pm2 [perm_def]; assumption }
  have spd "!q. ~(D1 q /\ D2 q)" { have sp2 "seps D1 E1 D2 E2" { assumption }; unfold_at sp2 [seps_def]; assumption }
  have spe "!q. ~(D1 q /\ E2 q)" { have sp2 "seps D1 E1 D2 E2" { assumption }; unfold_at sp2 [seps_def]; assumption }
  have run "evs (arm f R W) (quiet (c_args arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4)) (c_mem arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4)) t) (\u t1. c_leave arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4) u /\ (\v h1 (t2:elog). (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2 h1) (c_result arm_std u) (c_mem arm_std u) t1 /\ (!q. ~c_own arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4) n q /\ ~M (c_args arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4)) q ==> c_mem arm_std u q = c_mem arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4) q)) (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4) t"
    { apply meets2_at "arm f" "arm_std" "n" "M" "quiet" "lift_z Z" "qc" "R" "W" "Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4" "t" "\v h1 (t2:elog). (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2 h1" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; apply fines_fine "UPDATE x0 30 (WADD p 4)" "x1" "x2" "qc" "x4"; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold [stack_def]; rewrite [r31]; conjs
          { have a "MOD (r 31) 16 = 0" { assumption }; unfold_at a [rb]; assumption }
          { arith }
          { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } }
      | { rewrite [arm_std_parts, regs_def, memory_def, lift_z_def]; simp [r31, r31b]; apply zz
          { intro; have dq "D2 q" { assumption }
            have dd "D q" { rewrite [ed, cup_at]; right; assumption }
            have x "R q /\ W q" { apply pd; assumption }
            have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spd "q"; have z "D1 q /\ D2 q" { split >> assumption }; absurd }
            cases x; conjs >> assumption }
          { intro; have eq "E2 q" { assumption }
            have dd "E q" { rewrite [ee, cup_at]; right; assumption }
            have x "R q" { apply pe; assumption }
            have no "~(b + n <= q + n /\ q < b + n)" { intro; have y "D1 q" { rewrite [d1, rng_at]; arith }; use spe "q"; have z "D1 q /\ E2 q" { split >> assumption }; absurd }
            split >> assumption } } } }
  simp_at run [arm_std_parts, regs_def, memory_def, r31]
  have run2 "evs (arm f R W) (quiet (UPDATE x0 30 (WADD p 4)) x4 t) (\u t1. (((mpc u = WADD p 4 /\ abi (regs u) (UPDATE x0 30 (WADD p 4))) /\ (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) (regs u 0) D2 E2 (memory u) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE x0 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ t1 = t) /\ fines u) (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4) t"
    { apply evs_arm_fines >> { assumption | { apply evs_arm_log; assumption } } }
  apply evs_rule2; conjs >> { { unfold [canstep_def, arm_def]; exists "step s f R W" "t"; simp } | {
    intro; have a "arm f R W s (t:elog) s1 t1" { assumption }; unfold_at a [arm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et1 "t1 = (t:elog)" { assumption }
    rewrite [es1, et1, stp]
    apply evs_weak "arm f R W" "quiet (UPDATE x0 30 (WADD p 4)) x4 t" "\x. x = t" "\u t1. (((mpc u = WADD p 4 /\ abi (regs u) (UPDATE x0 30 (WADD p 4))) /\ (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) (regs u 0) D2 E2 (memory u) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE x0 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ t1 = t) /\ fines u" { intro1; take "qq"; unfold_at qq [quiet_def]; assumption } {
      intro
      have ab "abi (regs s') (UPDATE x0 30 (WADD p 4))" { assumption }
      have un "!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE x0 30 (WADD p 4)) q ==> memory s' q = x4 q" { assumption }
      have ab2 "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> regs s' y = UPDATE x0 30 (WADD p 4) y" { unfold_at ab [abi_def]; assumption }
      conjs >> { assumption | {
        exists "K" "D" "E"
        conjs
        { unfold [sex_def]; exists "regs s'"; rewrite [sstar_pc, sstar_pur, rgs_mc]; conjs >> { assumption | { intro; simp }
          | { intro; have nc "~clob y" { assumption }; unfold_at nc [not_clob]
              have e "regs s' y = UPDATE x0 30 (WADD p 4) y" { apply ab2; assumption }
              rewrite [e]; apply rag; assumption }
          | { unfold [star_def, blank_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption } } }
        { apply inside_refl }
        { unfold [keeps_def]; conjs
          { intro1; take "ny"
            have nk "~K0 i" { intro; have x "K i" { rewrite [ek]; assumption }; absurd }
            have nc "~clob i" { intro; have x "K0 i" { apply kc; assumption }; absurd }
            unfold_at nc [not_clob]
            have n30 "~(i = 30)" { intro; have e "i = 30" { assumption }; have x "K0 i" { rewrite [e]; assumption }; absurd }
            have e "regs s' i = UPDATE x0 30 (WADD p 4) i" { apply ab2; assumption }
            have u "UPDATE x0 30 (WADD p 4) i = x0 i" { apply update_same; assumption }
            rewrite [e, u, se, regs_def] }
          { intro; have x "K fkey" { rewrite [ek]; assumption }; absurd }
          { intro1; take "nd"; rewrite [hx]; apply un
            { intro; have y "D p'" { rewrite [ed, cup_at, d1, rng_at]; left; arith }; absurd }
            { intro; have y "D p'" { rewrite [ed, cup_at]; right; apply mw; assumption }; absurd } } } } } } { assumption } } }
qed

theorem tri_meets2: !f q n M Z (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) Q.
  (!s0 G. tri f (P s0 G) (Q s0 G)) ==>
  (!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\
     Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==>
     ?K D E. P s G s K D E /\ perm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u K D E. Q s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)) ==>
  meets2 (arm f) arm_std n M quiet (lift_z Z) q
proof
  intro
  have tr "!s0 G. tri f ((P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G) (Q s0 G)" { assumption }
  have en "!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==> ?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G s K D E /\ perm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u K D E. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)" { assumption }
  unfold [meets2_def, arm_std_parts, lift_z_def]; intro
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) s K D E /\ perm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en; conjs >> assumption }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
  have e "evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t"
    { apply tri_at "f" "P s (\v h1. Q' v h1 t)" >> { apply tr | assumption } }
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
define cst p (r:num -> num) z c (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) s (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  (mpc s = p /\ K = (\i. T) /\ regs s = r /\ (zf s <=> z) /\ (cf s <=> c) /\ A D E (memory s));

theorem keeps_all: !D s u. (!p. ~D p ==> memory u p = memory s p) ==> keeps (\i. T) D s u
proof intro; unfold [keeps_def]; simp []; assumption qed

theorem cst_go: !f p i r z c A p1 r1 z1 c1 A1 Q. f p = i ==> tame i ==>
  ((!y. r y < WORD) ==> !R W D E h. (!q. h q < 256) ==> A D E h ==> perm R W D E ==>
    ?h1. go i R W r z c p h = Mach r1 z1 c1 p1 h1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)) ==>
  tri f (cst p1 r1 z1 c1 A1) Q ==> tri f (cst p r z c A) Q
proof
  intro
  have gg "(!y. r y < WORD) ==> !R W D E h. (!q. h q < 256) ==> A D E h ==> perm R W D E ==> ?h1. go i R W r z c p h = Mach r1 z1 c1 p1 h1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)" { assumption }
  apply tri_seq "f" "cst p r z c A" "cst p1 r1 z1 c1 A1" "Q" >> { assumption | {
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
    intro
    have a "cst p r z c A (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    obtain "?h1. go i R W r z c p ha = Mach r1 z1 c1 p1 h1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { apply gg >> assumption }
    have g "go i R W r z c p ha = Mach r1 z1 c1 p1 h1" { assumption }
    have out "!q. ~D q ==> h1 q = ha q" { assumption }
    have fs "fines (go i R W r z c p ha)" { apply go_fine; conjs >> { assumption | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { unfold [cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; intro; apply out; assumption } } } } } }
qed

primrec pnth:
  (!k. pnth Pend k = Ro 0 0 (sq_of 0 (\i. 0))) /\
  (!x xs k. pnth (Pcons x xs) k = (if k = 0 then x else pnth xs (DIFF k 1)));

primrec pset:
  (!k y. pset Pend k y = Pend) /\
  (!x xs k y. pset (Pcons x xs) k y = (if k = 0 then Pcons y xs else Pcons x (pset xs (DIFF k 1) y)));

theorem star_d1: !A B D E h p. star A B D E h ==> (!D1 E1. A D1 E1 h ==> D1 p) ==> D p
proof
  intro; unfold_at h1 [star_def]
  have a "A D1 E1 h" { assumption }
  have d "D = cup D1 D2" { assumption }
  have x "D1 p" { apply h2 "D1" "E1"; assumption }
  rewrite [d, cup_def]; simp []; left; assumption
qed

theorem star_e1: !A B D E h p. star A B D E h ==> (!D1 E1. A D1 E1 h ==> E1 p) ==> E p
proof
  intro; unfold_at h1 [star_def]
  have a "A D1 E1 h" { assumption }
  have d "E = cup E1 E2" { assumption }
  have x "E1 p" { apply h2 "D1" "E1"; assumption }
  rewrite [d, cup_def]; simp []; left; assumption
qed

theorem star_d2: !A B D E h p. star A B D E h ==> (!D2 E2. B D2 E2 h ==> D2 p) ==> D p
proof intro; apply star_d1 "B" "A" "D" "E" "h" >> { { apply star_comm; assumption } | assumption } qed

theorem star_e2: !A B D E h p. star A B D E h ==> (!D2 E2. B D2 E2 h ==> E2 p) ==> E p
proof intro; apply star_e1 "B" "A" "D" "E" "h" >> { { apply star_comm; assumption } | assumption } qed

theorem one_rd: !x a n s i U V D E h. rep_one x U V D E h ==> (x = Mu a n s \/ x = Ro a n s) ==> i < n ==>
  a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i
proof
  intro
  cases h2
  { have e "x = Mu a n s" { assumption }
    have r "rep_one x U V D E h" { assumption }
    unfold_at r [e, rep_one_def, rep_mut_def, reads_def, rng_def]
    have rr "!i. i < n ==> U (a + i) /\ h (a + i) = sq_at s i" { assumption }
    have dd "D = (\p. a <= p /\ p < a + n)" { assumption }
    have x "U (a + i) /\ h (a + i) = sq_at s i" { apply rr; assumption }
    conjs { assumption } { left; rewrite [dd]; split >> arith } { cases x; assumption } }
  { have e "x = Ro a n s" { assumption }
    have r "rep_one x U V D E h" { assumption }
    unfold_at r [e, rep_one_def, rep_ro_def, reads_def, rng_def]
    have rr "!i. i < n ==> U (a + i) /\ h (a + i) = sq_at s i" { assumption }
    have dd "E = (\p. a <= p /\ p < a + n)" { assumption }
    have x "U (a + i) /\ h (a + i) = sq_at s i" { apply rr; assumption }
    conjs { assumption } { right; rewrite [dd]; split >> arith } { cases x; assumption } }
qed

theorem stars_rd: !xs k a n s i U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> i < n ==>
  a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s \/ pnth Pend k = Ro a n s" { assumption }; unfold_at e [pnth_def]; simp_at h4 []; arith }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"; take "il"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    have ed "D = cup D1 D2" { assumption }
    have ee "E = cup E1 E2" { assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Mu a n s \/ x0 = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have o "a + n < WORD /\ (D1 (a + i) \/ E1 (a + i)) /\ h (a + i) = sq_at s i" { apply one_rd "x0" "a" "n" "s" "i" "U" "V" "D1" "E1" "h" >> assumption }
      rewrite [ed, ee, cup_def]; simp []; cases o; conjs >> { assumption | auto } }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Mu a n s \/ pnth x1 (DIFF k 1) = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have o "a + n < WORD /\ (D2 (a + i) \/ E2 (a + i)) /\ h (a + i) = sq_at s i" { apply h1 "DIFF k 1" "a" "n" "s" "i" "U" "V" "D2" "E2" "h" >> assumption }
      rewrite [ed, ee, cup_def]; simp []; cases o; conjs >> { assumption | auto } } }
qed

theorem one_mu: !a n s U V. rep_one (Mu a n s) U V = rep_mut U V a n s
proof intro; ext; ext; ext; rewrite [rep_one_def] qed

theorem stars_wr: !xs k a n s i v U V D E h. stars xs U V D E h ==> pnth xs k = Mu a n s ==> i < n ==>
  D (a + i) /\ stars (pset xs k (Mu a n (sq_put s i v))) U V D E (UPDATE h (a + i) v)
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s" { assumption }; unfold_at e [pnth_def]; simp_at h4 [] }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"; take "il"
    have sc "star (rep_one x0 U V) (stars x1 U V) D E h" { have q "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at q [stars_def]; assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Mu a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have s2 "star (rep_mut U V a n s) (stars x1 U V) D E h" { have q "star (rep_one x0 U V) (stars x1 U V) D E h" { assumption }; unfold_at q [pk, one_mu]; assumption }
      conjs
      { apply star_d1 "rep_mut U V a n s" "stars x1 U V" "D" "E" "h" >> { assumption | { intro1; intro1; take "rm"; unfold_at rm [rep_mut_def, rng_def]; have dd "D1 = (\p. a <= p /\ p < a + n)" { assumption }; rewrite [dd]; split >> arith } } }
      { rewrite [pset_def, k0, stars_cons]; simp []; rewrite [one_mu]; apply star_store >> { assumption | apply stars_onlyin } } }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Mu a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have c "star (stars x1 U V) (rep_one x0 U V) D E h" { apply star_comm; assumption }
      have ih "!D1 E1. stars x1 U V D1 E1 h ==> D1 (a + i) /\ stars (pset x1 (DIFF k 1) (Mu a n (sq_put s i v))) U V D1 E1 (UPDATE h (a + i) v)" { intro; apply h1 >> assumption }
      conjs
      { apply star_d1 "stars x1 U V" "rep_one x0 U V" "D" "E" "h" >> { assumption | { intro; have y "D1 (a + i) /\ stars (pset x1 (DIFF k 1) (Mu a n (sq_put s i v))) U V D1 E1 (UPDATE h (a + i) v)" { apply ih; assumption }; cases y; assumption } } }
      { rewrite [pset_def, k0, stars_cons]; simp [k0]; apply star_comm
        apply frame_mem "stars x1 U V" "stars (pset x1 (DIFF k 1) (Mu a n (sq_put s i v))) U V" "rep_one x0 U V" "D" "E" "h" "UPDATE h (a + i) v" >> { assumption | apply one_onlyin | {
          intro; have y "D1 (a + i) /\ stars (pset x1 (DIFF k 1) (Mu a n (sq_put s i v))) U V D1 E1 (UPDATE h (a + i) v)" { apply ih; assumption }; cases y; assumption } | {
          intro; have y "D1 (a + i) /\ stars (pset x1 (DIFF k 1) (Mu a n (sq_put s i v))) U V D1 E1 (UPDATE h (a + i) v)" { apply ih; assumption }
          have ne "~(p = a + i)" { intro; have e "p = a + i" { assumption }; have d "D1 p" { rewrite [e]; cases y; assumption }; absurd }
          apply update_same; assumption } } } } }
qed
theorem cs_movz: !v p1 f p d n r z c A Q. f p = Movz d n ==> n < WORD ==> WADD p 4 = p1 ==> (n) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Movz d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { unfold [tame_def]; assumption } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mov: !v p1 f p d n r z c A Q. f p = Mov d n ==> WADD p 4 = p1 ==> (r n) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Mov d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_add: !v p1 f p d n m r z c A Q. f p = Add d n m ==> WADD p 4 = p1 ==> (WADD (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Add d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_sub: !v p1 f p d n m r z c A Q. f p = Sub d n m ==> WADD p 4 = p1 ==> (WSUB (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Sub d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mul: !v p1 f p d n m r z c A Q. f p = Mul d n m ==> WADD p 4 = p1 ==> (WMUL (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Mul d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_udiv: !v p1 f p d n m r z c A Q. f p = Udiv d n m ==> WADD p 4 = p1 ==> (WDIV (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Udiv d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_andx: !v p1 f p d n m r z c A Q. f p = Andx d n m ==> WADD p 4 = p1 ==> (BAND (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Andx d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_orr: !v p1 f p d n m r z c A Q. f p = Orr d n m ==> WADD p 4 = p1 ==> (BOR (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Orr d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_eor: !v p1 f p d n m r z c A Q. f p = Eor d n m ==> WADD p 4 = p1 ==> (BXOR (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Eor d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_lsr8: !v p1 f p d n r z c A Q. f p = Lsr8 d n ==> WADD p 4 = p1 ==> (DIV (r n) 256) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Lsr8 d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addi: !v p1 f p d n k r z c A Q. f p = Addi d n k ==> WADD p 4 = p1 ==> (WADD (r n) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Addi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subi: !v p1 f p d n k r z c A Q. f p = Subi d n k ==> WADD p 4 = p1 ==> (WSUB (r n) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Subi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_spadd: !v p1 f p d k r z c A Q. f p = Spadd d k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Spadd d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_adr: !v p1 f p d k r z c A Q. f p = Adr d k ==> WADD p 4 = p1 ==> (WADD p k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Adr d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subsp: !v p1 f p k r z c A Q. f p = Subsp k ==> WADD p 4 = p1 ==> (WSUB (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r 31 v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Subsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addsp: !v p1 f p k r z c A Q. f p = Addsp k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r 31 v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Addsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cseteq: !v p1 f p d r z c A Q. f p = CsetEq d ==> WADD p 4 = p1 ==> (if z then 1 else 0) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "CsetEq d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_csetlo: !v p1 f p d r z c A Q. f p = CsetLo d ==> WADD p 4 = p1 ==> (if c then 0 else 1) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "CsetLo d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cmp: !z1 c1 p1 f p n m r z c A Q. f p = Cmp n m ==> WADD p 4 = p1 ==> ((r n = r m) <=> z1) ==> ((r m <= r n) <=> c1) ==>
  tri f (cst p1 r z1 c1 A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Cmp n m" "r" "z" "c" "A" "p1" "r" "z1" "c1" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def, h2, h3, h4]; simp [] } }
qed

theorem cs_branch: !pt f p k r z c A Q. f p = Branch k ==> WADD p k = pt ==>
  tri f (cst pt r z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Branch k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h"; rewrite [go_def, h2]; simp [] } }
qed

theorem cs_bne: !p1 pt f p k r z c A Q. f p = Bne k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> tri f (cst p1 r z c A) Q) ==> (~z ==> tri f (cst pt r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go "f" "p" "Bne k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go "f" "p" "Bne k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_blo: !p1 pt f p k r z c A Q. f p = Blo k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tri f (cst p1 r z c A) Q) ==> (~c ==> tri f (cst pt r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go "f" "p" "Blo k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go "f" "p" "Blo k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_bhs: !p1 pt f p k r z c A Q. f p = Bhs k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tri f (cst pt r z c A) Q) ==> (~c ==> tri f (cst p1 r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go "f" "p" "Bhs k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go "f" "p" "Bhs k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_cbz: !p1 pt f p n k r z c A Q. f p = Cbz n k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (r n = 0 ==> tri f (cst pt r z c A) Q) ==> (~(r n = 0) ==> tri f (cst p1 r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "r n = 0"
  { have zz "r n = 0" { assumption }
    apply cst_go "f" "p" "Cbz n k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(r n = 0)" { assumption }
    apply cst_go "f" "p" "Cbz n k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_ret: !f p r z c A Q. f p = Ret ==> (!D E h. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h) (\i. T) D E) ==>
  tri f (cst p r z c A) Q
proof
  intro
  have qq "!D E h. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h) (\i. T) D E" { assumption }
  apply tri_go "f" "p" "Ret" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
    intro
    have a "cst p r z c A (Mach ra za ca p ha) K D E" { assumption }; unfold_at a [cst_def, regs_def, memory_def, zf_def, cf_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    have fs "fines (go Ret R W r z c p ha)" { apply go_fine; conjs >> { simp [tame_def] | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [go_def]; exists "K" "D" "E"
      conjs
      { rewrite [ek]; apply qq >> assumption }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; intro; simp [] } } } }
qed

theorem cs_ldrb0: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==>
  tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go "f" "p" "Ldrb t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | arith } }
    have rr "R (a + i)" { apply perm_read "R" "W" "D" "E" >> { assumption | { cases rd; assumption } } }
    exists "h"; rewrite [go_def, ad, h2]; simp [rr]; cases rd; conjs >> { assumption | { intro; simp } } } }
qed

theorem fines_mem: !s. fines s ==> !q. memory s q < 256
proof
  intro1; intro
  use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4" { assumption }
  have a "fines s" { assumption }
  unfold_at a [se, fines_def, fine_def]
  rewrite [se, memory_def]; apply h4
qed

theorem cs_know: !f p r z c A Q X. (!D E h. A D E h ==> (!q. h q < 256) ==> X) ==> (X ==> tri f (cst p r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  have k "!D E h. A D E h ==> (!q. h q < 256) ==> X" { assumption }
  have t "X ==> tri f (cst p r z c A) Q" { assumption }
  unfold [tri_def]; intro
  have a "cst p r z c A s K D E" { assumption }
  unfold_at a [cst_def]
  have x "X" { apply k "D" "E" "memory s" >> { assumption | { apply fines_mem; assumption } } }
  have tt "tri f (cst p r z c A) Q" { apply t; assumption }
  apply tri_at "f" "cst p r z c A" "Q" >> { assumption | { unfold [cst_def]; conjs >> assumption } }
qed

theorem cs_ldrb: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ldrb t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> r b + r x = a + i ==> i < n ==>
  (sq_at s i < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have pk "pnth xs k = Mu a n s \/ pnth xs k = Ro a n s" { assumption }
  have nx "sq_at s i < 256 ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < 256"
  { intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have hb "!q. h q < 256" { assumption }
    have b "h (a + i) < 256" { apply hb }
    cases rd; arith }
  { intro; apply cs_ldrb0 "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strb: !k a n s i ys p1 f p t b x r z c xs U V Q. f p = Strb t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Mu a n s ==> r b + r x = a + i ==> i < n ==> pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Mu a n (sq_put s i (MOD (r t) 256))) = ys" { assumption }
  apply cst_go "f" "p" "Strb t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + n < WORD /\ (D (a + i) \/ E (a + i)) /\ h (a + i) = sq_at s i" { apply stars_rd "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> { assumption | { left; assumption } } }
    have wr "D (a + i) /\ stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { apply stars_wr >> assumption }
    have wy "stars ys U V D E (UPDATE h (a + i) (MOD (r t) 256))" { have w0 "stars (pset xs k (Mu a n (sq_put s i (MOD (r t) 256)))) U V D E (UPDATE h (a + i) (MOD (r t) 256))" { cases wr; assumption }; unfold_at w0 [ey]; assumption }
    have ad "WADD (r b) (r x) = a + i" { apply wadd_small >> { assumption | { cases rd; arith } } }
    have ww "W (a + i)" { apply perm_write "R" "W" "D" "E" >> { assumption | { cases wr; assumption } } }
    exists "UPDATE h (a + i) (MOD (r t) 256)"; rewrite [go_def, ad, h2]; simp [ww]; cases wr; conjs >> { assumption | { intro; apply update_same; intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd } } } }
qed

theorem dead: !a b. ~a ==> a ==> b
proof intro; absurd qed

theorem wadd_fwd: !q k c off. k + off = c ==> q + c < WORD ==> WADD (q + k) off = q + c
proof intro; apply wadd_small >> arith qed

theorem wadd_bwd: !q k c off d. c + d = k ==> off + d = WORD ==> q + k < WORD ==> WADD (q + k) off = q + c
proof
  intro; unfold [WADD_def]
  have e "q + k + off = (q + c) + WORD" { arith }
  rewrite [e]; apply arith_mod "q + c + WORD" "WORD" "1" >> arith
qed
theorem rng_reads: !U a n (p:num). (!i. i < n ==> U (a + i)) ==> a <= p /\ p < a + n ==> U p
proof
  intro
  have e "p = a + DIFF p a" { apply diff_spec; assumption }
  obtain "?d. p = a + d" { exists "DIFF p a"; assumption }
  have e2 "p = a + d" { assumption }
  rewrite [e2]; apply h1; arith
qed

theorem one_perm: !x U V D E h. rep_one x U V D E h ==> (!p. D p ==> U p /\ V p) /\ (!p. E p ==> U p)
proof
  apply piece_induct
  { intro; unfold_at h1 [rep_one_def, rep_ro_def, reads_def, rng_def]
    have dd "D = nob" { assumption }
    have ee "E = (\p. x0 <= p /\ p < x0 + x1)" { assumption }
    have rr "!i. i < x1 ==> U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { assumption }
    conjs
    { rewrite [dd, nob_def]; simp [] }
    { rewrite [ee]; intro; apply rng_reads "U" "x0" "x1" >> { { intro; have y "U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { apply rr; assumption }; cases y; assumption } | assumption } } }
  { intro; unfold_at h1 [rep_one_def, rep_mut_def, reads_def, rng_def]
    have dd "D = (\p. x0 <= p /\ p < x0 + x1)" { assumption }
    have ee "E = nob" { assumption }
    have rr "!i. i < x1 ==> U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { assumption }
    have vv "!i. i < x1 ==> V (x0 + i)" { assumption }
    conjs
    { rewrite [dd]; intro; split
      { apply rng_reads "U" "x0" "x1" >> { { intro; have y "U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { apply rr; assumption }; cases y; assumption } | assumption } }
      { apply rng_reads "V" "x0" "x1" >> { { intro; apply vv; assumption } | assumption } } }
    { rewrite [ee, nob_def]; simp [] } }
  { intro; unfold_at h1 [rep_one_def, rep_wro_def, readq_def, rng_def]
    have dd "D = nob" { assumption }
    have ee "E = (\p. x0 <= p /\ p < x0 + 8 * x1)" { assumption }
    have rr "!p. x0 <= p /\ p < x0 + 8 * x1 ==> U p" { assumption }
    conjs
    { rewrite [dd, nob_def]; simp [] }
    { rewrite [ee]; intro; apply rr >> assumption } }
  { intro; unfold_at h1 [rep_one_def, rep_wmut_def, readq_def, rng_def]
    have dd "D = (\p. x0 <= p /\ p < x0 + 8 * x1)" { assumption }
    have ee "E = nob" { assumption }
    have rr "!p. x0 <= p /\ p < x0 + 8 * x1 ==> U p" { assumption }
    have vv "!p. x0 <= p /\ p < x0 + 8 * x1 ==> V p" { assumption }
    conjs
    { rewrite [dd]; intro; split >> { { apply rr >> assumption } | { apply vv >> assumption } } }
    { rewrite [ee, nob_def]; simp [] } }
qed

theorem stars_perm: !xs U V D E h. stars xs U V D E h ==> (!p. D p ==> U p /\ V p) /\ (!p. E p ==> U p)
proof
  apply pieces_induct
  { intro; unfold_at h1 [stars_def, emp_def]; have dd "D = nob" { assumption }; have ee "E = nob" { assumption }; rewrite [dd, ee, nob_def]; simp [] }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    have ed "D = cup D1 D2" { assumption }
    have ee "E = cup E1 E2" { assumption }
    have a "(!p. D1 p ==> U p /\ V p) /\ (!p. E1 p ==> U p)" { apply one_perm "x0" "U" "V" "D1" "E1" "h"; assumption }
    have b "(!p. D2 p ==> U p /\ V p) /\ (!p. E2 p ==> U p)" { apply h1 "U" "V" "D2" "E2" "h"; assumption }
    have a1 "!p. D1 p ==> U p /\ V p" { cases a; assumption }
    have a2 "!p. E1 p ==> U p" { cases a; assumption }
    have b1 "!p. D2 p ==> U p /\ V p" { cases b; assumption }
    have b2 "!p. E2 p ==> U p" { cases b; assumption }
    rewrite [ed, ee, cup_def]
    conjs
    { intro1; take "o"; cases o { apply a1; assumption } { apply b1; assumption } }
    { intro1; take "o"; cases o { apply a2; assumption } { apply b2; assumption } } }
qed

define fpost (r0:num -> num) (G:num -> (num -> num) -> bool) (u:mach) (K:num -> bool) (D:num -> bool) (E:num -> bool) = (mpc u = r0 30 /\ abi (regs u) r0 /\ G (regs u 0) (memory u));

theorem perm_of: !U V R W D E. (!p. D p ==> U p /\ V p) /\ (!p. E p ==> U p) ==> (!p. U p ==> R p) ==> (!p. V p ==> W p) ==> perm R W D E
proof
  intro; unfold [perm_def]
  have a "!p. D p ==> U p /\ V p" { assumption }
  have b "!p. E p ==> U p" { assumption }
  have c "!p. U p ==> R p" { assumption }
  have d "!p. V p ==> W p" { assumption }
  conjs
  { intro; have y "U p /\ V p" { apply a; assumption }; cases y; split { apply c; assumption } { apply d; assumption } }
  { intro; apply c; apply b; assumption }
qed

theorem stars_rw: !xs R W (X:num -> bool) (Y:num -> bool) D E h. stars xs (\p. R p /\ X p) (\p. W p /\ Y p) D E h ==> perm R W D E
proof
  intro
  have pm "(!p. D p ==> (\p. R p /\ X p) p /\ (\p. W p /\ Y p) p) /\ (!p. E p ==> (\p. R p /\ X p) p)" { apply stars_perm "xs" "\p. R p /\ X p" "\p. W p /\ Y p" "D" "E" "h"; assumption }
  unfold [perm_def]
  cases pm
  simp_at h2 []; simp_at h3 []
  have a "!p. D p ==> (R p /\ X p) /\ W p /\ Y p" { assumption }
  have b "!p. E p ==> R p /\ X p" { assumption }
  conjs
  { intro; have y "(R p /\ X p) /\ W p /\ Y p" { apply a; assumption }; cases y; split >> assumption }
  { intro; have y "R p /\ X p" { apply b; assumption }; cases y; assumption }
qed

theorem tri_leaf: !f q n M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool).
  (!r z c x U V G. B r x G ==> tri f (cst q r z c (stars (L r x) U V)) (fpost r G)) ==>
  (!U V r h G. Z U V r h G ==> ?x. holds (stars (L r x) U V) h /\ B r x G) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets f q n M Z
proof
  intro
  have t1 "!r z c x U V G. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G ==> tri f (cst q r z c (stars ((L:(num -> num) -> 'a -> pieces) r x) U V)) (fpost r G)" { assumption }
  have t2 "!U V r h G. Z U V r h G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  apply any_meets
  have m "meets2 (arm f) arm_std n M quiet (lift_z Z) q" {
    apply tri_meets2 "f" "q" "n" "M" "Z" "\s0 G s K D E. ?x U V. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s0) x G /\ cst q (regs s0) (zf s0) (cf s0) (stars ((L:(num -> num) -> 'a -> pieces) (regs s0) x) U V) s K D E" "\s0 G. fpost (regs s0) G"
    { intro1; intro1; unfold [tri_def]; intro
      apply tri_at "f" "cst q (regs s0) (zf s0) (cf s0) (stars ((L:(num -> num) -> 'a -> pieces) (regs s0) x) U V)" "fpost (regs s0) G" >> { { apply t1; assumption } | assumption } }
    { intro
      have zz "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G" { assumption }
      obtain "?x. holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31))) (memory s) /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s) x G" { apply t2; assumption }
      have hh "holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31))) (memory s)" { assumption }
      unfold_at hh [holds_def]
      have st "stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) D E (memory s)" { assumption }
      have pm "(!p. D p ==> (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) p /\ (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) p) /\ (!p. E p ==> (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) p)" { apply stars_perm "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      have fd "D = feet_d ((L:(num -> num) -> 'a -> pieces) (regs s) x)" { apply stars_foot "L (regs s) x" "\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      exists "\i:num. T" "D" "E"
      conjs
      { exists "x" "\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)"; conjs >> { assumption | { unfold [cst_def]; conjs >> { assumption | simp } } } }
      { apply stars_rw "L (regs s) x" "R" "W" "\p. ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. ~(regs s 31 <= p + n /\ p < regs s 31)" "D" "E" "memory s"; assumption }
      { intro; right; apply t3 "regs s" "x"; have dp "D p" { assumption }; unfold_at dp [fd]; assumption } }
    { intro; have y "fpost (regs s) G u K D E" { assumption }; unfold_at y [fpost_def]; conjs >> assumption } }
  unfold_at m [arm_any]; assumption
qed

theorem abi_same: !r. abi r r
proof intro; unfold [abi_def]; intro; simp [] qed

theorem abi_low: !k r d v. d < 16 ==> abi k r ==> abi (UPDATE k d v) r
proof
  intro; unfold_at h2 [abi_def]; unfold [abi_def]; intro
  have ne "~(y = d)" { intro; have e "y = d" { assumption }; cases h3 >> arith }
  have u "UPDATE k d v y = k y" { apply update_same; assumption }; rewrite [u]; apply h2; assumption
qed
