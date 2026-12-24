primrec zf: (!r z c p h nf vf. zf (Mach r z c p h nf vf) <=> z);

primrec cf: (!r z c p h nf vf. cf (Mach r z c p h nf vf) <=> c);

primrec nfl: (!r z c p h nf vf. nfl (Mach r z c p h nf vf) <=> nf);

primrec vfl: (!r z c p h nf vf. vfl (Mach r z c p h nf vf) <=> vf);

define fkey = 4096;

define rwperm (R:num -> bool) (W:num -> bool) (D:num -> bool) (E:num -> bool) = ((!p. D p ==> R p /\ W p) /\ (!p. E p ==> R p));

define inside (K1:num -> bool) (D1:num -> bool) (E1:num -> bool) (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  ((!i. K1 i ==> K i) /\ (!p. D1 p ==> D p) /\ (!p. E1 p ==> D p \/ E p));

define keeps (K:num -> bool) (D:num -> bool) s u =
  ((!i. ~K i ==> regs u i = regs s i) /\ (~K fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s) /\ (!p. ~D p ==> memory u p = memory s p));

define tri (f:num -> instr) (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !R W s (t:elog) K D E. fines s /\ P s K D E /\ rwperm R W D E ==>
    evs (arm f R W) (\x. x = t) (\u x. x = t /\ fines u /\ (?K1 D1 E1. Q u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s t;

define sstar (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E =
  ?K1 D1 E1 K2 D2 E2. K = cup K1 K2 /\ D = cup D1 D2 /\ E = cup E1 E2 /\ (!i. ~(K1 i /\ K2 i)) /\ seps D1 E1 D2 E2 /\ P s K1 D1 E1 /\ Q s K2 D2 E2;

define slocal (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) =
  !s u K D E. P s K D E /\ (!i. K i ==> regs u i = regs s i) /\ (K fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s) /\
    (!p. D p \/ E p ==> memory u p = memory s p) ==> P u K D E;

define sor (P:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Q:mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E =
  (P s K D E \/ Q s K D E);

define sex (P:'a -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s K D E = ?x. P x s K D E;

define pc_is p s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (mpc s = p /\ K = nob /\ D = nob /\ E = nob);

define pur b (s:mach) (K:num -> bool) (D:num -> bool) (E:num -> bool) = (b /\ K = nob /\ D = nob /\ E = nob);

define rgs K0 (r:num -> num) s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (K = K0 /\ D = nob /\ E = nob /\ (!i. K0 i ==> regs s i = r i));

define flg z c s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (K = (\i. i = fkey) /\ D = nob /\ E = nob /\ (zf s <=> z) /\ (cf s <=> c));

define flgs z c nf vf s (K:num -> bool) (D:num -> bool) (E:num -> bool) = (flg z c s K D E /\ (nfl s <=> nf) /\ (vfl s <=> vf));

define mc (A:(num -> bool) -> (num -> bool) -> (num -> num) -> bool) s (K:num -> bool) D E = (K = nob /\ A D E (memory s));

define blank b n (D:num -> bool) (E:num -> bool) (h:num -> num) = (D = rng b n /\ E = nob);

theorem perm_inside: !R W D E K1 D1 E1 K. rwperm R W D E ==> inside K1 D1 E1 K D E ==> rwperm R W D1 E1
proof
  intro; unfold_at h1 [rwperm_def]; unfold_at h2 [inside_def]; unfold [rwperm_def]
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
  have f1 "~K fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { assumption }
  have m1 "!p. ~D p ==> memory u p = memory s p" { assumption }
  have r2 "!i. ~K1 i ==> regs v i = regs u i" { assumption }
  have f2 "~K1 fkey ==> zf v = zf u /\ cf v = cf u /\ nfl v = nfl u /\ vfl v = vfl u" { assumption }
  have m2 "!p. ~D1 p ==> memory v p = memory u p" { assumption }
  conjs
  { intro; have n1 "~K1 i" { intro; have x "K i" { apply k1; assumption }; absurd }
    have e1 "regs v i = regs u i" { apply r2; assumption }
    have e2 "regs u i = regs s i" { apply r1; assumption }
    rewrite [e1, e2] }
  { intro; have n1 "~K1 fkey" { intro; have x "K fkey" { apply k1; assumption }; absurd }
    have e1 "zf v = zf u /\ cf v = cf u /\ nfl v = nfl u /\ vfl v = vfl u" { apply f2; assumption }
    have e2 "zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { apply f1; assumption }
    cases e1; cases e2; conjs >> simp }
  { intro; have n1 "~D1 p" { intro; have x "D p" { apply d1; assumption }; absurd }
    have e1 "memory v p = memory u p" { apply m2; assumption }
    have e2 "memory u p = memory s p" { apply m1; assumption }
    rewrite [e1, e2] }
qed

theorem tri_step: !f P Q. (!R W s K D E. fines s /\ P s K D E /\ rwperm R W D E ==>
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

theorem tri_at: !f P Q R W s (t:elog) K D E. tri f P Q ==> fines s ==> P s K D E ==> rwperm R W D E ==>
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
    have pm "rwperm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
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
  have f1 "~K1 fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { assumption }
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

theorem perm_left: !R W D1 E1 D2 E2. rwperm R W (cup D1 D2) (cup E1 E2) ==> rwperm R W D1 E1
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
  have pm "rwperm R W D1 E1" { apply perm_left "R" "W" "D1" "E1" "D2" "E2"; have x "rwperm R W D E" { assumption }; unfold_at x [ed, ee]; assumption }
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

theorem slocal_at: !A s u K D E. slocal A ==> A s K D E ==> (!i. K i ==> regs u i = regs s i) ==> (K fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s) ==>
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
  have ff "K fkey ==> zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { assumption }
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
  have a "zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { apply h7; assumption }
  cases a; conjs >> { assumption | simp }
qed

theorem slocal_flgs: !z c nf vf. slocal (flgs z c nf vf)
proof
  intro; unfold [slocal_def, flgs_def, flg_def]; intro
  have e "K = (\i. i = fkey)" { assumption }
  have k "K fkey" { rewrite [e] }
  have a "zf u = zf s /\ cf u = cf s /\ nfl u = nfl s /\ vfl u = vfl s" { apply h9; assumption }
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

theorem fines_fine: !r z c p h nf vf. fines (Mach r z c p h nf vf) ==> fine r h
proof intro; unfold_at h1 [fines_def]; assumption qed

theorem tri_go: !f p i P Q. f p = i ==> (!s K D E. P s K D E ==> mpc s = p) ==>
  (!R W ra za ca ha K D E nfa vfa. fine ra ha /\ P (Mach ra za ca p ha nfa vfa) K D E /\ rwperm R W D E ==>
    fines (go i R W ra za ca p ha nfa vfa) /\ (?K1 D1 E1. Q (go i R W ra za ca p ha nfa vfa) K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D (Mach ra za ca p ha nfa vfa) (go i R W ra za ca p ha nfa vfa))) ==>
  tri f P Q
proof
  intro; apply tri_step; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pp "mpc s = p" { apply h2 "s" "K" "D" "E"; assumption }
  have xp "x3 = p" { unfold_at pp [se, mpc_def]; assumption }
  have st "step s f R W = go i R W x0 x1 x2 p x4 x5 x6" { rewrite [se, step_def, xp, h1] }
  have fn "fine x0 x4" { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have a "fines s" { assumption }; unfold_at a [se]; assumption }
  rewrite [st]; rewrite [se]; rewrite [xp]
  apply h3 >> { assumption | { have a "P s K D E" { assumption }; unfold_at a [se, xp]; assumption } }
qed

theorem pc_rgs: !p K0 r s K D E. sstar (pc_is p) (rgs K0 r) s K D E <=> mpc s = p /\ K = K0 /\ D = nob /\ E = nob /\ (!i. K0 i ==> regs s i = r i)
proof intro; rewrite [sstar_pc, rgs_def] qed

theorem tri_set: !f p i d (v:(num -> num) -> num) K0 r. f p = i ==> tame i ==> K0 d ==>
  (!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d (v ra)) za ca (WADD p 4) ha nfa vfa) ==>
  (!ra. (!j. K0 j ==> ra j = r j) ==> v ra = v r) ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (WADD p 4)) (rgs K0 (UPDATE r d (v r))))
proof
  intro
  have kd "K0 d" { assumption }
  have vv "!ra. (!j. K0 j ==> ra j = r j) ==> (v:(num -> num) -> num) ra = v r" { assumption }
  have tm "tame i" { assumption }
  have gg "!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d ((v:(num -> num) -> num) ra)) za ca (WADD p 4) ha nfa vfa" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (rgs K0 r) s K D E" { assumption }; unfold_at a [pc_rgs]; assumption } | {
    intro
    have a "sstar (pc_is p) (rgs K0 r) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [pc_rgs, regs_def]
    have ek "K = K0" { assumption }
    have ed "D = nob" { assumption }
    have ee "E = nob" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g "go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d ((v:(num -> num) -> num) ra)) za ca (WADD p 4) ha nfa vfa" { apply gg }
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
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs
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

theorem rgs_flgs: !K0 r z c nf vf s K D E. sstar (rgs K0 r) (flgs z c nf vf) s K D E <=>
  sstar (rgs K0 r) (flg z c) s K D E /\ (nfl s <=> nf) /\ (vfl s <=> vf)
proof
  intro; unfold [sstar_def, flgs_def]; split
  { intro; conjs >> { { exists "K1" "D1" "E1" "K2" "D2" "E2"; conjs >> assumption } | assumption } }
  { intro; exists "K1" "D1" "E1" "K2" "D2" "E2"; conjs >> assumption }
qed

theorem tri_cmp: !f p n m K0 r z c. f p = Cmp n m ==> K0 n ==> K0 m ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (flgs (r n = r m) (r m <= r n) (aneg 1 (MOD (asum 1 1 (r n) (r m) T) (alim 1))) (aov 1 1 (r n) (r m) T))))
proof
  intro
  have kn "K0 n" { assumption }
  have km "K0 m" { assumption }
  apply tri_go "f" "p" "Cmp n m" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [sstar_pc, rgs_flg, regs_def]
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
      { rewrite [sstar_pc, rgs_flgs, rgs_flg, mpc_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, an, am]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs >> { { intro; simp } | { intro; have x "K fkey" { rewrite [ek, cup_at]; right; simp }; absurd } } } } } }
qed

theorem tri_fset: !f p i d (v:bool -> bool -> num) K0 r z c. f p = i ==> tame i ==> K0 d ==>
  (!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d (v za ca)) za ca (WADD p 4) ha nfa vfa) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (flg z c))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d (v z c))) (flg z c)))
proof
  intro
  have kd "K0 d" { assumption }
  have gg "!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d ((v:bool -> bool -> num) za ca)) za ca (WADD p 4) ha nfa vfa" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (flg z c)) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [sstar_pc, rgs_flg, regs_def, zf_def, cf_def, nfl_def, vfl_def]
    have ek "K = cup K0 (\i. i = fkey)" { assumption }
    have ag "!i. K0 i ==> ra i = r i" { assumption }
    have ez "za <=> z" { assumption }
    have ec "ca <=> c" { assumption }
    have g "go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d ((v:bool -> bool -> num) za ca)) za ca (WADD p 4) ha nfa vfa" { apply gg }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_flg, mpc_def, regs_def, zf_def, cf_def, nfl_def, vfl_def]; conjs >> { simp | assumption | { intro; cases "i' = (d:num)"
        { have e "i' = (d:num)" { assumption }; rewrite [e, update_at, ez, ec] }
        { have u1 "UPDATE ra d ((v:bool -> bool -> num) za ca) i' = ra i'" { apply update_same; assumption }
          have u2 "UPDATE r d ((v:bool -> bool -> num) z c) i' = r i'" { apply update_same; assumption }
          rewrite [u1, u2]; apply ag; assumption } } } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs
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
  (!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach ra za ca (g ra) ha nfa vfa) ==>
  (!ra. (!j. K0 j ==> ra j = r j) ==> g ra = g r) ==>
  tri f (sstar (pc_is p) (rgs K0 r)) (sstar (pc_is (g r)) (rgs K0 r))
proof
  intro
  have vv "!ra. (!j. K0 j ==> ra j = r j) ==> (g:(num -> num) -> num) ra = g r" { assumption }
  have gg "!R W ra za ca ha nfa vfa. go i R W ra za ca p ha nfa vfa = Mach ra za ca ((g:(num -> num) -> num) ra) ha nfa vfa" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (rgs K0 r) s K D E" { assumption }; unfold_at a [pc_rgs]; assumption } | {
    intro
    have a "sstar (pc_is p) (rgs K0 r) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [pc_rgs, regs_def]
    have ek "K = K0" { assumption }
    have ed "D = nob" { assumption }
    have ee "E = nob" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g1 "go i R W ra za ca p ha nfa vfa = Mach ra za ca ((g:(num -> num) -> num) ra) ha nfa vfa" { apply gg }
    have fv "(g:(num -> num) -> num) ra = g r" { apply vv; assumption }
    conjs
    { apply go_fine >> assumption }
    { rewrite [g1]; exists "K0" "nob" "nob"
      conjs
      { rewrite [pc_rgs, mpc_def, regs_def, fv]; conjs >> { simp | { intro; apply ag; assumption } } }
      { rewrite [ek, ed, ee]; apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs >> { intro; simp } } } } }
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
  (!R W ra za ca ha D E nfa vfa. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> rwperm R W D E ==> go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d x) za ca (WADD p 4) ha nfa vfa) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 (UPDATE r d x)) (mc A)))
proof
  intro
  have kd "K0 d" { assumption }
  have gg "!R W ra za ca ha D E nfa vfa. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> rwperm R W D E ==> go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d x) za ca (WADD p 4) ha nfa vfa" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [sstar_pc, rgs_mc, regs_def, memory_def]
    have ek "K = K0" { assumption }
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    have g "go i R W ra za ca p ha nfa vfa = Mach (UPDATE ra d x) za ca (WADD p 4) ha nfa vfa" { apply gg "R" "W" "ra" "za" "ca" "ha" "D" "E" >> assumption }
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
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs
        { intro1; rewrite [ek]; intro; have ne "~(i' = (d:num))" { intro; have e "i' = (d:num)" { assumption }; have y "K0 i'" { rewrite [e]; assumption }; absurd }
          apply update_same; assumption }
        { intro; simp }
        { intro; simp } } } } }
qed

theorem tri_store: !f p i K0 r A A2. f p = i ==> tame i ==>
  (!R W ra za ca ha D E nfa vfa. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> rwperm R W D E ==>
    ?h1. go i R W ra za ca p ha nfa vfa = Mach ra za ca (WADD p 4) h1 nfa vfa /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)) ==>
  tri f (sstar (pc_is p) (sstar (rgs K0 r) (mc A))) (sstar (pc_is (WADD p 4)) (sstar (rgs K0 r) (mc A2)))
proof
  intro
  have gg "!R W ra za ca ha D E nfa vfa. (!j. K0 j ==> ra j = r j) ==> A D E ha ==> rwperm R W D E ==> ?h1. go i R W ra za ca p ha nfa vfa = Mach ra za ca (WADD p 4) h1 nfa vfa /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { assumption }
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) s K D E" { assumption }; unfold_at a [sstar_pc]; assumption } | {
    intro
    have a "sstar (pc_is p) (sstar (rgs K0 r) (mc A)) (Mach ra za ca p ha nfa vfa) K D E" { assumption }; unfold_at a [sstar_pc, rgs_mc, regs_def, memory_def]
    have ag "!j. K0 j ==> ra j = r j" { assumption }
    obtain "?h1. go i R W ra za ca p ha nfa vfa = Mach ra za ca (WADD p 4) h1 nfa vfa /\ A2 D E h1 /\ (!q. ~D q ==> h1 q = ha q)" { apply gg "R" "W" "ra" "za" "ca" "ha" "D" "E" >> assumption }
    have g "go i R W ra za ca p ha nfa vfa = Mach ra za ca (WADD p 4) h1 nfa vfa" { assumption }
    have out "!q. ~D q ==> h1 q = ha q" { assumption }
    have fs "fines (go i R W ra za ca p ha nfa vfa)" { apply go_fine >> assumption }
    conjs
    { assumption }
    { rewrite [g]; exists "K" "D" "E"
      conjs
      { rewrite [sstar_pc, rgs_mc, mpc_def, regs_def, memory_def]; conjs >> { simp | assumption } }
      { apply inside_refl }
      { unfold [keeps_def, regs_def, zf_def, cf_def, nfl_def, vfl_def, memory_def]; conjs >> { { intro; simp } | { intro; apply out; assumption } } } } } }
qed

theorem perm_read: !R W D E a. rwperm R W D E ==> D a \/ E a ==> R a
proof
  intro; unfold_at h1 [rwperm_def]
  have a1 "!p. D p ==> R p /\ W p" { assumption }
  have a2 "!p. E p ==> R p" { assumption }
  cases h2 { have x "R a /\ W a" { apply a1; assumption }; cases x; assumption } { apply a2; assumption }
qed

theorem perm_write: !R W D E a. rwperm R W D E ==> D a ==> W a
proof
  intro; unfold_at h1 [rwperm_def]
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
    have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have fs "fines s'" { assumption }
    rewrite [e, se, step_def]; apply go_fine >> { apply h1 | { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; unfold_at fs [se]; assumption } } } }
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
  have pm "rwperm R W D E" { assumption }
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
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have xp "x3 = p" { unfold_at ps [se, mpc_def]; assumption }
  have ag "!i. K0 i ==> x0 i = r i" { intro; have a "regs s i = r i" { apply ag0; assumption }; unfold_at a [se, regs_def]; assumption }
  have hx "memory s = x4" { rewrite [se, memory_def] }
  have xq "x0 x = qc" { have a "x0 x = r x" { apply ag; assumption }; rewrite [a, rx] }
  have stp "step s f R W = Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { rewrite [se, step_def, xp, fp, go_def, xq] }
  have fs1 "fines (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6)"
    { have a "fines (step s f R W)" { rewrite [se, step_def]; apply go_fine >> { apply tm | { apply fines_fine "x0" "x1" "x2" "x3" "x4" "x5" "x6"; have b "fines s" { assumption }; unfold_at b [se]; assumption } } }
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
  have pd "!q. D q ==> R q /\ W q" { unfold_at pm [rwperm_def]; assumption }
  have pe "!q. E q ==> R q" { have pm2 "rwperm R W D E" { assumption }; unfold_at pm2 [rwperm_def]; assumption }
  have spd "!q. ~(D1 q /\ D2 q)" { have sp2 "seps D1 E1 D2 E2" { assumption }; unfold_at sp2 [seps_def]; assumption }
  have spe "!q. ~(D1 q /\ E2 q)" { have sp2 "seps D1 E1 D2 E2" { assumption }; unfold_at sp2 [seps_def]; assumption }
  have run "evs (arm f R W) (quiet (c_args arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) t) (\u t1. c_leave arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 (t2:elog). (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2 h1) (c_result arm_std u) (c_mem arm_std u) t1 /\ (!q. ~c_own arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem arm_std u q = c_mem arm_std (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6) t"
    { apply meets2_at "arm f" "arm_std" "n" "M" "quiet" "lift_z Z" "qc" "R" "W" "Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t" "\v h1 (t2:elog). (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) v D2 E2 h1" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; apply fines_fine "UPDATE x0 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption }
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
  have run2 "evs (arm f R W) (quiet (UPDATE x0 30 (WADD p 4)) x4 t) (\u t1. (((mpc u = WADD p 4 /\ abi (regs u) (UPDATE x0 30 (WADD p 4))) /\ (B:num -> (num -> bool) -> (num -> bool) -> (num -> num) -> bool) (regs u 0) D2 E2 (memory u) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE x0 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ t1 = t) /\ fines u) (Mach (UPDATE x0 30 (WADD p 4)) x1 x2 qc x4 x5 x6) t"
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
     ?K D E. P s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u K D E. Q s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)) ==>
  meets2 (arm f) arm_std n M quiet (lift_z Z) q
proof
  intro
  have tr "!s0 G. tri f ((P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G) (Q s0 G)" { assumption }
  have en "!R W s G. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) G ==> ?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u K D E. (Q:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u)" { assumption }
  unfold [meets2_def, arm_std_parts, lift_z_def]; intro
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> bool) -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s (\v h1. Q' v h1 t) s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en; conjs >> assumption }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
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
  ((!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==>
    ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)) ==>
  tri f (cst p1 r1 z1 c1 A1) Q ==> tri f (cst p r z c A) Q
proof
  intro
  have gg "(!y. r y < WORD) ==> !R W D E h nf vf. (!q. h q < 256) ==> A D E h ==> rwperm R W D E ==> ?h1 nf1 vf1. go i R W r z c p h nf vf = Mach r1 z1 c1 p1 h1 nf1 vf1 /\ A1 D E h1 /\ (!q. ~D q ==> h1 q = h q)" { assumption }
  apply tri_seq "f" "cst p r z c A" "cst p1 r1 z1 c1 A1" "Q" >> { assumption | {
  apply tri_go "f" "p" "i" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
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
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mov: !v p1 f p d n r z c A Q. f p = Mov d n ==> WADD p 4 = p1 ==> (r n) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Mov d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_add: !v p1 f p d n m r z c A Q. f p = Add d n m ==> WADD p 4 = p1 ==> (WADD (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Add d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_sub: !v p1 f p d n m r z c A Q. f p = Sub d n m ==> WADD p 4 = p1 ==> (WSUB (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Sub d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_mul: !v p1 f p d n m r z c A Q. f p = Mul d n m ==> WADD p 4 = p1 ==> (WMUL (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Mul d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_udiv: !v p1 f p d n m r z c A Q. f p = Udiv d n m ==> WADD p 4 = p1 ==> (WDIV (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Udiv d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_andx: !v p1 f p d n m r z c A Q. f p = Andx d n m ==> WADD p 4 = p1 ==> (BAND (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Andx d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_orr: !v p1 f p d n m r z c A Q. f p = Orr d n m ==> WADD p 4 = p1 ==> (BOR (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Orr d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_eor: !v p1 f p d n m r z c A Q. f p = Eor d n m ==> WADD p 4 = p1 ==> (BXOR (r n) (r m)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Eor d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_lsr8: !v p1 f p d n r z c A Q. f p = Lsr8 d n ==> WADD p 4 = p1 ==> (DIV (r n) 256) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Lsr8 d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addi: !v p1 f p d n k r z c A Q. f p = Addi d n k ==> WADD p 4 = p1 ==> (WADD (r n) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Addi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subi: !v p1 f p d n k r z c A Q. f p = Subi d n k ==> WADD p 4 = p1 ==> (WSUB (r n) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Subi d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_spadd: !v p1 f p d k r z c A Q. f p = Spadd d k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Spadd d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_adr: !v p1 f p d k r z c A Q. f p = Adr d k ==> WADD p 4 = p1 ==> (WADD p k) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Adr d k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_subsp: !v p1 f p k r z c A Q. f p = Subsp k ==> WADD p 4 = p1 ==> (WSUB (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r 31 v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Subsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_addsp: !v p1 f p k r z c A Q. f p = Addsp k ==> WADD p 4 = p1 ==> (WADD (r 31) k) = v ==>
  tri f (cst p1 (UPDATE r 31 v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Addsp k" "r" "z" "c" "A" "p1" "UPDATE r 31 v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_cseteq: !v p1 f p d r z c A Q. f p = CsetEq d ==> WADD p 4 = p1 ==> (if z then 1 else 0) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "CsetEq d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
qed

theorem cs_csetlo: !v p1 f p d r z c A Q. f p = CsetLo d ==> WADD p 4 = p1 ==> (if c then 0 else 1) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "CsetLo d" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [go_def]; simp [h2, h3, h4] } }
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
    intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [] } }
qed

theorem cs_bne: !p1 pt f p k r z c A Q. f p = Bne k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (z ==> tri f (cst p1 r z c A) Q) ==> (~z ==> tri f (cst pt r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "z:bool"
  { have zz "z:bool" { assumption }
    apply cst_go "f" "p" "Bne k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(z:bool)" { assumption }
    apply cst_go "f" "p" "Bne k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_blo: !p1 pt f p k r z c A Q. f p = Blo k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tri f (cst p1 r z c A) Q) ==> (~c ==> tri f (cst pt r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go "f" "p" "Blo k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go "f" "p" "Blo k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_bhs: !p1 pt f p k r z c A Q. f p = Bhs k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (c ==> tri f (cst pt r z c A) Q) ==> (~c ==> tri f (cst p1 r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "c:bool"
  { have zz "c:bool" { assumption }
    apply cst_go "f" "p" "Bhs k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(c:bool)" { assumption }
    apply cst_go "f" "p" "Bhs k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_cbz: !p1 pt f p n k r z c A Q. f p = Cbz n k ==> WADD p 4 = p1 ==> WADD p k = pt ==>
  (r n = 0 ==> tri f (cst pt r z c A) Q) ==> (~(r n = 0) ==> tri f (cst p1 r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro
  cases "r n = 0"
  { have zz "r n = 0" { assumption }
    apply cst_go "f" "p" "Cbz n k" "r" "z" "c" "A" "pt" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h3]; simp [zz] } | { apply h4; assumption } } }
  { have zz "~(r n = 0)" { assumption }
    apply cst_go "f" "p" "Cbz n k" "r" "z" "c" "A" "p1" "r" "z" "c" "A" >> { assumption | { simp [tame_def] } | {
      intro; exists "h" "nf" "vf"; rewrite [go_def, h2]; simp [zz] } | { apply h5; assumption } } }
qed

theorem cs_ret: !f p r z c A Q. f p = Ret ==> (!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E) ==>
  tri f (cst p r z c A) Q
proof
  intro
  have qq "!D E h nf vf. (!q. h q < 256) ==> (!y. r y < WORD) ==> A D E h ==> Q (Mach r z c (r 30) h nf vf) (\i. T) D E" { assumption }
  apply tri_go "f" "p" "Ret" >> { assumption | { intro; have a "cst p r z c A s K D E" { assumption }; unfold_at a [cst_def]; assumption } | {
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
    exists "h" "nf" "vf"; rewrite [go_def, ad, h2]; simp [rr]; cases rd; conjs >> { assumption | { intro; simp } } } }
qed

theorem fines_mem: !s. fines s ==> !q. memory s q < 256
proof
  intro1; intro
  use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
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
    exists "UPDATE h (a + i) (MOD (r t) 256)" "nf" "vf"; rewrite [go_def, ad, h2]; simp [ww]; cases wr; conjs >> { assumption | { intro; apply update_same; intro; have e "q = a + i" { assumption }; have dq "D q" { rewrite [e]; assumption }; absurd } } } }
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

theorem perm_of: !U V R W D E. (!p. D p ==> U p /\ V p) /\ (!p. E p ==> U p) ==> (!p. U p ==> R p) ==> (!p. V p ==> W p) ==> rwperm R W D E
proof
  intro; unfold [rwperm_def]
  have a "!p. D p ==> U p /\ V p" { assumption }
  have b "!p. E p ==> U p" { assumption }
  have c "!p. U p ==> R p" { assumption }
  have d "!p. V p ==> W p" { assumption }
  conjs
  { intro; have y "U p /\ V p" { apply a; assumption }; cases y; split { apply c; assumption } { apply d; assumption } }
  { intro; apply c; apply b; assumption }
qed

theorem stars_rw: !xs R W (X:num -> bool) (Y:num -> bool) D E h. stars xs (\p. R p /\ X p) (\p. W p /\ Y p) D E h ==> rwperm R W D E
proof
  intro
  have pm "(!p. D p ==> (\p. R p /\ X p) p /\ (\p. W p /\ Y p) p) /\ (!p. E p ==> (\p. R p /\ X p) p)" { apply stars_perm "xs" "\p. R p /\ X p" "\p. W p /\ Y p" "D" "E" "h"; assumption }
  unfold [rwperm_def]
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

theorem one_rdq: !x a n s i U V D E h. rep_one x U V D E h ==> (x = Wmu a n s \/ x = Wro a n s) ==> i < n ==>
  a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i
proof
  intro
  cases h2
  { have e "x = Wmu a n s" { assumption }
    have r "rep_one x U V D E h" { assumption }
    unfold_at r [e, rep_one_def, rep_wmut_def, readq_def, rng_def]
    have dd "D = (\p. a <= p /\ p < a + 8 * n)" { assumption }
    have rr "!i. i < n ==> load 8 h (a + 8 * i) = sq_at s i" { assumption }
    conjs { assumption } { intro; left; rewrite [dd]; split >> arith } { apply rr; assumption } }
  { have e "x = Wro a n s" { assumption }
    have r "rep_one x U V D E h" { assumption }
    unfold_at r [e, rep_one_def, rep_wro_def, readq_def, rng_def]
    have dd "E = (\p. a <= p /\ p < a + 8 * n)" { assumption }
    have rr "!i. i < n ==> load 8 h (a + 8 * i) = sq_at s i" { assumption }
    conjs { assumption } { intro; right; rewrite [dd]; split >> arith } { apply rr; assumption } }
qed

theorem stars_rdq: !xs k a n s i U V D E h. stars xs U V D E h ==> (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> i < n ==>
  a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Wmu a n s \/ pnth Pend k = Wro a n s" { assumption }; unfold_at e [pnth_def]; simp_at h4 [] }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"; take "il"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    have ed "D = cup D1 D2" { assumption }
    have ee "E = cup E1 E2" { assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Wmu a n s \/ x0 = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have o "a + 8 * n < WORD /\ (!j. j < 8 ==> D1 (a + 8 * i + j) \/ E1 (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply one_rdq "x0" "a" "n" "s" "i" "U" "V" "D1" "E1" "h" >> assumption }
      have o2 "!j. j < 8 ==> D1 (a + 8 * i + j) \/ E1 (a + 8 * i + j)" { cases o; assumption }
      rewrite [ed, ee, cup_def]; simp []; cases o; conjs >> { assumption | { intro; have y "D1 (a + 8 * i + j) \/ E1 (a + 8 * i + j)" { apply o2; assumption }; auto } } }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Wmu a n s \/ pnth x1 (DIFF k 1) = Wro a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s \/ pnth (Pcons x0 x1) k = Wro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have o "a + 8 * n < WORD /\ (!j. j < 8 ==> D2 (a + 8 * i + j) \/ E2 (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply h1 "DIFF k 1" "a" "n" "s" "i" "U" "V" "D2" "E2" "h" >> assumption }
      have o2 "!j. j < 8 ==> D2 (a + 8 * i + j) \/ E2 (a + 8 * i + j)" { cases o; assumption }
      rewrite [ed, ee, cup_def]; simp []; cases o; conjs >> { assumption | { intro; have y "D2 (a + 8 * i + j) \/ E2 (a + 8 * i + j)" { apply o2; assumption }; auto } } } }
qed

theorem wmut_store: !U V a n s D E h i v. rep_wmut U V a n s D E h ==> i < n ==> v < WORD ==>
  rep_wmut U V a n (sq_put s i v) D E (store 8 h (a + 8 * i) v)
proof
  intro
  have m "rep_wmut U V a n s D E h" { assumption }
  unfold_at m [rep_wmut_def, readq_def]
  have r "!j. j < n ==> load 8 h (a + 8 * j) = sq_at s j" { assumption }
  have ln "sq_len s = n" { assumption }
  have vw "v < WORD" { assumption }
  unfold [rep_wmut_def, readq_def]
  conjs
  { assumption } { assumption } { rewrite [sq_len_put]; assumption } { assumption } { assumption }
  { intro_as "j"; take "jn"
    have pj "sq_at (sq_put s i v) j = (if j = i then v else sq_at s j)" { apply sq_at_put; rewrite [ln]; assumption }
    have lq "load 8 (store 8 h (a + 8 * i) v) (a + 8 * j) = (if j = i then word_fit v else load 8 h (a + 8 * j))" { apply storeq_read }
    have wf "word_fit v = v" { apply word_fit_small; assumption }
    rewrite [pj, lq, wf]
    cases "j = (i:num)"
    { have e "j = (i:num)" { assumption }; simp [e] }
    { have ne "~(j = (i:num))" { assumption }; simp [ne]; apply r; assumption } }
  { assumption }
qed

theorem one_wmu: !a n s U V. rep_one (Wmu a n s) U V = rep_wmut U V a n s
proof intro; ext; ext; ext; rewrite [rep_one_def] qed

theorem star_storeq: !U V a n s B D E h i v. onlyin B ==> star (rep_wmut U V a n s) B D E h ==> i < n ==> v < WORD ==>
  star (rep_wmut U V a n (sq_put s i v)) B D E (store 8 h (a + 8 * i) v)
proof
  intro
  apply frame_mem "rep_wmut U V a n s" "rep_wmut U V a n (sq_put s i v)" "B" "D" "E" "h" "store 8 h (a + 8 * i) v"
  { assumption } { assumption }
  { intro; apply wmut_store >> assumption }
  { intro1; intro1; intro1; take "m"; take "np"
    unfold_at m [rep_wmut_def]
    have d "D1 = rng a (8 * n)" { assumption }
    unfold_at np [d, rng_at]
    apply storeq_frame "h" "a" "n" "i" "v" "p" >> { assumption | { split >> assumption } } }
qed

theorem stars_wrq: !xs k a n s i v U V D E h. stars xs U V D E h ==> pnth xs k = Wmu a n s ==> i < n ==> v < WORD ==>
  (!j. j < 8 ==> D (a + 8 * i + j)) /\ stars (pset xs k (Wmu a n (sq_put s i v))) U V D E (store 8 h (a + 8 * i) v)
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Wmu a n s" { assumption }; unfold_at e [pnth_def]; simp_at h5 [] }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"; take "il"; take "vw"
    have sc "star (rep_one x0 U V) (stars x1 U V) D E h" { have q "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at q [stars_def]; assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Wmu a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have s2 "star (rep_wmut U V a n s) (stars x1 U V) D E h" { have q "star (rep_one x0 U V) (stars x1 U V) D E h" { assumption }; unfold_at q [pk, one_wmu]; assumption }
      conjs
      { intro; apply star_d1 "rep_wmut U V a n s" "stars x1 U V" "D" "E" "h" >> { assumption | { intro1; intro1; take "rm"; unfold_at rm [rep_wmut_def, rng_def]; have dd "D1 = (\p. a <= p /\ p < a + 8 * n)" { assumption }; rewrite [dd]; split >> arith } } }
      { rewrite [pset_def, k0, stars_cons]; simp []; rewrite [one_wmu]; apply star_storeq >> { assumption | apply stars_onlyin } } }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Wmu a n s" { have q "pnth (Pcons x0 x1) k = Wmu a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      have c "star (stars x1 U V) (rep_one x0 U V) D E h" { apply star_comm; assumption }
      have ih "!D1 E1. stars x1 U V D1 E1 h ==> (!j. j < 8 ==> D1 (a + 8 * i + j)) /\ stars (pset x1 (DIFF k 1) (Wmu a n (sq_put s i v))) U V D1 E1 (store 8 h (a + 8 * i) v)" { intro; apply h1 >> assumption }
      conjs
      { intro; apply star_d1 "stars x1 U V" "rep_one x0 U V" "D" "E" "h" >> { assumption | { intro; have y "(!j. j < 8 ==> D1 (a + 8 * i + j)) /\ stars (pset x1 (DIFF k 1) (Wmu a n (sq_put s i v))) U V D1 E1 (store 8 h (a + 8 * i) v)" { apply ih; assumption }; cases y; apply h5; assumption } } }
      { rewrite [pset_def, k0, stars_cons]; simp [k0]; apply star_comm
        apply frame_mem "stars x1 U V" "stars (pset x1 (DIFF k 1) (Wmu a n (sq_put s i v))) U V" "rep_one x0 U V" "D" "E" "h" "store 8 h (a + 8 * i) v" >> { assumption | apply one_onlyin | {
          intro; have y "(!j. j < 8 ==> D1 (a + 8 * i + j)) /\ stars (pset x1 (DIFF k 1) (Wmu a n (sq_put s i v))) U V D1 E1 (store 8 h (a + 8 * i) v)" { apply ih; assumption }; cases y; assumption } | {
          intro; have y "(!j. j < 8 ==> D1 (a + 8 * i + j)) /\ stars (pset x1 (DIFF k 1) (Wmu a n (sq_put s i v))) U V D1 E1 (store 8 h (a + 8 * i) v)" { apply ih; assumption }
          have dj "!j. j < 8 ==> D1 (a + 8 * i + j)" { cases y; assumption }
          apply store_keep "D1" >> assumption } } } } }
qed

theorem cs_ldrq0: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==>
  tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go "f" "p" "Ldrq t b x" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r b + 8 * r x = a + 8 * i" { assumption }
    have ok "a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { split { cases rd; arith } { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrq: !k a n s i p1 f p t b x r z c xs U V Q. f p = Ldrq t b x ==> WADD p 4 = p1 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r b + 8 * r x = a + 8 * i ==> i < n ==>
  (sq_at s i < WORD ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrq0 "k" "a" "n" "s" "i" "p1" "f" "p" "t" "b" "x" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strq: !k a n s i ys p1 f p t b x r z c xs U V Q. f p = Strq t b x ==> WADD p 4 = p1 ==>
  pnth xs k = Wmu a n s ==> r b + 8 * r x = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r b + 8 * r x = a + 8 * i" { assumption }
  apply cst_go "f" "p" "Strq t b x" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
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

theorem cs_ldrx0: !k a n s i p1 f p t o r z c xs U V Q. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==>
  tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cst_go "f" "p" "Ldrx t o" "r" "z" "c" "stars xs U V" "p1" "UPDATE r t (sq_at s i)" "z" "c" "stars xs U V" >> { assumption | { simp [tame_def] } | {
    intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have dj "!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)" { cases rd; assumption }
    have ea "r 31 + o = a + 8 * i" { assumption }
    have ok "MOD (r 31) 16 = 0 /\ a + 8 * i + 8 < WORD /\ (!j. j < 8 ==> R (a + 8 * i + j))" { conjs { assumption } { cases rd; arith } { intro; apply perm_read "R" "W" "D" "E" >> { assumption | { apply dj; assumption } } } }
    have ld "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    exists "h" "nf" "vf"; rewrite [go_def, h2, ea]; simp [ok, ld] } }
qed

theorem cs_ldrx: !k a n s i p1 f p t o r z c xs U V Q. f p = Ldrx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  (pnth xs k = Wmu a n s \/ pnth xs k = Wro a n s) ==> r 31 + o = a + 8 * i ==> i < n ==>
  (sq_at s i < WORD ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have nx "sq_at s i < WORD ==> tri f (cst p1 (UPDATE r t (sq_at s i)) z c (stars xs U V)) Q" { assumption }
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "sq_at s i < WORD"
  { intro
    have rd "a + 8 * n < WORD /\ (!j. j < 8 ==> D (a + 8 * i + j) \/ E (a + 8 * i + j)) /\ load 8 h (a + 8 * i) = sq_at s i" { apply stars_rdq "xs" "k" "a" "n" "s" "i" "U" "V" "D" "E" "h" >> assumption }
    have lw "load 8 h (a + 8 * i) < room 8" { apply load_less; assumption }
    have e "load 8 h (a + 8 * i) = sq_at s i" { cases rd; assumption }
    unfold_at lw [e, room_word]; assumption }
  { intro; apply cs_ldrx0 "k" "a" "n" "s" "i" "p1" "f" "p" "t" "o" >> { assumption | { apply nx; assumption } } }
qed

theorem cs_strx: !k a n s i ys p1 f p t o r z c xs U V Q. f p = Strx t o ==> WADD p 4 = p1 ==> MOD (r 31) 16 = 0 ==>
  pnth xs k = Wmu a n s ==> r 31 + o = a + 8 * i ==> i < n ==> pset xs k (Wmu a n (sq_put s i (r t))) = ys ==>
  tri f (cst p1 r z c (stars ys U V)) Q ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  have ey "pset xs k (Wmu a n (sq_put s i (r t))) = ys" { assumption }
  have ea "r 31 + o = a + 8 * i" { assumption }
  apply cst_go "f" "p" "Strx t o" "r" "z" "c" "stars xs U V" "p1" "r" "z" "c" "stars ys U V" >> { assumption | { simp [tame_def] } | {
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

primrec pcat: (!ys. pcat Pend ys = ys) /\ (!x xs ys. pcat (Pcons x xs) ys = Pcons x (pcat xs ys));

theorem stars_pcat: !xs ys U V D E h. stars (pcat xs ys) U V D E h <=> star (stars xs U V) (stars ys U V) D E h
proof
  apply pieces_induct
  { intro; rewrite [pcat_def, stars_nil]; split
    { intro; apply star_comm; rewrite [star_emp]; assumption }
    { intro; have a "star emp (stars ys U V) D E h" { assumption }; have b "star (stars ys U V) emp D E h" { apply star_comm; assumption }; unfold_at b [star_emp]; assumption } }
  { intro
    have e "stars (pcat x1 ys) U V = star (stars x1 U V) (stars ys U V)" { ext; ext; ext; apply h1 }
    rewrite [pcat_def, stars_cons, e, star_assoc] }
qed

theorem feet_pcat: !xs ys. feet_d (pcat xs ys) = cup (feet_d xs) (feet_d ys) /\ feet_e (pcat xs ys) = cup (feet_e xs) (feet_e ys)
proof
  apply pieces_induct
  { intro; rewrite [pcat_def, feet_d_def, feet_e_def, nob_cup]; simp }
  { intro; have e "feet_d (pcat x1 ys) = cup (feet_d x1) (feet_d ys) /\ feet_e (pcat x1 ys) = cup (feet_e x1) (feet_e ys)" { apply h1 }
    have e1 "feet_d (pcat x1 ys) = cup (feet_d x1) (feet_d ys)" { cases e; assumption }
    have e2 "feet_e (pcat x1 ys) = cup (feet_e x1) (feet_e ys)" { cases e; assumption }
    rewrite [pcat_def, feet_d_def, feet_e_def, e1, e2, cup_assoc]; simp }
qed

theorem stars_feet_e: !xs U V D E h. stars xs U V D E h ==> E = feet_e xs
proof intro; have a "stars xs U V D E h" { assumption }; unfold_at a [stars_iff]; assumption qed

define kregs (r:num -> num) (k:num -> num) = \y. if clob y then k y else r y;

theorem kregs_abi: !r k. abi k r ==> kregs r k = k
proof
  intro; unfold [kregs_def]; ext
  cases "clob x"
  { have c "clob x" { assumption }; simp [c] }
  { have c "~clob x" { assumption }; unfold_at c [not_clob]
    have a "abi k r" { assumption }; unfold_at a [abi_def]
    have e "k x = r x" { apply h4; assumption }
    have c2 "~clob x" { unfold [not_clob]; assumption }
    simp [c2, e] }
qed

theorem kregs_kregs: !r k1 k2. kregs (kregs r k1) k2 = kregs r k2
proof
  intro; unfold [kregs_def]; ext
  cases "clob x"
  { have c "clob x" { assumption }; simp [c] }
  { have c "~clob x" { assumption }; simp [c] }
qed

theorem kregs_clob: !r d v k. clob d ==> kregs (UPDATE r d v) k = kregs r k
proof
  intro; unfold [kregs_def, UPDATE_def]; ext
  cases "clob x"
  { have c "clob x" { assumption }; simp [c] }
  { have c "~clob x" { assumption }; have cd "clob d" { assumption }; have ne "~(x = d)" { intro; have e "x = d" { assumption }; have c2 "~clob x" { assumption }; unfold_at c2 [e]; absurd }; simp [c, ne] }
qed

theorem kregs_keep: !r d v k. ~clob d ==> kregs (UPDATE r d v) k = UPDATE (kregs r k) d v
proof
  intro; unfold [kregs_def, UPDATE_def]; ext
  cases "x = d"
  { have e "x = d" { assumption }; have cd "~clob d" { assumption }; simp [e, cd] }
  { have e "~(x = d)" { assumption }; simp [e] }
qed

theorem upd_read: !(r:num -> num) d (v:num) y. UPDATE r d v y = (if y = d then v else r y)
proof intro; unfold [UPDATE_def] qed

theorem upd_same: !(r:num -> num) d (a:num) b. UPDATE (UPDATE r d a) d b = UPDATE r d b
proof
  intro; unfold [UPDATE_def]; ext
  cases "x = d"
  { have e "x = d" { assumption }; simp [e] }
  { have e "~(x = d)" { assumption }; simp [e] }
qed

theorem upd_swap: !(r:num -> num) d e (a:num) b. d < e ==> UPDATE (UPDATE r e a) d b = UPDATE (UPDATE r d b) e (a + 0)
proof
  intro; unfold [UPDATE_def]; simp []; ext
  cases "x = d"
  { have xd "x = d" { assumption }; have ne "~(d = e)" { arith }; simp [xd, ne] }
  { have xd "~(x = d)" { assumption }; simp [xd] }
qed

theorem flag_one: !a. (WADD (if a then 1 else 0) 1 = 2) <=> a
proof
  intro
  have e1 "WADD 0 1 = 1" { apply wadd_small >> arith [WORD_def] }
  have e3 "WADD 1 1 = 2" { apply wadd_small >> arith [WORD_def] }
  cases "a" { simp [e1, e3] } { simp [e1, e3] }
qed

theorem frame_mem_only: !G D E h g. onlyin G ==> G D E h ==> (!p. D p \/ E p ==> g p = h p) ==> G D E g
proof intro; have o "onlyin G" { assumption }; unfold_at o [onlyin_def]; apply h4 "D" "E" "h" "g" >> { assumption | { split >> assumption } } qed

define cmid p (r1:num -> num) b n ws U V (Post:num -> pieces -> bool) s (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  ?k z1 c1 zs s1. Post (k 0) zs /\ sq_len s1 = n /\ cst p (kregs r1 k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V) s K D E;

theorem tri_callmid: !f p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> bool).
  meets f qc n M Z ==> (!q. tame (f q)) ==> f p = Blr x ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post)
proof
  intro
  have mt0 "meets f qc n M Z" { assumption }
  have mt "meets2 (arm f) arm_std n M quiet (lift_z Z) qc" { apply lift2; assumption }
  have tm "!q. tame (f q)" { assumption }
  have fp "f p = Blr x" { assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h (\v h1. ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { assumption }
  unfold [tri_def]; intro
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
  have run "evs (arm f R W) (quiet (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) t) (\u t1. c_leave arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 (t2:elog). ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1) (c_result arm_std u) (c_mem arm_std u) t1 /\ (!q. ~c_own arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem arm_std u q = c_mem arm_std (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) t"
    { apply meets2_at "arm f" "arm_std" "n" "M" "quiet" "lift_z Z" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t" "\v h1 (t2:elog). ?zs. (Post:num -> pieces -> bool) v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold [stack_def]; rewrite [r31]; conjs
          { rewrite [rb]; assumption }
          { arith }
          { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } }
      | { rewrite [arm_std_parts, regs_def, memory_def, lift_z_def, r31]; apply zz } } }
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

theorem cs_call: !p1 f p x qc n M Z r z c b s0 ys ws U V Q (Post:num -> pieces -> bool).
  f p = Blr x ==> WADD p 4 = p1 ==> meets f qc n M Z ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) Q
proof
  intro
  have e1 "WADD p 4 = p1" { assumption }
  have kk "!k z1 c1 zs s1. (Post:num -> pieces -> bool) (k 0) zs ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { assumption }
  apply tri_seq "f" "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)" "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post" "Q"
  { apply tri_callmid "f" "p" "x" "qc" "n" "M" "Z" >> { assumption | { rewrite [e1]; assumption } } }
  { unfold [tri_def]; intro
    have m "cmid (WADD p 4) (UPDATE r 30 (WADD p 4)) b n ws U V Post s K D E" { assumption }
    unfold_at m [cmid_def, e1]
    have t "tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q" { apply kk >> assumption }
    apply tri_at "f" "cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)" >> assumption }
qed

theorem pok_grow: !x U V U2 V2 h. pok x U V h ==> (!p. U p ==> U2 p) ==> (!p. V p ==> V2 p) ==> pok x U2 V2 h
proof
  apply piece_induct
  { intro; unfold_at h1 [pok_def]; unfold [pok_def]; conjs { assumption } { apply reads_grow "U" >> assumption } }
  { intro; unfold_at h1 [pok_def]; unfold [pok_def]; conjs { assumption } { apply reads_grow "U" >> assumption } { intro; apply h3; apply h5 >> { assumption | { split >> assumption } } } }
  { intro; unfold_at h1 [pok_def]; unfold [pok_def]; conjs { assumption } { apply readq_grow "U" >> assumption } }
  { intro; unfold_at h1 [pok_def]; unfold [pok_def]; conjs { assumption } { apply readq_grow "U" >> assumption } { intro; apply h3; apply h5 >> { assumption | { split >> assumption } } } }
qed

theorem all_ok_grow: !xs U V U2 V2 h. all_ok xs U V h ==> (!p. U p ==> U2 p) ==> (!p. V p ==> V2 p) ==> all_ok xs U2 V2 h
proof
  apply pieces_induct
  { intro; rewrite [all_ok_def] }
  { intro; unfold_at h2 [all_ok_def]; rewrite [all_ok_def]; split { apply pok_grow "x0" "U" "V" >> assumption } { apply h1 "U" "V" >> assumption } }
qed

theorem stars_grow: !xs U V U2 V2 D E h. stars xs U V D E h ==> (!p. U p ==> U2 p) ==> (!p. V p ==> V2 p) ==> stars xs U2 V2 D E h
proof
  intro; unfold_at h1 [stars_iff]; rewrite [stars_iff]; conjs >> { assumption | { apply all_ok_grow "xs" "U" "V" >> assumption } }
qed

theorem sunders_out: !ys x (X:num -> bool). (!p. feet_d ys p \/ feet_e ys p ==> ~X p) ==> mutable x ==> (!p. rng (pbase x) (plen x) p ==> X p) ==> sunders ys x
proof
  apply pieces_induct
  { intro; rewrite [sunders_def] }
  { intro
    have o "!p. feet_d (Pcons x0 x1) p \/ feet_e (Pcons x0 x1) p ==> ~X p" { assumption }
    have mx "mutable x" { assumption }
    have ix "!p. rng (pbase x) (plen x) p ==> X p" { assumption }
    rewrite [sunders_def]; split
    { unfold [sunder_def]; simp [mx]
      have nf "!p. ~(rng (pbase x) (plen x) p /\ rng (pbase x0) (plen x0) p)"
        { intro1; intro
          have a "rng (pbase x) (plen x) p" { assumption }
          have b "rng (pbase x0) (plen x0) p" { assumption }
          have xp "X p" { apply ix; assumption }
          have f "feet_d (Pcons x0 x1) p \/ feet_e (Pcons x0 x1) p" { rewrite [feet_d_def, feet_e_def, cup_at, foot_d_def, foot_e_def]; cases "mutable x0" { have m "mutable x0" { assumption }; simp [m]; left; left; assumption } { have m "~mutable x0" { assumption }; simp [m]; right; left; assumption } }
          have nx "~X p" { apply o; assumption }
          absurd }
      unfold_at nf [rng_far]; assumption }
    { apply h1 "x" "X" >> { assumption | { intro; have y "feet_d x1 p \/ feet_e x1 p" { assumption }; have z "~X p" { apply o; rewrite [feet_d_def, feet_e_def, cup_at]; cases y { left; right; assumption } { right; right; assumption } }; absurd } } } }
qed

theorem fn_feet: !b n cs N fr xs p. feet_d (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) xs)) p ==> (b <= p /\ p < b + n + 8 * N) \/ feet_d xs p
proof
  intro; unfold_at h1 [feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, cup_at, rng_at]
  cases "feet_d xs p" { right; assumption } { left; have nf "~feet_d xs p" { assumption }; simp_at h1 [nf, rng_at]; cases h1 { split >> arith } { split >> arith } }
qed

theorem tri_fn: !f q n N M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool).
  (!r z c x U V G b cs fr. B r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==>
     tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (fpost r G)) ==>
  (!U V r h G. Z U V r h G ==> ?x. holds (stars (L r x) U V) h /\ B r x G) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets f q (n + 8 * N) M Z
proof
  intro
  have t1 "!r z c x U V G b cs fr. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==> tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) r x))) U V)) (fpost r G)" { assumption }
  have t2 "!U V r h G. Z U V r h G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) r x G" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  apply any_meets
  have m "meets2 (arm f) arm_std (n + 8 * N) M quiet (lift_z Z) q" {
    apply tri_meets2 "f" "q" "n + 8 * N" "M" "Z" "\s0 G s K D E. ?x U V b cs fr. (B:(num -> num) -> 'a -> (num -> (num -> num) -> bool) -> bool) (regs s0) x G /\ regs s0 31 = b + n + 8 * N /\ MOD (regs s0 31) 16 = 0 /\ regs s0 31 < WORD /\ sq_len cs = n /\ sq_len fr = N /\ cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V) s K D E" "\s0 G. fpost (regs s0) G"
    { intro1; intro1; unfold [tri_def]; intro
      apply tri_at "f" "cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V)" "fpost (regs s0) G" >> { { apply t1 >> assumption } | assumption } }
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
  unfold_at m [arm_any]; assumption
qed

theorem sq_at_put_if: !s i v j. sq_at (sq_put s i v) j = (if j = i /\ j < sq_len s then v else sq_at s j)
proof
  intro; unfold [sq_put_def]; rewrite [sq_at_of_if]
  cases "j < sq_len s"
  { have l "j < sq_len s" { assumption }; simp [l] }
  { have l "~(j < sq_len s)" { assumption }
    have e "sq_at s j = sq_at (sq_of (sq_len s) (sq_at s)) j" { rewrite [sq_of_at] }
    have z "sq_at (sq_of (sq_len s) (sq_at s)) j = 0" { rewrite [sq_at_of_if]; simp [l] }
    simp [l]; rewrite [e, z] }
qed

theorem pok_sub: !x U V U1 V1 h. pok x U V h ==> (!q. foot_d x q ==> U1 q /\ V1 q) ==> (!q. foot_e x q ==> U1 q) ==> pok x U1 V1 h
proof
  apply piece_induct
  { intro; unfold_at h1 [pok_def, reads_def]; unfold [pok_def, reads_def]; conjs >> { assumption | { intro; have e "U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { apply h5; assumption }; split { apply h3; simp [foot_e_def, mutable_def, pbase_def, plen_def, rng_def]; arith } auto } } }
  { intro; unfold_at h1 [pok_def, reads_def]; unfold [pok_def, reads_def]; conjs >> { assumption | { intro; have u "U1 (x0 + i) /\ V1 (x0 + i)" { apply h2; simp [foot_d_def, mutable_def, pbase_def, plen_def, rng_def]; arith }; have e "U (x0 + i) /\ h (x0 + i) = sq_at x2 i" { apply h5; assumption }; auto } } }
  { intro; unfold_at h1 [pok_def, readq_def]; unfold [pok_def, readq_def]; conjs >> { assumption | { intro; apply h3; simp [foot_e_def, mutable_def, pbase_def, plen_def, rng_def]; conjs >> assumption } } }
  { intro; unfold_at h1 [pok_def, readq_def]; unfold [pok_def, readq_def]; conjs >> { assumption | { intro; have u "U1 p /\ V1 p" { apply h2; simp [foot_d_def, mutable_def, pbase_def, plen_def, rng_def]; conjs >> assumption }; auto } } }
qed

theorem all_ok_sub: !xs U V U1 V1 h. all_ok xs U V h ==> (!q. feet_d xs q ==> U1 q /\ V1 q) ==> (!q. feet_e xs q ==> U1 q) ==> all_ok xs U1 V1 h
proof
  apply pieces_induct
  { intro; rewrite [all_ok_def] }
  { intro; unfold_at h2 [all_ok_def]; rewrite [all_ok_def]; split
    { apply pok_sub "x0" "U" "V" >> { assumption | { intro; apply h3; unfold [feet_d_def, cup_def]; left; assumption } | { intro; apply h4; unfold [feet_e_def, cup_def]; left; assumption } } }
    { apply h1 "U" "V" >> { assumption | { intro; apply h3; unfold [feet_d_def, cup_def]; right; assumption } | { intro; apply h4; unfold [feet_e_def, cup_def]; right; assumption } } } }
qed

theorem stars_swap: !x y zs U V. stars (Pcons x (Pcons y zs)) U V = stars (Pcons y (Pcons x zs)) U V
proof
  intro; ext; ext; ext; rewrite [stars_cons]; split
  { intro; apply star_assoc1; apply star_mono "star (rep_one x U V) (rep_one y U V)" >> { { intro; apply star_comm; assumption } | { rewrite [star_assoc]; assumption } } }
  { intro; apply star_assoc1; apply star_mono "star (rep_one y U V) (rep_one x U V)" >> { { intro; apply star_comm; assumption } | { rewrite [star_assoc]; assumption } } }
qed

primrec pdel: (!k. pdel Pend k = Pend) /\ (!x xs k. pdel (Pcons x xs) k = (if k = 0 then xs else Pcons x (pdel xs (DIFF k 1))));

primrec pcount: (pcount Pend = 0) /\ (!x xs. pcount (Pcons x xs) = pcount xs + 1);

theorem stars_pull: !xs k U V. k < pcount xs ==> stars xs U V = stars (Pcons (pnth xs k) (pdel xs k)) U V
proof
  apply pieces_induct
  { intro; unfold_at h1 [pcount_def]; arith }
  { intro; unfold [pnth_def, pdel_def]; cases "k = 0"
    { simp [] }
    { simp []
      have e "stars x1 U V = stars (Pcons (pnth x1 (DIFF k 1)) (pdel x1 (DIFF k 1))) U V" { apply h1; unfold_at h2 [pcount_def]; diffs; arith }
      have s2 "stars (Pcons (pnth x1 (DIFF k 1)) (Pcons x0 (pdel x1 (DIFF k 1)))) U V = stars (Pcons x0 (Pcons (pnth x1 (DIFF k 1)) (pdel x1 (DIFF k 1)))) U V" { apply stars_swap }
      rewrite [s2]; ext; ext; ext; rewrite [stars_cons, e] } }
qed

theorem cs_pull: !k y ys xs m f p r z c U V Q. k < pcount xs ==> pnth xs k = y ==> pdel xs k = ys ==> tri f (cst p r z c (stars (Pcons m (Pcons y ys)) U V)) Q ==> tri f (cst p r z c (stars (Pcons m xs) U V)) Q
proof
  intro
  have e "stars (Pcons m xs) U V = stars (Pcons m (Pcons y ys)) U V" { ext; ext; ext; rewrite [stars_cons]; have e1 "stars xs U V = stars (Pcons (pnth xs k) (pdel xs k)) U V" { apply stars_pull; assumption }; rewrite [e1, stars_cons, h2, h3] }
  rewrite [e]; assumption
qed
theorem holds_lhs: !ys ws U V h. holds (stars (pcat ys ws) U V) h ==> holds (stars ys U V) h
proof
  intro; have a "holds (stars (pcat ys ws) U V) h" { assumption }
  unfold_at a [holds_def, stars_pcat]
  have l "?D1 E1. stars ys U V D1 E1 h" { apply star_left "stars ys U V" "stars ws U V" "D" "E"; assumption }
  unfold [holds_def]; assumption
qed

theorem holds_sub: !ys ws U V U1 V1 h. holds (stars (pcat ys ws) U V) h ==> (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> holds (stars ys U1 V1) h
proof
  intro
  have a "holds (stars ys U V) h" { apply holds_lhs "ys" "ws"; assumption }
  unfold_at a [holds_stars]; rewrite [holds_stars]; split
  { apply all_ok_sub "ys" "U" "V" >> { assumption | { intro; apply h2; rewrite [feet_pcat, cup_def]; left; assumption } | { intro; apply h3; rewrite [feet_pcat, cup_def]; left; assumption } } }
  { assumption }
qed

theorem cs_callp: !ys ws (Post:num -> pieces -> bool) qc n M Z p1 x xs f p r z c b s0 U V Q.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets f qc n M Z ==> (!q. tame (f q)) ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h (\v h1. ?zs. Post v zs /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1. Post (k 0) zs ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) Q) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) Q
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_call "p1" "f" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Q" "Post" >> assumption
qed

define abi_on (S:num -> bool) (k:num -> num) r = !y. (16 <= y /\ y < 64 \/ 192 <= y) /\ ~S y ==> k y = r y;

theorem abi_start: !k r. abi_on (\y. F) k r ==> abi k r
proof intro; unfold_at h1 [abi_on_def]; unfold [abi_def]; intro; apply h1; simp []; assumption qed

theorem abi_on_put: !S k r d v. (S d \/ v = r d \/ clob d) ==> abi_on (\y. S y \/ y = d) k r ==> abi_on S (UPDATE k d v) r
proof
  intro; unfold_at h2 [abi_on_def]; unfold [abi_on_def]; intro
  cases "y = d"
  { have c "S d \/ v = r d \/ clob d" { assumption }; simp [UPDATE_def]; cases c { have e "y = d" { assumption }; have m "~(S:num -> bool) y" { assumption }; simp_at m [e]; contradiction } { simp [] } { have e "y = d" { assumption }; have m "clob d" { assumption }; unfold_at m [clob_def]; have t "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; simp_at t [e]; auto } }
  { simp [UPDATE_def]; apply h2; simp []; auto }
qed

theorem abi_on_kregs: !S r1 k r. abi_on S r1 r ==> abi_on S (kregs r1 k) r
proof intro; unfold_at h1 [abi_on_def]; unfold [abi_on_def, kregs_def, clob_def]; intro; simp []; apply h1; auto qed

theorem abi_on_end: !S r. abi_on S r r
proof intro; unfold [abi_on_def]; intro; simp [] qed

theorem abi_on_mono: !T S k r. abi_on T k r ==> (!y. T y ==> S y) ==> abi_on S k r
proof intro; unfold_at h1 [abi_on_def]; unfold [abi_on_def]; intro; apply h1; auto qed

theorem meets_eq: !f q a b M Z. meets f q a M Z ==> a = b ==> meets f q b M Z
proof intro; have e "a = b" { assumption }; have m "meets f q a M Z" { assumption }; simp_at m [e]; assumption qed

theorem al_mod_le: !a n. 0 < n ==> MOD a n <= a
proof
  intro; note d div_mod "a" "n"
  have e "a = n * DIV a n + MOD a n /\ MOD a n < n" { apply d; assumption }
  arith
qed

theorem al_mod_lt: !a n. a < n ==> MOD a n = a
proof intro; apply arith_mod "a" "n" "0" "a" >> arith qed

theorem al_pow2_add: !a b. pow2 (a + b) = pow2 a * pow2 b
proof
  apply num_induct
  { intro; simp; arith }
  { intro; have e "SUC n + b = SUC (n + b)" { arith }; rewrite [e, pow2_suc, h1]; simp [arith_mult_assoc] }
qed

theorem al_split: !k. k <= 64 ==> pow2 (DIFF 64 k) * pow2 k = WORD
proof
  intro
  have e "DIFF 64 k + k = 64" { diffs; arith }
  note a al_pow2_add "DIFF 64 k" "k"
  have b "pow2 (DIFF 64 k) * pow2 k = pow2 (DIFF 64 k + k)" { rewrite [a] }
  rewrite [b, e, pow2_64, WORD_def]
qed

theorem al_low: !x k. x < WORD ==> MOD (MOD x (pow2 k)) WORD = MOD x (pow2 k)
proof
  intro; apply al_mod_lt
  have p "0 < pow2 k" { apply pow2_pos }
  have l "MOD x (pow2 k) <= x" { apply al_mod_le; assumption }
  arith
qed

theorem al_cancel: !c a b. 0 < c ==> a * c < b * c ==> a < b
proof
  intro
  cases "a < b"
  { assumption }
  { have le "b <= a" { arith }
    note m arith_le_mul "c" "b" "a"
    have t "c * b <= c * a" { apply m; assumption }
    have c1 "c * b = b * c" { apply arith_mult_comm }
    have c2 "c * a = a * c" { apply arith_mult_comm }
    arith }
qed

theorem al_div1: !a. DIV a 1 = a
proof intro; apply arith_div "a" "1" "a" "0" >> arith qed

theorem al_low_val: !r d n k. (!y. r y < WORD) ==> 0 < k /\ k <= 64 /\ d < 31 /\ n < 31 ==>
  aput 1 r d (abfm 1 2 0 (DIFF k 1) (aget 1 r d) (aget 1 r n)) = UPDATE r d (MOD (r n) (pow2 k))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have kk "DIFF (DIFF k 1 + 1) 0 = k" { diffs; arith }
  have rn "r n < WORD" { apply h1 }
  have m "MOD (r n) WORD = r n" { apply al_mod_lt; assumption }
  have l "MOD (MOD (r n) (pow2 k)) WORD = MOD (r n) (pow2 k)" { apply al_low; assumption }
  have z0 "0 <= DIFF k 1" { arith }
  have t1 "MOD (r n) (pow2 k) * 1 = MOD (r n) (pow2 k)" { arith }
  simp [t1, aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, alim_def, dn, nn, kk, m, z0, al_div1, l]
qed

theorem al_lsri_val: !r d n k. (!y. r y < WORD) ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  aput 1 r d (abfm 1 2 k 63 (aget 1 r d) (aget 1 r n)) = UPDATE r d (DIV (r n) (pow2 k))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have kk "DIFF (63 + 1) k = DIFF 64 k" { diffs; arith }
  have k6 "k <= 63" { arith }
  have rn "r n < WORD" { apply h1 }
  have m "MOD (r n) WORD = r n" { apply al_mod_lt; assumption }
  have pk "0 < pow2 k" { apply pow2_pos }
  have sp "pow2 (DIFF 64 k) * pow2 k = WORD" { apply al_split; arith }
  have dl "DIV (r n) (pow2 k) * pow2 k <= r n" { apply div_mul_le; assumption }
  have lt "DIV (r n) (pow2 k) < pow2 (DIFF 64 k)" { apply al_cancel "pow2 k" >> { assumption | arith } }
  have dw "DIV (r n) (pow2 k) <= r n" { apply div_le; assumption }
  have e1 "MOD (DIV (r n) (pow2 k)) (pow2 (DIFF 64 k)) = DIV (r n) (pow2 k)" { apply al_mod_lt; assumption }
  have e2 "MOD (DIV (r n) (pow2 k)) WORD = DIV (r n) (pow2 k)" { apply al_mod_lt; arith }
  have t1 "DIV (r n) (pow2 k) * 1 = DIV (r n) (pow2 k)" { arith }
  simp [aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, alim_def, dn, nn, kk, k6, m, e1, t1, e2]
qed

theorem al_dist: !b c x q s. x = c * q + s ==> b * x = q * (b * c) + b * s
proof
  intro; rewrite [h1]
  note t arith_mult_add "b" "c * q" "s"
  note u arith_mult_assoc "b" "c" "q"
  note v arith_mult_comm "b * c" "q"
  rewrite [t, u, v]
qed

theorem al_shl: !x k. k <= 64 ==> MOD x (pow2 (DIFF 64 k)) * pow2 k = MOD (x * pow2 k) WORD
proof
  intro
  have pa "0 < pow2 (DIFF 64 k)" { apply pow2_pos }
  have pk "0 < pow2 k" { apply pow2_pos }
  have sp "pow2 (DIFF 64 k) * pow2 k = WORD" { apply al_split; assumption }
  note cm arith_mult_comm "pow2 k" "pow2 (DIFF 64 k)"
  have sq "pow2 k * pow2 (DIFF 64 k) = WORD" { rewrite [cm, sp] }
  note d div_mod "x" "pow2 (DIFF 64 k)"
  have e "x = pow2 (DIFF 64 k) * DIV x (pow2 (DIFF 64 k)) + MOD x (pow2 (DIFF 64 k)) /\ MOD x (pow2 (DIFF 64 k)) < pow2 (DIFF 64 k)" { apply d; assumption }
  cases e
  have lt0 "pow2 k * MOD x (pow2 (DIFF 64 k)) < pow2 k * pow2 (DIFF 64 k)" { close }
  have lt "pow2 k * MOD x (pow2 (DIFF 64 k)) < WORD" { arith }
  have w "pow2 k * x = DIV x (pow2 (DIFF 64 k)) * (pow2 k * pow2 (DIFF 64 k)) + pow2 k * MOD x (pow2 (DIFF 64 k))" { apply al_dist; assumption }
  have g "MOD (pow2 k * x) WORD = pow2 k * MOD x (pow2 (DIFF 64 k))" {
    apply arith_mod "pow2 k * x" "WORD" "DIV x (pow2 (DIFF 64 k))" "pow2 k * MOD x (pow2 (DIFF 64 k))" >> { { rewrite [w, sq] } | { assumption } } }
  note c1 arith_mult_comm "x" "pow2 k"
  note c2 arith_mult_comm "MOD x (pow2 (DIFF 64 k))" "pow2 k"
  rewrite [c1, c2, g]
qed

theorem al_lsli_val: !r d n k. (!y. r y < WORD) ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  aput 1 r d (abfm 1 2 (DIFF 64 k) (DIFF 63 k) (aget 1 r d) (aget 1 r n)) = UPDATE r d (WMUL (r n) (pow2 k))
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have ns "~(DIFF 64 k <= DIFF 63 k)" { diffs; arith }
  have k1 "DIFF 63 k + 1 = DIFF 64 k" { diffs; arith }
  have k2 "DIFF 64 (DIFF 64 k) = k" { diffs; arith }
  have rn "r n < WORD" { apply h1 }
  have m "MOD (r n) WORD = r n" { apply al_mod_lt; assumption }
  have s "MOD (r n) (pow2 (DIFF 64 k)) * pow2 k = MOD (r n * pow2 k) WORD" { apply al_shl; arith }
  have i "MOD (MOD (r n * pow2 k) WORD) WORD = MOD (r n * pow2 k) WORD" { apply al_mod_lt; apply mod_less }
  simp [aput_def, aget_def, abfm_def, abfk_def, abfpos_def, abfsrc_def, afield_def, alim_def, abits_def, WMUL_def, dn, nn, ns, k1, k2, m, al_div1, s, i]
qed

theorem al_mod_addl: !a b n. 0 < n ==> MOD (MOD a n + b) n = MOD (a + b) n
proof
  intro
  have d1 "a = n * DIV a n + MOD a n /\ MOD a n < n" { apply div_mod; assumption }
  have d2 "MOD a n + b = n * DIV (MOD a n + b) n + MOD (MOD a n + b) n /\ MOD (MOD a n + b) n < n" { apply div_mod; assumption }
  have x "MOD (a + b) n = MOD (MOD a n + b) n" {
    apply arith_mod "a + b" "n" "DIV a n + DIV (MOD a n + b) n" "MOD (MOD a n + b) n" >> {
      { cases d1; cases d2; rewrite [mult_add]
        have m1 "DIV a n * n = n * DIV a n" { apply arith_mult_comm }
        have m2 "DIV (MOD a n + b) n * n = n * DIV (MOD a n + b) n" { apply arith_mult_comm }
        rewrite [m1, m2]; arith } | { cases d2; assumption } } }
  rewrite [x]
qed

theorem al_mod_add: !a b n. 0 < n ==> MOD (MOD a n + MOD b n) n = MOD (a + b) n
proof
  intro
  have x "MOD (MOD a n + MOD b n) n = MOD (a + MOD b n) n" { apply al_mod_addl; assumption }
  have c "a + MOD b n = MOD b n + a" { arith }
  have y "MOD (MOD b n + a) n = MOD (b + a) n" { apply al_mod_addl; assumption }
  have e "b + a = a + b" { arith }
  rewrite [x, c, y, e]
qed

theorem al_addw_val: !r d n m. d < 31 /\ n < 31 /\ m < 31 ==>
  aput 0 r d (asum 0 0 (aget 0 r n) (ashift 0 0 (aget 0 r m) 0) F) = UPDATE r d (MOD (r n + r m) 4294967296)
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have mn "~(m = 31)" { arith }
  have t1 "MOD (r m) 4294967296 * 1 = MOD (r m) 4294967296" { arith }
  have i "MOD (MOD (r m) 4294967296) 4294967296 = MOD (r m) 4294967296" { apply al_mod_lt; note q div_mod "r m" "4294967296"; have e "r m = 4294967296 * DIV (r m) 4294967296 + MOD (r m) 4294967296 /\ MOD (r m) 4294967296 < 4294967296" { apply q; arith }; arith }
  have a "MOD (MOD (r n) 4294967296 + MOD (r m) 4294967296) 4294967296 = MOD (r n + r m) 4294967296" { apply al_mod_add; arith }
  simp [aput_def, aget_def, asum_def, ashift_def, alim_def, dn, nn, mn, t1, i, a]
qed

theorem cs_low: !v p1 f p d n k r z c A Q. f p = Low d n k ==> WADD p 4 = p1 ==> 0 < k /\ k <= 64 /\ d < 31 /\ n < 31 ==>
  (MOD (r n) (pow2 k)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Low d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Low_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 0 (DIFF k 1) (aget 1 r d) (aget 1 r n)) = UPDATE r d (MOD (r n) (pow2 k))" { apply al_low_val >> { assumption | arith } }
    rewrite [Low_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsri: !v p1 f p d n k r z c A Q. f p = Lsri d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (DIV (r n) (pow2 k)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Lsri d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsri_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 k 63 (aget 1 r d) (aget 1 r n)) = UPDATE r d (DIV (r n) (pow2 k))" { apply al_lsri_val >> { assumption | arith } }
    rewrite [Lsri_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_lsli: !v p1 f p d n k r z c A Q. f p = Lsli d n k ==> WADD p 4 = p1 ==> 0 < k /\ k < 64 /\ d < 31 /\ n < 31 ==>
  (WMUL (r n) (pow2 k)) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Lsli d n k" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Lsli_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 1 r d (abfm 1 2 (DIFF 64 k) (DIFF 63 k) (aget 1 r d) (aget 1 r n)) = UPDATE r d (WMUL (r n) (pow2 k))" { apply al_lsli_val >> { assumption | arith } }
    rewrite [Lsli_def, go_def, ago_def, e]; simp [h2, h7] } }
qed

theorem cs_addw: !v p1 f p d n m r z c A Q. f p = Addw d n m ==> WADD p 4 = p1 ==> d < 31 /\ n < 31 /\ m < 31 ==>
  (MOD (r n + r m) 4294967296) = v ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Addw d n m" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Addw_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "aput 0 r d (asum 0 0 (aget 0 r n) (ashift 0 0 (aget 0 r m) 0) F) = UPDATE r d (MOD (r n + r m) 4294967296)" { apply al_addw_val >> { assumption | arith } }
    rewrite [Addw_def, go_def, ago_def, aadd_def]; simp [e, h2, h6] } }
qed

theorem pw_1: pow2 1 = 2
proof simp [pow2_num] qed

theorem pw_2: pow2 2 = 4
proof simp [pow2_num] qed

theorem pw_3: pow2 3 = 8
proof simp [pow2_num] qed

theorem pw_4: pow2 4 = 16
proof simp [pow2_num] qed

theorem pw_5: pow2 5 = 32
proof simp [pow2_num] qed

theorem pw_6: pow2 6 = 64
proof simp [pow2_num] qed

theorem pw_7: pow2 7 = 128
proof simp [pow2_num] qed

theorem pw_8: pow2 8 = 256
proof simp [pow2_num] qed

theorem pw_9: pow2 9 = 512
proof simp [pow2_num] qed

theorem pw_10: pow2 10 = 1024
proof simp [pow2_num] qed

theorem pw_11: pow2 11 = 2048
proof simp [pow2_num] qed

theorem pw_12: pow2 12 = 4096
proof simp [pow2_num] qed

theorem pw_13: pow2 13 = 8192
proof simp [pow2_num] qed

theorem pw_14: pow2 14 = 16384
proof simp [pow2_num] qed

theorem pw_15: pow2 15 = 32768
proof simp [pow2_num] qed

theorem pw_16: pow2 16 = 65536
proof simp [pow2_num] qed

theorem pw_17: pow2 17 = 131072
proof simp [pow2_num] qed

theorem pw_18: pow2 18 = 262144
proof simp [pow2_num] qed

theorem pw_19: pow2 19 = 524288
proof simp [pow2_num] qed

theorem pw_20: pow2 20 = 1048576
proof simp [pow2_num] qed

theorem pw_21: pow2 21 = 2097152
proof simp [pow2_num] qed

theorem pw_22: pow2 22 = 4194304
proof simp [pow2_num] qed

theorem pw_23: pow2 23 = 8388608
proof simp [pow2_num] qed

theorem pw_24: pow2 24 = 16777216
proof simp [pow2_num] qed

theorem pw_25: pow2 25 = 33554432
proof simp [pow2_num] qed

theorem pw_26: pow2 26 = 67108864
proof simp [pow2_num] qed

theorem pw_27: pow2 27 = 134217728
proof simp [pow2_num] qed

theorem pw_28: pow2 28 = 268435456
proof simp [pow2_num] qed

theorem pw_29: pow2 29 = 536870912
proof simp [pow2_num] qed

theorem pw_30: pow2 30 = 1073741824
proof simp [pow2_num] qed

theorem pw_31: pow2 31 = 2147483648
proof simp [pow2_num] qed

theorem pw_32: pow2 32 = 4294967296
proof simp [pow2_num] qed

theorem pw_33: pow2 33 = 8589934592
proof simp [pow2_num] qed

theorem pw_34: pow2 34 = 17179869184
proof simp [pow2_num] qed

theorem pw_35: pow2 35 = 34359738368
proof simp [pow2_num] qed

theorem pw_36: pow2 36 = 68719476736
proof simp [pow2_num] qed

theorem pw_37: pow2 37 = 137438953472
proof simp [pow2_num] qed

theorem pw_38: pow2 38 = 274877906944
proof simp [pow2_num] qed

theorem pw_39: pow2 39 = 549755813888
proof simp [pow2_num] qed

theorem pw_40: pow2 40 = 1099511627776
proof simp [pow2_num] qed

theorem pw_41: pow2 41 = 2199023255552
proof simp [pow2_num] qed

theorem pw_42: pow2 42 = 4398046511104
proof simp [pow2_num] qed

theorem pw_43: pow2 43 = 8796093022208
proof simp [pow2_num] qed

theorem pw_44: pow2 44 = 17592186044416
proof simp [pow2_num] qed

theorem pw_45: pow2 45 = 35184372088832
proof simp [pow2_num] qed

theorem pw_46: pow2 46 = 70368744177664
proof simp [pow2_num] qed

theorem pw_47: pow2 47 = 140737488355328
proof simp [pow2_num] qed

theorem pw_48: pow2 48 = 281474976710656
proof simp [pow2_num] qed

theorem pw_49: pow2 49 = 562949953421312
proof simp [pow2_num] qed

theorem pw_50: pow2 50 = 1125899906842624
proof simp [pow2_num] qed

theorem pw_51: pow2 51 = 2251799813685248
proof simp [pow2_num] qed

theorem pw_52: pow2 52 = 4503599627370496
proof simp [pow2_num] qed

theorem pw_53: pow2 53 = 9007199254740992
proof simp [pow2_num] qed

theorem pw_54: pow2 54 = 18014398509481984
proof simp [pow2_num] qed

theorem pw_55: pow2 55 = 36028797018963968
proof simp [pow2_num] qed

theorem pw_56: pow2 56 = 72057594037927936
proof simp [pow2_num] qed

theorem pw_57: pow2 57 = 144115188075855872
proof simp [pow2_num] qed

theorem pw_58: pow2 58 = 288230376151711744
proof simp [pow2_num] qed

theorem pw_59: pow2 59 = 576460752303423488
proof simp [pow2_num] qed

theorem pw_60: pow2 60 = 1152921504606846976
proof simp [pow2_num] qed

theorem pw_61: pow2 61 = 2305843009213693952
proof simp [pow2_num] qed

theorem pw_62: pow2 62 = 4611686018427387904
proof simp [pow2_num] qed

theorem pw_63: pow2 63 = 9223372036854775808
proof simp [pow2_num] qed

theorem al_if_lt: !c (a:num) b k. (c ==> a < k) ==> (~c ==> b < k) ==> (if c then a else b) < k
proof
  intro; cases "c"
  { simp [h3]; apply h1; assumption }
  { simp [h3]; apply h2; assumption }
qed

theorem al_mod_bd: !x k. 0 < k ==> MOD x k < k
proof
  intro; note d div_mod "x" "k"
  have e "x = k * DIV x k + MOD x k /\ MOD x k < k" { apply d; assumption }
  cases e; assumption
qed

theorem al_put_bd: !s i v j k. v < k ==> sq_at s j < k ==> sq_at (sq_put s i v) j < k
proof
  intro; rewrite [sq_at_put_if]; apply al_if_lt >> { { intro; assumption } | { intro; assumption } }
qed

theorem al_snoc: !t i v x w. i < sq_len t ==> sq_sub t 0 i = x ==> v = w ==> sq_sub (sq_put t i v) 0 (i + 1) = sq_push x w
proof
  intro
  have s "sq_sub (sq_put t i v) 0 (i + 1) = sq_push (sq_sub (sq_put t i v) 0 i) (sq_at (sq_put t i v) i)" { apply sq_sub_snoc; arith }
  have a "sq_at (sq_put t i v) i = v" { simp [sq_at_put_if, h1] }
  have c "sq_sub (sq_put t i v) 0 i = sq_sub t 0 i" { apply sq_sub_cong >> { arith | { intro; have ne "~(i' = i)" { arith }; simp [sq_at_put_if, ne] } } }
  rewrite [s]; rewrite [a, c]; rewrite [h2, h3]
qed

theorem al_whole: !t n x. sq_len t = n ==> sq_sub t 0 n = x ==> t = x
proof
  intro
  have e "sq_sub t 0 (sq_len t) = t" { apply sq_sub_all }
  have f "sq_sub t 0 n = t" { have g "n = sq_len t" { rewrite [h1] }; rewrite [g, e] }
  simp_at h2 [f]; assumption
qed

theorem al_all: !t x. sq_sub t 0 (sq_len t) = x ==> t = x
proof
  intro; apply al_whole "t" "sq_len t" "x" >> { simp [] | assumption }
qed

theorem al_byte_eq: !a b c. a < 256 ==> b < 256 ==> BXOR a b = c ==> MOD (BXOR a b) 256 = c
proof
  intro
  note f bxor_facts "a" "b"
  have l "BXOR a b < 256" { cases f; cases h5; apply h5; conjs >> assumption }
  have m "MOD (BXOR a b) 256 = BXOR a b" { apply al_mod_lt; assumption }
  have e "MOD (BXOR a b) 256 = c" { rewrite [m]; assumption }
  assumption
qed

theorem al_sub_sub0: !s a b n. a + n <= b ==> sq_sub (sq_sub s a b) 0 n = sq_sub s a (a + n)
proof
  intro
  have d "DIFF (a + n) a = n" { diffs; arith }
  have z "DIFF n 0 = n" { diffs; arith }
  apply sq_ext >> { { simp [sq_len_sub, d, z] } | {
    intro; simp_at h2 [sq_len_sub, z]
    have i "i < DIFF b a" { diffs; arith }
    simp [sq_at_sub, d, z, i, h2] } }
qed

theorem al_sub_sub: !s a b n c. a + n <= b ==> a + n = c ==> sq_sub (sq_sub s a b) 0 n = sq_sub s a c
proof
  intro
  have e "sq_sub (sq_sub s a b) 0 n = sq_sub s a (a + n)" { apply al_sub_sub0; assumption }
  rewrite [e, h2]
qed

theorem al_bytes8: !v. v < WORD ==>
  MOD v 256 + 256 * MOD (DIV v 256) 256 + 65536 * MOD (DIV v 65536) 256 + 16777216 * MOD (DIV v 16777216) 256 + 4294967296 * MOD (DIV v 4294967296) 256 + 1099511627776 * MOD (DIV v 1099511627776) 256 + 281474976710656 * MOD (DIV v 281474976710656) 256 + 72057594037927936 * MOD (DIV v 72057594037927936) 256 = v
proof
  intro
  unfold_at h1 [WORD_def]
  have e2 "DIV v 65536 = DIV (DIV v 256) 256" { apply arith_div "v" "65536" "DIV (DIV v 256) 256" "256 * MOD (DIV v 256) 256 + MOD v 256" >> arith }
  have e3 "DIV v 16777216 = DIV (DIV v 65536) 256" { apply arith_div "v" "16777216" "DIV (DIV v 65536) 256" "65536 * MOD (DIV v 65536) 256 + MOD v 65536" >> arith }
  have e4 "DIV v 4294967296 = DIV (DIV v 16777216) 256" { apply arith_div "v" "4294967296" "DIV (DIV v 16777216) 256" "16777216 * MOD (DIV v 16777216) 256 + MOD v 16777216" >> arith }
  have e5 "DIV v 1099511627776 = DIV (DIV v 4294967296) 256" { apply arith_div "v" "1099511627776" "DIV (DIV v 4294967296) 256" "4294967296 * MOD (DIV v 4294967296) 256 + MOD v 4294967296" >> arith }
  have e6 "DIV v 281474976710656 = DIV (DIV v 1099511627776) 256" { apply arith_div "v" "281474976710656" "DIV (DIV v 1099511627776) 256" "1099511627776 * MOD (DIV v 1099511627776) 256 + MOD v 1099511627776" >> arith }
  have e7 "DIV v 72057594037927936 = DIV (DIV v 281474976710656) 256" { apply arith_div "v" "72057594037927936" "DIV (DIV v 281474976710656) 256" "281474976710656 * MOD (DIV v 281474976710656) 256 + MOD v 281474976710656" >> arith }
  have top "DIV (DIV v 72057594037927936) 256 = 0" { apply arith_div "DIV v 72057594037927936" "256" "0" "DIV v 72057594037927936" >> arith }
  arith
qed

theorem al_of_eq: !s n x. sq_len s = n ==> s = x ==> sq_of n (sq_at s) = x
proof
  intro
  have e "sq_of (sq_len s) (sq_at s) = s" { apply sq_of_at }
  have f "sq_of n (sq_at s) = s" { have g "n = sq_len s" { rewrite [h1] }; rewrite [g, e] }
  simp_at h2 []; rewrite [f]; assumption
qed

theorem al_of_back: !s x. sq_of (sq_len s) (sq_at s) = x ==> s = x
proof
  intro
  have e "sq_of (sq_len s) (sq_at s) = s" { apply sq_of_at }
  simp_at h1 [e]; assumption
qed

theorem wadd_twice: !p a b. WADD (WADD p a) b = WADD p (a + b)
proof
  intro
  have w "0 < WORD" { simp [WORD_def] }
  have d1 "p + a = WORD * DIV (p + a) WORD + MOD (p + a) WORD /\ MOD (p + a) WORD < WORD" { apply div_mod; assumption }
  have d2 "MOD (p + a) WORD + b = WORD * DIV (MOD (p + a) WORD + b) WORD + MOD (MOD (p + a) WORD + b) WORD /\ MOD (MOD (p + a) WORD + b) WORD < WORD" { apply div_mod; assumption }
  have x "MOD (p + (a + b)) WORD = MOD (MOD (p + a) WORD + b) WORD" {
    apply arith_mod "p + (a + b)" "WORD" "DIV (p + a) WORD + DIV (MOD (p + a) WORD + b) WORD" "MOD (MOD (p + a) WORD + b) WORD" >> {
      { cases d1; cases d2; rewrite [mult_add]
        have m1 "DIV (p + a) WORD * WORD = WORD * DIV (p + a) WORD" { apply arith_mult_comm }
        have m2 "DIV (MOD (p + a) WORD + b) WORD * WORD = WORD * DIV (MOD (p + a) WORD + b) WORD" { apply arith_mult_comm }
        rewrite [m1, m2]; arith } | { cases d2; assumption } } }
  rewrite [WADD_def, x]
qed

define fclob r a b v = setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v);

theorem fclob_keep: !r a b v y. y < 64 \/ 96 <= y ==> fclob r a b v y = r y
proof
  intro
  have d "y < 64 \/ 96 <= y" { assumption }
  have a "setv (setv (setv r 0 (dput a)) 1 (dput b)) 0 (dput v) y = setv (setv r 0 (dput a)) 1 (dput b) y" { apply setv_other; cases d { left; arith } { right; arith } }
  have b "setv (setv r 0 (dput a)) 1 (dput b) y = setv r 0 (dput a) y" { apply setv_other; cases d { left; arith } { right; arith } }
  have c "setv r 0 (dput a) y = r y" { apply setv_other; cases d { left; arith } { right; arith } }
  rewrite [fclob_def, a, b, c]
qed

theorem cs_fmd1: !p1 f p d n r z c A Q. f p = Fmd d n ==> WADD p 4 = p1 ==>
  tri f (cst p1 (setv r d (dput (r n))) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Fmd d n" "r" "z" "c" "A" "p1" "setv r d (dput (r n))" "z" "c" "A" >> { assumption | { simp [Fmd_def, tame_def] } | {
    intro; exists "h" "nf" "vf"; rewrite [Fmd_def, go_def, vgo_def]; simp [h2] } }
qed

theorem cs_fmx1: !v p1 f p d n r z c A Q. f p = Fmx d n ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> dget r n = v) ==>
  tri f (cst p1 (UPDATE r d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Fmx d n" "r" "z" "c" "A" "p1" "UPDATE r d v" "z" "c" "A" >> { assumption | { simp [Fmx_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "dget r n = v" { apply h3; assumption }
    rewrite [Fmx_def, go_def, vgo_def]; simp [h2, e] } }
qed

theorem cs_fad1: !v p1 f p d n m r z c A Q. f p = Fad d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fadd (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  tri f (cst p1 (setv r d (dput v)) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Fad d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fad_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fadd (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fad_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fad0: !v p4 m d f p n r z c A Q. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fadd (r n) (r m) = v ==> r 32 = 0 ==>
  tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> tri f (cst p r z c A) Q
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
  have t "tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1 "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1 "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fad1 "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1 "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem cs_fml1: !v p1 f p d n m r z c A Q. f p = Fml d n m ==> WADD p 4 = p1 ==> ((!y. r y < WORD) ==> fmul (dget r n) (dget r m) = v) ==> r 32 = 0 ==>
  tri f (cst p1 (setv r d (dput v)) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  apply cst_go "f" "p" "Fml d n m" "r" "z" "c" "A" "p1" "setv r d (dput v)" "z" "c" "A" >> { assumption | { simp [Fml_def, tame_def] } | {
    intro; exists "h" "nf" "vf"
    have e "fmul (dget r n) (dget r m) = v" { apply h3; assumption }
    rewrite [Fml_def, go_def, vgo_def]; simp [h2, h4, e] } }
qed

theorem cs_fml0: !v p4 m d f p n r z c A Q. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> fmul (r n) (r m) = v ==> r 32 = 0 ==>
  tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q ==> tri f (cst p r z c A) Q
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
  have t "tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { assumption }
  unfold_at t [fclob_def]
  apply cs_fmd1 "WADD p 4" "f" "p" "0" "n" >> { assumption | { simp [] } | {
  apply cs_fmd1 "WADD p 8" "f" "WADD p 4" "1" "m" >> { assumption | { simp [] } | {
  rewrite [e1]
  apply cs_fml1 "v" "WADD p 12" "f" "WADD p 8" "0" "0" "1" >> { assumption | { simp [] } | {
  apply cs_fmx1 "v" "p4" "f" "WADD p 12" "d" "0" >> { assumption | { rewrite [w16]; assumption } } } } } } } }
qed

theorem fclob_low: !r a b v y. y < 64 ==> fclob r a b v y = r y
proof intro; apply fclob_keep; left; assumption qed

theorem abi_on_fclob: !S k a b v r. abi_on S k r ==> abi_on S (fclob k a b v) r
proof
  intro; unfold_at h1 [abi_on_def]; unfold [abi_on_def]; intro
  have c "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
  have e "fclob k a b v y = k y" { apply fclob_keep; cases c { left; arith } { right; arith } }
  rewrite [e]; apply h1 >> assumption
qed

theorem cs_fad: !v p4 m d a b f p n r z c A Q. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fad 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fadd a b = v ==> r 32 = 0 ==>
  tri f (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fadd (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "tri f (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fad0 "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed

theorem cs_fml: !v p4 m d a b f p n r z c A Q. f p = Fmd 0 n ==> f (WADD p 4) = Fmd 1 m ==> f (WADD p 8) = Fml 0 0 1 ==>
  f (WADD p 12) = Fmx d 0 ==> WADD p 16 = p4 ==> n < 64 /\ m < 64 ==> r n = a ==> r m = b ==> fmul a b = v ==> r 32 = 0 ==>
  tri f (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q ==> tri f (cst p r z c A) Q
proof
  intro
  have ea "a = r n" { rewrite [h8] }
  have eb "b = r m" { rewrite [h9] }
  have fv "fmul (r n) (r m) = v" { rewrite [h8, h9]; assumption }
  have t "tri f (cst p4 (UPDATE (fclob r a b v) d v) z c A) Q" { assumption }
  have t2 "tri f (cst p4 (UPDATE (fclob r (r n) (r m) v) d v) z c A) Q" { rewrite [h8, h9]; assumption }
  apply cs_fml0 "v" "p4" "m" "d" "f" "p" "n" >> assumption
qed
