define canstep (N:'s -> 't -> 's -> 't -> bool) s t = ?s1 t1. N s t s1 t1;

define ends (N:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (k:num) (P:'s -> 't -> bool) (s:'s) (t:'t) =
  !(X:num -> 's -> 't -> bool). (!k s t. P s t ==> X k s t) /\
    (!k s t. G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> X k s1 t1) ==> X (k + 1) s t) ==> X k s t;

theorem ends_induct: !N G P (X:num -> 's -> 't -> bool). (!k s t. P s t ==> X k s t) /\
  (!k s t. G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> X k s1 t1) ==> X (k + 1) s t) ==>
  !k s t. ends N G k P s t ==> X k s t
proof
  intro; unfold_at h3 [ends_def]; apply h3 >> assumption
qed

theorem ends_rule1: !N G k P (s:'s) (t:'t). P s t ==> ends N G k P s t
proof
  intro; unfold [ends_def]; intro; apply h2; assumption
qed

theorem ends_rule2: !N G k P (s:'s) (t:'t). G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> ends N G k P s1 t1) ==> ends N G (k + 1) P s t
proof
  intro; unfold [ends_def]; intro
  apply h5 >> { assumption | { intro; apply ends_induct "N" "G" "P" "X" >> { assumption | { split >> assumption } | { apply h3; assumption } } } }
qed

theorem ends_mono: !N G P k (s:'s) (t:'t). ends N G k P s t ==> !m. k <= m ==> ends N G m P s t
proof
  intro1; intro1; intro1; apply ends_induct
  { intro; apply ends_rule1; assumption }
  { intro
    have l "k + 1 <= m" { assumption }
    unfold_at l [le_def]
    have e "m = (k + k') + 1" { arith }
    rewrite [e]; apply ends_rule2 >> { assumption | { intro; apply h3 >> { assumption | arith } } } }
qed

theorem ends_weak: !N (G:'t -> bool) G1 (P:'s -> 't -> bool) P1. (!t. G t ==> G1 t) ==> (!s t. P s t ==> P1 s t) ==>
  !k s t. ends N G k P s t ==> ends N G1 k P1 s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; apply ends_induct
  { intro; apply ends_rule1; apply h2; assumption }
  { intro; apply ends_rule2 >> { assumption | { apply h1; assumption } | { intro; apply h5; assumption } } }
qed

theorem ends_seq0: !N G b (Q:'s -> 't -> bool) k s t. ends N G k (\s1 t1. ends N G b Q s1 t1) s t ==> ends N G (k + b) Q s t
proof
  intro1; intro1; intro1; intro1; apply ends_induct
  { intro; apply ends_mono "N" "G" "Q" "b" >> { assumption | arith } }
  { intro
    have e "k + 1 + b = (k + b) + 1" { arith }
    rewrite [e]; apply ends_rule2 >> { assumption | { intro; apply h3; assumption } } }
qed

theorem ends_seq: !N G a b (P:'s -> 't -> bool) (Q:'s -> 't -> bool) s t.
  ends N G a P s t ==> (!s1 t1. P s1 t1 ==> ends N G b Q s1 t1) ==> ends N G (a + b) Q s t
proof
  intro; apply ends_seq0
  apply ends_weak "N" "G" "G" "P" >> { assumption | { intro; assumption } | { intro; apply h2; assumption } }
qed

theorem ends_sum: !N G a b c (P:'s -> 't -> bool) (Q:'s -> 't -> bool) s t.
  ends N G a P s t ==> (!s1 t1. P s1 t1 ==> ends N G b Q s1 t1) ==> a + b <= c ==> ends N G c Q s t
proof
  intro; apply ends_mono "N" "G" "Q" "a + b" >> { arith | { apply ends_seq "N" "G" "a" "b" "P" >> assumption } }
qed

theorem ends_cases: !N G (P:'s -> 't -> bool) k s t. ends N G k P s t ==>
  P s t \/ (?j. k = j + 1 /\ G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> ends N G j P s1 t1))
proof
  intro1; intro1; intro1; intro1
  have all "!k s t. ends N G k (P:'s -> 't -> bool) s t ==> ends N G k P s t /\ (P s t \/ (?j. k = j + 1 /\ G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> ends N G j P s1 t1)))"
    { apply ends_induct
      { intro; split { apply ends_rule1; assumption } { left; assumption } }
      { intro; split
        { apply ends_rule2 >> { assumption | { intro; have b "ends N G k P s1 t1 /\ (P s1 t1 \/ (?j. k = j + 1 /\ G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> ends N G j P s2 t2)))" { apply h3; assumption }; cases b; assumption } } }
        { right; exists "k"; conjs >> { simp | assumption | { intro; have b "ends N G k P s1 t1 /\ (P s1 t1 \/ (?j. k = j + 1 /\ G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> ends N G j P s2 t2)))" { apply h3; assumption }; cases b; assumption } } } } }
  intro; have b "ends N G k (P:'s -> 't -> bool) s t /\ (P s t \/ (?j. k = j + 1 /\ G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> ends N G j P s1 t1)))" { apply all; assumption }
  cases b; assumption
qed

define det (N:'s -> 't -> 's -> 't -> bool) (g:'s -> 's) = !s t s1 t1. N s t s1 t1 <=> s1 = g s /\ t1 = t;

theorem ends_det: !N (g:'s -> 's) (G:'t -> bool) k P s (t:'t). det N g ==> G t ==> ends N G k P (g s) t ==> ends N G (k + 1) P s t
proof
  intro; have d "det N (g:'s -> 's)" { assumption }; unfold_at d [det_def]
  apply ends_rule2 >> { assumption | { unfold [canstep_def]; exists "g s" "t"; simp [h4] } | { intro; simp_at h5 [h4]; rewrite [h5, h6]; assumption } }
qed

define plays (N:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (s:'s) (t:'t) =
  ?(I:'s -> 't -> bool). I s t /\ (!s t. I s t ==> G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> I s1 t1));

theorem plays_step: !N G (s:'s) (t:'t). plays N G s t ==> G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> plays N G s1 t1)
proof
  intro; have p "plays N G (s:'s) (t:'t)" { assumption }; unfold_at p [plays_def]
  have i "!s t. (I:'s -> 't -> bool) s t ==> G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> I s1 t1)" { assumption }
  have a "G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> (I:'s -> 't -> bool) s1 t1)" { apply i; assumption }
  conjs { cases a; assumption } { cases a; assumption }
    { intro; unfold [plays_def]; exists "I"; split { cases a; apply h7; assumption } { assumption } }
qed

theorem ends_le: !k m N G (P:'s -> 't -> bool) s t. k <= m ==> ends N G k P s t ==> ends N G m P s t
proof
  intro; apply ends_mono "N" "G" "P" "k" >> assumption
qed

datatype elog = Enil | Ev num num (num -> num) elog;

primrec eapp: (!e. eapp Enil e = e) /\ (!k n b d e. eapp (Ev k n b d) e = Ev k n b (eapp d e));

define arm (f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (t:'t) (s1:mach) (t1:'t) = (s1 = step s f R W /\ t1 = t);

theorem arm_det: !f R W. det (arm f R W) (\s:mach. step s f R W)
proof
  intro; unfold [det_def, arm_def]; intro; simp
qed

theorem lift_in: !f R W s u k. reaches_in f R W s u k ==> !(G:'t -> bool) t. G t ==> ends (arm f R W) G k (\s1 t1. s1 = u /\ t1 = t) s t
proof
  apply reaches_in_induct
  { intro; apply ends_rule1; simp }
  { intro; note d arm_det "f" "R" "W"
    apply ends_det "arm f R W" "\s:mach. step s f R W" >> { assumption | apply arm_det | { apply h1; assumption } | { simp []; apply h1; assumption } } }
qed

theorem lift: !k f R W s u (G:'t -> bool) t. took k f R W s u ==> G t ==> ends (arm f R W) G k (\s1 t1. s1 = u /\ t1 = t) s t
proof
  intro; have a "took k f R W s u" { assumption }; unfold_at a [took_def]
  apply lift_in "f" "R" "W" "s" "u" "k" >> assumption
qed

theorem lift_spent: !c B f R W s u (G:'t -> bool) t. spent c B f R W s u ==> G t ==> ends (arm f R W) G (DIFF B c) (\s1 t1. s1 = u /\ t1 = t) s t
proof
  intro; have a "spent c B f R W s u" { assumption }; unfold_at a [spent_def]
  apply ends_mono "arm f R W" "G" "\s1 t1. s1 = u /\ t1 = t" "k" >> { { apply lift "k" "f" "R" "W" "s" "u" >> assumption } | { have e "B = c + DIFF B c" { apply diff_spec; arith }; arith } }
qed

theorem ends_reach: !N G (P:mach -> 't -> bool) k s t. ends N G k P s t ==> !f R W. N = arm f R W ==>
  ?u t1 j. reaches_in f R W s u j /\ j <= k /\ P u t1
proof
  intro1; intro1; intro1; apply ends_induct
  { intro; exists "s" "t" "0"; conjs >> { apply reaches_in_rule1 | arith | assumption } }
  { intro
    have nx "N s t (step s f R W) t" { rewrite [h4, arm_def]; simp }
    obtain "?u t1 j. reaches_in f R W (step s f R W) u j /\ j <= k /\ (P:mach -> 't -> bool) u t1" { apply h3 "step s f R W" "t" >> assumption }
    exists "u" "t1" "j + 1"; conjs >> { { apply reaches_in_rule2; assumption } | arith | assumption } }
qed

theorem eapp_nil: !e. eapp e Enil = e
proof apply elog_induct { rewrite [eapp_def] } { intro; rewrite [eapp_def, h1] } qed

theorem eapp_assoc: !a b c. eapp (eapp a b) c = eapp a (eapp b c)
proof apply elog_induct { intro; rewrite [eapp_def] } { intro; rewrite [eapp_def, h1] } qed

define evs (N:'s -> 't -> 's -> 't -> bool) (G:'t -> bool) (P:'s -> 't -> bool) (s:'s) (t:'t) =
  !(X:'s -> 't -> bool). (!s t. P s t ==> X s t) /\
    (!s t. G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> X s1 t1) ==> X s t) ==> X s t;

theorem evs_induct: !N G P (X:'s -> 't -> bool). (!s t. P s t ==> X s t) /\
  (!s t. G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> X s1 t1) ==> X s t) ==>
  !s t. evs N G P s t ==> X s t
proof
  intro; unfold_at h3 [evs_def]; apply h3 >> assumption
qed

theorem evs_rule1: !N G P (s:'s) (t:'t). P s t ==> evs N G P s t
proof
  intro; unfold [evs_def]; intro; apply h2; assumption
qed

theorem evs_rule2: !N G P (s:'s) (t:'t). G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> evs N G P s1 t1) ==> evs N G P s t
proof
  intro; unfold [evs_def]; intro
  apply h5 >> { assumption | { intro; apply evs_induct "N" "G" "P" "X" >> { assumption | { split >> assumption } | { apply h3; assumption } } } }
qed

theorem evs_cases: !N G (P:'s -> 't -> bool) s t. evs N G P s t ==>
  P s t \/ (G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> evs N G P s1 t1))
proof
  intro1; intro1; intro1
  have all "!s t. evs N G (P:'s -> 't -> bool) s t ==> evs N G P s t /\ (P s t \/ (G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> evs N G P s1 t1)))"
    { apply evs_induct
      { intro; split { apply evs_rule1; assumption } { left; assumption } }
      { intro; split
        { apply evs_rule2 >> { assumption | { intro; have b "evs N G P s1 t1 /\ (P s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> evs N G P s2 t2)))" { apply h3; assumption }; cases b; assumption } } }
        { right; conjs >> { assumption | { intro; have b "evs N G P s1 t1 /\ (P s1 t1 \/ (G t1 /\ canstep N s1 t1 /\ (!s2 t2. N s1 t1 s2 t2 ==> evs N G P s2 t2)))" { apply h3; assumption }; cases b; assumption } } } } }
  intro; have b "evs N G (P:'s -> 't -> bool) s t /\ (P s t \/ (G t /\ canstep N s t /\ (!s1 t1. N s t s1 t1 ==> evs N G P s1 t1)))" { apply all; assumption }
  cases b; assumption
qed

theorem ends_evs: !N G (P:'s -> 't -> bool) k s t. ends N G k P s t ==> evs N G P s t
proof
  intro1; intro1; intro1
  apply ends_induct
  { intro; apply evs_rule1; assumption }
  { intro; apply evs_rule2 >> { assumption | { intro; apply h3; assumption } } }
qed

theorem evs_seq: !N G (P:'s -> 't -> bool) (Q:'s -> 't -> bool) s t.
  evs N G P s t ==> (!s1 t1. P s1 t1 ==> evs N G Q s1 t1) ==> evs N G Q s t
proof
  intro1; intro1; intro1; intro1
  have all "!s t. evs N G (P:'s -> 't -> bool) s t ==> (!s1 t1. P s1 t1 ==> evs N G (Q:'s -> 't -> bool) s1 t1) ==> evs N G Q s t"
    { apply evs_induct
      { intro; apply h2; assumption }
      { intro; apply evs_rule2 >> { assumption | { intro; apply h3 >> assumption } } } }
  intro; apply all >> assumption
qed

theorem evs_weak: !N G G1 (P:'s -> 't -> bool) P1. (!t. G t ==> G1 t) ==> (!s t. P s t ==> P1 s t) ==>
  !s t. evs N G P s t ==> evs N G1 P1 s t
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1
  apply evs_induct
  { intro; apply evs_rule1; apply h2; assumption }
  { intro; apply evs_rule2 >> { { apply h1; assumption } | assumption | { intro; apply h5; assumption } } }
qed

theorem evs_keep: !N G (P:'s -> 't -> bool) (I:'s -> bool) s t. evs N G P s t ==> (!s t s1 t1. N s t s1 t1 ==> I s ==> I s1) ==> I s ==> evs N G (\u e. P u e /\ I u) s t
proof
  intro1; intro1; intro1; intro1
  have all "!s t. evs N G (P:'s -> 't -> bool) s t ==> (!s t s1 t1. N s t s1 t1 ==> (I:'s -> bool) s ==> I s1) ==> I s ==> evs N G (\u e. P u e /\ I u) s t"
    { apply evs_induct
      { intro; apply evs_rule1; simp []; split >> assumption }
      { intro; apply evs_rule2 >> { assumption | { intro; apply h3 >> { assumption | { apply h4 "s" "t" "s1" "t1" >> assumption } } } } } }
  intro; apply all >> assumption
qed

theorem evs_det: !N (g:'s -> 's) (G:'t -> bool) P. det N g ==> !s t. evs N G P s t ==> ?k. ends N G k P s t
proof
  intro1; intro1; intro1; intro1; intro1
  have d "det N (g:'s -> 's)" { assumption }
  apply evs_induct "N" "G" "P" "\s t. ?k. ends N G k (P:'s -> 't -> bool) s t"
  { intro; exists "0"; apply ends_rule1; assumption }
  { intro
    have nx "!s1 t1. N s t s1 t1 ==> ?k. ends N G k (P:'s -> 't -> bool) s1 t1" { assumption }
    have dd "!s t s1 t1. N s t s1 t1 <=> s1 = (g:'s -> 's) s /\ t1 = (t:'t)" { unfold_at d [det_def]; assumption }
    obtain "?k. ends N G k (P:'s -> 't -> bool) (g s) t" { apply nx; rewrite [dd]; simp }
    exists "k + 1"; apply ends_det "N" "g" >> assumption }
qed

theorem det_arm: !f (R:num -> bool) W. det (arm f R W:mach -> 't -> mach -> 't -> bool) (\s. step s f R W)
proof intro; unfold [det_def, arm_def]; intro; simp qed
