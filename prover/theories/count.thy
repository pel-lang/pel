inductive reaches_in:
  (!(f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach). reaches_in f R W s s 0) /\
  (!f R W s t k. reaches_in f R W (step s f R W) t k ==> reaches_in f R W s t (k + 1));

theorem reaches_in_plain: !f R W s t k. reaches_in f R W s t k ==> reaches f R W s t
proof
  apply reaches_in_induct
  { intro; apply reaches_rule1 }
  { intro; apply reaches_rule2; assumption }
qed

theorem reaches_in_trans: !f R W s t a. reaches_in f R W s t a ==> !u b. reaches_in f R W t u b ==> reaches_in f R W s u (a + b)
proof
  apply reaches_in_induct
  { intro; have e "0 + b = b" { arith }; rewrite [e]; assumption }
  { intro
    have e "k + 1 + b = (k + b) + 1" { arith }
    rewrite [e]
    apply reaches_in_rule2; apply h1; assumption }
qed

theorem reaches_in_sum: !f R W s t a u b c. reaches_in f R W s t a ==> reaches_in f R W t u b ==> a + b = c ==> reaches_in f R W s u c
proof
  intro
  have e "c = a + b" { arith }
  rewrite [e]
  apply reaches_in_trans "f" "R" "W" "s" "t" "a" >> assumption
qed

theorem reaches_in_next: !f R W s t k c. reaches_in f R W (step s f R W) t k ==> k + 1 = c ==> reaches_in f R W s t c
proof
  intro
  have e "c = k + 1" { arith }
  rewrite [e]
  apply reaches_in_rule2; assumption
qed

theorem reaches_in_one: !f R W s t. step s f R W = t ==> reaches_in f R W s t 1
proof
  intro
  have e2 "step s f R W = t" { assumption }
  apply reaches_in_next "f" "R" "W" "s" "t" "0"
  { rewrite [e2]; apply reaches_in_rule1 }
  { arith }
qed

define took k (f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (t:mach) = reaches_in f R W s t k;

define spent a B (f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach) (u:mach) = ?k. a + k <= B /\ took k f R W s u;

theorem took_start: !f R W s. took 0 f R W s s
proof intro; unfold [took_def]; apply reaches_in_rule1 qed

theorem fwd_step_in: !f R W s r z c p h nf vf t k k2.
  took k f R W s (Mach r z c p h nf vf) ==> go (f p) R W r z c p h nf vf = t ==> k + 1 = k2 ==> took k2 f R W s t
proof
  intro; unfold [took_def]
  have a "took k f R W s (Mach r z c p h nf vf)" { assumption }
  unfold_at a [took_def]
  have e "go (f p) R W r z c p h nf vf = t" { assumption }
  have one "reaches_in f R W (Mach r z c p h nf vf) t 1" { apply reaches_in_one; simp [step_def, e] }
  apply reaches_in_sum "f" "R" "W" "s" "Mach r z c p h nf vf" "k" "t" "1" >> assumption
qed

theorem reach_from_in: !f R W s t a. took a f R W s t ==> !(P:mach -> bool) c B.
  (?u. spent (c + a) B f R W t u /\ P u) ==> ?u. spent c B f R W s u /\ P u
proof
  intro
  have sp "spent (c + a) B f R W t u" { assumption }
  unfold_at sp [spent_def, took_def]
  have a1 "took a f R W s t" { assumption }
  unfold_at a1 [took_def]
  exists "u"; split
  { unfold [spent_def, took_def]; exists "a + k"; split { arith } { apply reaches_in_trans "f" "R" "W" "s" "t" "a" >> assumption } }
  { assumption }
qed

theorem reach_here_in: !f R W s (P:mach -> bool) c B. c <= B ==> P s ==> ?u. spent c B f R W s u /\ P u
proof
  intro; exists "s"; split
  { unfold [spent_def, took_def]; exists "0"; split { arith } { apply reaches_in_rule1 } }
  { assumption }
qed

theorem spent_from: !f R W s (P:mach -> bool) b c B.
  (?u. spent 0 b f R W s u /\ P u) ==> c + b <= B ==> ?u. spent c B f R W s u /\ P u
proof
  intro
  have sp "spent 0 b f R W s u" { assumption }
  unfold_at sp [spent_def, took_def]
  exists "u"; split
  { unfold [spent_def, took_def]; exists "k"; split { arith } { assumption } }
  { assumption }
qed

theorem spent_plain: !f R W s (P:mach -> bool) c B. (?u. spent c B f R W s u /\ P u) ==> ?u. reaches f R W s u /\ P u
proof
  intro
  have sp "spent c B f R W s u" { assumption }
  unfold_at sp [spent_def, took_def]
  exists "u"; split { apply reaches_in_plain "f" "R" "W" "s" "u" "k"; assumption } { assumption }
qed

theorem mloop_in: !f R W (I:mach -> bool) (m:mach -> num) (pot:mach -> num) (P:mach -> bool) c.
  (!t. I t ==> c <= pot t) ==>
  (!t. I t ==> ?u. spent 0 c f R W t u /\ (P u \/ I u /\ m u < m t /\ c + pot u <= pot t)) ==>
  !s. I s ==> ?u. spent 0 (pot s) f R W s u /\ P u
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have lo "!t. (I:mach -> bool) t ==> c <= (pot:mach -> num) t" { assumption }
  have st "!t. (I:mach -> bool) t ==> ?u. spent 0 c f R W t u /\ ((P:mach -> bool) u \/ I u /\ (m:mach -> num) u < m t /\ c + (pot:mach -> num) u <= pot t)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> (I:mach -> bool) y ==> ?u. spent 0 ((pot:mach -> num) y) f R W y u /\ (P:mach -> bool) u" { assumption }
  have lox "c <= (pot:mach -> num) x" { apply lo; assumption }
  obtain "?u. spent 0 c f R W x u /\ ((P:mach -> bool) u \/ (I:mach -> bool) u /\ (m:mach -> num) u < m x /\ c + (pot:mach -> num) u <= pot x)" { apply st; assumption }
  have sp "spent 0 c f R W x u" { assumption }
  unfold_at sp [spent_def, took_def]
  cases "(P:mach -> bool) u"
  { exists "u"; split { unfold [spent_def, took_def]; exists "k"; split { arith } { assumption } } { assumption } }
  { have more "(I:mach -> bool) u /\ (m:mach -> num) u < m x /\ c + (pot:mach -> num) u <= pot x" { auto }
    obtain "?v. spent 0 ((pot:mach -> num) u) f R W u v /\ (P:mach -> bool) v" { apply ih >> { assumption | auto } }
    have sp2 "spent 0 ((pot:mach -> num) u) f R W u v" { assumption }
    unfold_at sp2 [spent_def, took_def]
    exists "v"; split
    { unfold [spent_def, took_def]; exists "k + k'"; split { arith } { apply reaches_in_trans "f" "R" "W" "x" "u" "k" >> assumption } }
    { assumption } }
qed

theorem at_reach_in: !f R W s v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) c B. spent c B f R W s v /\ at v G ==> ?k z1 c1 p1 h1 j nf1 vf1. c + j <= B /\ took j f R W s (Mach k z1 c1 p1 h1 nf1 vf1) /\ G k z1 c1 p1 h1
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have g "!v. spent c B f R W s v /\ at v (G:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?k z1 c1 p1 h1 j nf1 vf1. c + j <= B /\ took j f R W s (Mach k z1 c1 p1 h1 nf1 vf1) /\ G k z1 c1 p1 h1"
    { apply mach_induct; simp [at_def, spent_def]; intro; exists "x0" "x1" "x2" "x3" "x4" "k"; split { assumption } { exists "x5" "x6"; split >> assumption } }
  apply g
qed

define meets_in (B:(num -> num) -> num) f q n (M:(num -> num) -> num -> bool) Z = !R W r z c h (Q:num -> (num -> num) -> bool) nf vf.
  fine r h /\ stack R W r n /\ Z (safe R r n) (safe W r n) r h Q ==>
  ?k z1 c1 h1 j nf1 vf1. j <= B r /\ took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\
    abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> h1 p = h p);

theorem meets_in_plain: !B f q n M Z. meets_in B f q n M Z ==> meets f q n M Z
proof
  intro; unfold [meets_def]; intro
  have m "meets_in B f q n M Z" { assumption }
  unfold_at m [meets_in_def]
  obtain "?k z1 c1 h1 j nf1 vf1. j <= B r /\ took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ (Q:num -> (num -> num) -> bool) (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { apply h5 >> assumption }
  have t "took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1)" { assumption }
  unfold_at t [took_def]
  exists "k" "z1" "c1" "h1" "nf1" "vf1"
  conjs >> { { apply reaches_in_plain "f" "R" "W" "Mach r z c q h nf vf" "Mach k z1 c1 (r 30) h1 nf1 vf1" "j"; assumption } | assumption }
qed

theorem mloop_spent: !f R W (I:mach -> bool) (m:mach -> num) (pot:mach -> num) (P:mach -> bool).
  (!t. I t ==> ?a u. spent a (pot t) f R W t u /\ (P u \/ I u /\ m u < m t /\ pot u <= a)) ==>
  !s. I s ==> ?u. spent 0 (pot s) f R W s u /\ P u
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  have st "!t. (I:mach -> bool) t ==> ?a u. spent a ((pot:mach -> num) t) f R W t u /\ ((P:mach -> bool) u \/ I u /\ (m:mach -> num) u < m t /\ pot u <= a)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> (I:mach -> bool) y ==> ?u. spent 0 ((pot:mach -> num) y) f R W y u /\ (P:mach -> bool) u" { assumption }
  obtain "?a u. spent a ((pot:mach -> num) x) f R W x u /\ ((P:mach -> bool) u \/ (I:mach -> bool) u /\ (m:mach -> num) u < m x /\ pot u <= a)" { apply st; assumption }
  have sp "spent a ((pot:mach -> num) x) f R W x u" { assumption }
  unfold_at sp [spent_def, took_def]
  cases "(P:mach -> bool) u"
  { exists "u"; split { unfold [spent_def, took_def]; exists "k"; split { arith } { assumption } } { assumption } }
  { have more "(I:mach -> bool) u /\ (m:mach -> num) u < m x /\ (pot:mach -> num) u <= a" { auto }
    obtain "?v. spent 0 ((pot:mach -> num) u) f R W u v /\ (P:mach -> bool) v" { apply ih >> { assumption | auto } }
    have sp2 "spent 0 ((pot:mach -> num) u) f R W u v" { assumption }
    unfold_at sp2 [spent_def, took_def]
    exists "v"; split
    { unfold [spent_def, took_def]; exists "k + k'"; split { arith } { apply reaches_in_trans "f" "R" "W" "x" "u" "k" >> assumption } }
    { assumption } }
qed

primrec mpc: (!r z c p h nf vf. mpc (Mach r z c p h nf vf) = p);
