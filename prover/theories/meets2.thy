define meets2_in (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C (B:(num -> num) -> (num -> num) -> num) (n:num)
  (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> 't -> 't -> bool)
  (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) (q:num) =
  !R W s t Q. c_enter C s q /\ c_room C R W s n /\
    Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
    ends (N R W) (A (c_args C s) (c_mem C s) t) (B (c_args C s) (c_mem C s))
      (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\
        (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t;

define meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C (n:num)
  (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> 't -> 't -> bool)
  (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) (q:num) =
  !R W s t Q. c_enter C s q /\ c_room C R W s n /\
    Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
    ?k. ends (N R W) (A (c_args C s) (c_mem C s) t) k
      (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\
        (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t;

theorem in_any: !N C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2_in (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C B n M A Z q ==> meets2_any N C n M A Z q
proof
  intro; have m "meets2_in (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }
  unfold_at m [meets2_in_def]; unfold [meets2_any_def]; intro
  exists "B (c_args C s) (c_mem C s)"; apply h2 >> assumption
qed

define quiet (a:num -> num) (h:num -> num) (t:elog) (t1:elog) = (t1 = t);

define lift_z (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> (num -> (num -> num) -> bool) -> bool) U V a h (t:elog) (Q:num -> (num -> num) -> elog -> bool) =
  Z U V a h (\v h1. Q v h1 t);

theorem meets_in_meets2: !B f q n M Z. meets_in B f q n M Z ==> meets2_in (arm f) arm_std (\a h. B a) n M quiet (lift_z Z) q
proof
  intro; have m "meets_in B f q n M Z" { assumption }; unfold_at m [meets_in_def]
  unfold [meets2_in_def, arm_std_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s = q" { assumption }; have b "mpc s = x3" { rewrite [se, mpc_def] }; arith }
  have fn "fine x0 x4" { have a "fine (regs s) (memory s)" { assumption }; simp_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s) n" { assumption }; simp_at a [se, regs_def]; assumption }
  have zz "Z (safe R x0 n) (safe W x0 n) x0 x4 (\v m1. (Q:num -> (num -> num) -> elog -> bool) v m1 t)"
    { have a "lift_z Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
      unfold_at a [lift_z_def, se, regs_def, memory_def]
      have e1 "safe R x0 n = (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      have e2 "safe W x0 n = (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      rewrite [e1, e2]; assumption }
  obtain "?k z1 c1 m1 j nf1 vf1. j <= B x0 /\ took j f R W (Mach x0 x1 x2 q x4 x5 x6) (Mach k z1 c1 (x0 30) m1 nf1 vf1) /\ (Q:num -> (num -> num) -> elog -> bool) (k 0) m1 t /\ abi k x0 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p)"
    { use h2 "R" "W" "x0" "x1" "x2" "x4" "\v m1. (Q:num -> (num -> num) -> elog -> bool) v m1 t" "x5" "x6"; exists "k" "z1" "c1" "h1" "j" "nf1" "vf1"; conjs >> assumption }
  have qq "(Q:num -> (num -> num) -> elog -> bool) (k 0) m1 t" { assumption }
  have ab "abi k x0" { assumption }
  have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p" { assumption }
  have lf "ends (arm f R W) (quiet x0 x4 t) j (\s1 t1. s1 = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ t1 = (t:elog)) (Mach x0 x1 x2 q x4 x5 x6) t"
    { apply lift >> { assumption | { unfold [quiet_def] } } }
  rewrite [se, regs_def, memory_def, pq]
  apply ends_le "j" >> { arith | { apply ends_weak "arm f R W" "quiet x0 x4 t" "quiet x0 x4 t" "\s1 t1. s1 = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ t1 = (t:elog)" >> { assumption | { intro; assumption } | { intro; simp [mpc_def, regs_def, memory_def]; conjs >> { assumption | { intro; apply fr >> assumption } } } | { intro; simp [mpc_def, regs_def, memory_def] } } } }
qed

theorem reaches_counted: !f R W s t. reaches f R W s t ==> ?k. reaches_in f R W s t k
proof
  apply reaches_induct
  { intro; exists "0"; apply reaches_in_rule1 }
  { intro; exists "k + 1"; apply reaches_in_rule2; assumption }
qed

theorem meets_any: !f q n M Z. meets f q n M Z ==> meets2_any (arm f) arm_std n M quiet (lift_z Z) q
proof
  intro; have m "meets f q n M Z" { assumption }; unfold_at m [meets_def]
  unfold [meets2_any_def, arm_std_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s = q" { assumption }; have b "mpc s = x3" { rewrite [se, mpc_def] }; arith }
  have fn "fine x0 x4" { have a "fine (regs s) (memory s)" { assumption }; simp_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s) n" { assumption }; simp_at a [se, regs_def]; assumption }
  have zz "Z (safe R x0 n) (safe W x0 n) x0 x4 (\v m1. (Q:num -> (num -> num) -> elog -> bool) v m1 t)"
    { have a "lift_z Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t (Q:num -> (num -> num) -> elog -> bool)" { assumption }
      unfold_at a [lift_z_def, se, regs_def, memory_def]
      have e1 "safe R x0 n = (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      have e2 "safe W x0 n = (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31))" { unfold [safe_def] }
      rewrite [e1, e2]; assumption }
  obtain "?k z1 c1 m1 nf1 vf1. reaches f R W (Mach x0 x1 x2 q x4 x5 x6) (Mach k z1 c1 (x0 30) m1 nf1 vf1) /\ (Q:num -> (num -> num) -> elog -> bool) (k 0) m1 t /\ abi k x0 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p)"
    { use h2 "R" "W" "x0" "x1" "x2" "x4" "\v m1. (Q:num -> (num -> num) -> elog -> bool) v m1 t" "x5" "x6"; exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs >> assumption }
  have qq "(Q:num -> (num -> num) -> elog -> bool) (k 0) m1 t" { assumption }
  have ab "abi k x0" { assumption }
  have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> m1 p = x4 p" { assumption }
  obtain "?j. reaches_in f R W (Mach x0 x1 x2 q x4 x5 x6) (Mach k z1 c1 (x0 30) m1 nf1 vf1) j" { apply reaches_counted; assumption }
  have lf "ends (arm f R W) (quiet x0 x4 t) j (\s1 t1. s1 = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ t1 = (t:elog)) (Mach x0 x1 x2 q x4 x5 x6) t"
    { apply lift >> { { unfold [took_def]; assumption } | { unfold [quiet_def] } } }
  rewrite [se, regs_def, memory_def, pq]
  exists "j"
  { apply ends_weak "arm f R W" "quiet x0 x4 t" "quiet x0 x4 t" "\s1 t1. s1 = Mach k z1 c1 (x0 30) m1 nf1 vf1 /\ t1 = (t:elog)" >> { assumption | { intro; assumption } | { intro; simp [mpc_def, regs_def, memory_def]; conjs >> { assumption | { intro; apply fr >> assumption } } } | { intro; simp [mpc_def, regs_def, memory_def] } } }
qed

theorem meets2_any_weak: !N C n M M1 (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z Z1 q.
  meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==>
  (!a p. M a p ==> M1 a p) ==> (!U V a h t Q. Z1 U V a h t Q ==> Z U V a h t Q) ==> meets2_any N C n M1 A Z1 q
proof
  intro; have m "meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }
  unfold_at m [meets2_any_def]; unfold [meets2_any_def]; intro
  obtain "?k. ends ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) k (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply h4 >> { assumption | { apply h3; assumption } } }
  exists "k"
  apply ends_weak "N R W" "A (c_args C s) (c_mem C s) t" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { assumption | { intro; assumption } | { intro; conjs >> { assumption | { intro; apply h11 >> { assumption | { intro; apply h13; apply h2; assumption } } } } } }
qed

theorem meets2_in_weak: !N C B n M M1 (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z Z1 q.
  meets2_in (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C B n M A Z q ==>
  (!a p. M a p ==> M1 a p) ==> (!U V a h t Q. Z1 U V a h t Q ==> Z U V a h t Q) ==> meets2_in N C B n M1 A Z1 q
proof
  intro; have m "meets2_in (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }
  unfold_at m [meets2_in_def]; unfold [meets2_in_def]; intro
  have e "ends ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (B (c_args C s) (c_mem C s)) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply h4 >> { assumption | { apply h3; assumption } } }
  apply ends_weak "N R W" "A (c_args C s) (c_mem C s) t" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { assumption | { intro; assumption } | { intro; conjs >> { assumption | { intro; apply h10 >> { assumption | { intro; apply h12; apply h2; assumption } } } } } }
qed

theorem meets2_in_call: !N C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q R W (s:'s) t Q G P.
  meets2_in N C B n M A Z q ==> c_enter C s q ==> c_room C R W s n ==>
  Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
  (!t1. A (c_args C s) (c_mem C s) t t1 ==> G t1) ==>
  (!u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p) ==> P u t1) ==>
  ends (N R W) G (B (c_args C s) (c_mem C s)) P s t
proof
  intro; have m "meets2_in N C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }; unfold_at m [meets2_in_def]
  apply ends_weak "N R W" "A (c_args C s) (c_mem C s) t" "G" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { { intro; apply h5; assumption } | { intro; apply h6 >> assumption } | { apply h7 >> assumption } }
qed

theorem meets2_in_call2: !N C B n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q R W G (P:'s -> 't -> bool) K a b c s t.
  meets2_in N C B n M A Z q ==>
  ends (N R W) G a (\s1 t1. c_enter C s1 q /\ c_room C R W s1 n /\
     Z (\p. R p /\ ~c_own C s1 n p) (\p. W p /\ ~c_own C s1 n p) (c_args C s1) (c_mem C s1) t1 (K s1 t1) /\
     B (c_args C s1) (c_mem C s1) <= c /\
     (!t2. A (c_args C s1) (c_mem C s1) t1 t2 ==> G t2) /\
     (!u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\
        (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p) ==> ends (N R W) G b P u t2)) s t ==>
  ends (N R W) G (a + (c + b)) P s t
proof
  intro; apply ends_seq "N R W" "G" "a" "c + b" "\s1 t1. c_enter C s1 q /\ c_room C R W s1 n /\ Z (\p. R p /\ ~c_own C s1 n p) (\p. W p /\ ~c_own C s1 n p) (c_args C s1) (c_mem C s1) t1 (K s1 t1) /\ B (c_args C s1) (c_mem C s1) <= c /\ (!t2. A (c_args C s1) (c_mem C s1) t1 t2 ==> G t2) /\ (!u t2. c_leave C s1 u /\ K s1 t1 (c_result C u) (c_mem C u) t2 /\ (!p. ~c_own C s1 n p /\ ~M (c_args C s1) p ==> c_mem C u p = c_mem C s1 p) ==> ends (N R W) G b P u t2)" >> { assumption | {
    intro
    apply ends_le "B (c_args C s1) (c_mem C s1) + b" >> { arith | {
      apply ends_seq "N R W" "G" "B (c_args C s1) (c_mem C s1)" "b" "\u t2. ends (N R W) G b P u t2" >> { { intro; assumption } | {
        apply meets2_in_call "N" "C" "B" "n" "M" "A" "Z" "q" "R" "W" "s1" "t1" "K s1 t1" >> { assumption | { intro; apply h9 >> assumption } } } } } } } }
qed

theorem any_meets: !f q n M Z. meets2_any (arm f) arm_std n M quiet (lift_z Z) q ==> meets f q n M Z
proof
  intro; have m "meets2_any (arm f) arm_std n M quiet (lift_z Z) q" { assumption }; unfold_at m [meets2_any_def, arm_std_parts]
  unfold [meets_def]; intro
  have zz "Z (safe R r n) (safe W r n) r h Q" { assumption }
  have sr "safe R r n = (\p. R p /\ ~(r 31 <= p + n /\ p < r 31))" { unfold [safe_def] }
  have sw "safe W r n = (\p. W p /\ ~(r 31 <= p + n /\ p < r 31))" { unfold [safe_def] }
  unfold_at zz [sr, sw]
  obtain "?k. ends (arm f R W) (quiet r h Enil) k (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> memory u p = h p)) (Mach r z c q h nf vf) Enil"
    { have x "?k. ends (arm f R W) (quiet (regs (Mach r z c q h nf vf)) (memory (Mach r z c q h nf vf)) Enil) k (\u t1. (mpc u = regs (Mach r z c q h nf vf) 30 /\ abi (regs u) (regs (Mach r z c q h nf vf))) /\ (\v h1 (t1:elog). Q v h1) (regs u 0) (memory u) t1 /\ (!p. ~(regs (Mach r z c q h nf vf) 31 <= p + n /\ p < regs (Mach r z c q h nf vf) 31) /\ ~M (regs (Mach r z c q h nf vf)) p ==> memory u p = memory (Mach r z c q h nf vf) p)) (Mach r z c q h nf vf) Enil"
        { apply h2 "R" "W" "Mach r z c q h nf vf" "Enil" "\v h1 (t1:elog). Q v h1"; simp [mpc_def, regs_def, memory_def, lift_z_def]; conjs >> assumption }
      simp_at x [regs_def, memory_def]; exists "k"; assumption }
  obtain "?u j. reaches_in f R W (Mach r z c q h nf vf) u j /\ j <= k /\ (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> memory u p = h p)"
    { have er "!f1 R1 W1. (arm f R W:mach -> elog -> mach -> elog -> bool) = arm f1 R1 W1 ==> ?u j. reaches_in f1 R1 W1 (Mach r z c q h nf vf) u j /\ j <= k /\ (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> memory u p = h p)"
        { use ends_reach "arm f R W" "quiet r h Enil" "\u (t1:elog). (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> memory u p = h p)" "k" "Mach r z c q h nf vf" "Enil"; simp_at h8 []; assumption }
      apply er; simp }
  use mach_cases "u"
  have ue "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have ri "reaches_in f R W (Mach r z c q h nf vf) u j" { assumption }
  have pc "x3 = r 30" { have a "mpc u = r 30" { assumption }; unfold_at a [ue, mpc_def]; assumption }
  have rr "reaches f R W (Mach r z c q h nf vf) (Mach x0 x1 x2 x3 x4 x5 x6)" { have a "reaches f R W (Mach r z c q h nf vf) u" { apply reaches_in_plain "f" "R" "W" "Mach r z c q h nf vf" "u" "j"; assumption }; unfold_at a [ue]; assumption }
  unfold_at rr [pc]
  exists "x0" "x1" "x2" "x4" "x5" "x6"
  conjs
  { assumption }
  { have a "Q (regs u 0) (memory u)" { assumption }; unfold_at a [ue, regs_def, memory_def]; assumption }
  { have a "abi (regs u) r" { assumption }; unfold_at a [ue, regs_def]; assumption }
  { intro; have a "!p. ~(r 31 <= p + n /\ p < r 31) /\ ~M r p ==> memory u p = h p" { assumption }; have b "memory u p = h p" { apply a >> assumption }; unfold_at b [ue, memory_def]; assumption }
qed

theorem meets2_any_at: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q R W (s:'s) t Q.
  meets2_any N C n M A Z q ==> c_enter C s q ==> c_room C R W s n ==>
  Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
  ?k. ends (N R W) (A (c_args C s) (c_mem C s) t) k (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t
proof
  intro; have m "meets2_any N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }; unfold_at m [meets2_any_def]
  apply h5 >> assumption
qed

define meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C (n:num)
  (M:(num -> num) -> num -> bool) (A:(num -> num) -> (num -> num) -> 't -> 't -> bool)
  (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> 't -> (num -> (num -> num) -> 't -> bool) -> bool) (q:num) =
  !R W s t Q. c_enter C s q /\ c_room C R W s n /\
    Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
    evs (N R W) (A (c_args C s) (c_mem C s) t)
      (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\
        (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t;

define anyl (a:num -> num) (h:num -> num) (t:'t) (x:'t) = T;

theorem any_meets2: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> meets2 N C n M A Z q
proof
  intro; unfold [meets2_def]; intro
  obtain "?k. ends ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) k (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply meets2_any_at "N" "C" "n" "M" "A" "Z" "q" >> assumption }
  apply ends_evs "N R W" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" "k"; assumption
qed

theorem meets2_at: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q R W (s:'s) t Q.
  meets2 N C n M A Z q ==> c_enter C s q ==> c_room C R W s n ==>
  Z (\p. R p /\ ~c_own C s n p) (\p. W p /\ ~c_own C s n p) (c_args C s) (c_mem C s) t Q ==>
  evs (N R W) (A (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t
proof
  intro; unfold_at h1 [meets2_def]; apply h1 >> assumption
qed

theorem det_any: !N (g:(num -> bool) -> (num -> bool) -> 's -> 's) C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  (!R W. det (N R W) (g R W)) ==> meets2 N C n M A Z q ==> meets2_any N C n M A Z q
proof
  intro; unfold [meets2_any_def]; intro
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply meets2_at "N" "C" "n" "M" "A" "Z" "q" >> assumption }
  apply evs_det "N R W" "g R W" >> { assumption | apply h1 }
qed

theorem meets2_guard: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) A1 Z q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> (!a h t x. A a h t x ==> A1 a h t x) ==> meets2 N C n M A1 Z q
proof
  intro; unfold [meets2_def]; intro
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply meets2_at "N" "C" "n" "M" "A" "Z" "q" >> assumption }
  apply evs_weak "N R W" "A (c_args C s) (c_mem C s) t" "A1 (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)" >> { assumption | { intro; apply h2; assumption } | { intro; conjs >> assumption } }
qed

theorem meets2_anyl: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==> meets2 N C n M anyl Z q
proof
  intro; apply meets2_guard "N" "C" "n" "M" "A" >> { assumption | { intro; unfold [anyl_def] } }
qed

theorem meets2_weak: !N C n M M1 (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z Z1 q.
  meets2 (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==>
  (!a p. M a p ==> M1 a p) ==> (!U V a h t Q. Z1 U V a h t Q ==> Z U V a h t Q) ==> meets2 N C n M1 A Z1 q
proof
  intro; unfold [meets2_def]; intro
  have e "evs ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply meets2_at "N" "C" "n" "M" "A" "Z" "q" >> { assumption | { apply h3; assumption } } }
  apply evs_weak "N R W" "A (c_args C s) (c_mem C s) t" "A (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { assumption | { intro; assumption } | { intro; conjs >> { assumption | { intro; apply h9 >> { assumption | { intro; apply h11; apply h2; assumption } } } } } }
qed

theorem arm_any: !f C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (arm f) C n M A Z q <=> meets2_any (arm f) C n M A Z q
proof
  intro; split
  { intro; apply det_any "arm f" "\R W s. step s f R W" >> { { intro; apply det_arm } | assumption } }
  { intro; apply any_meets2; assumption }
qed
