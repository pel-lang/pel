define kont lo hi (m0:num -> num) (x:elog) (Fq:mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (u:mach) (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  !R W. rwperm R W D E ==> untouched W lo hi ==> fines u ==> (!a. lo <= a /\ a < hi ==> memory u a = m0 a) ==> (?t0. x = elog_of t0) ==>
    evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v)) u x;

theorem kont_here: !lo hi m0 x Fq u K D E. Fq u x K D E ==> kont lo hi m0 x Fq u K D E
proof
  intro; have a "Fq u x K D E" { assumption }; unfold [kont_def]; intro; apply evs_rule1; simp []
  have xe "x = elog_of t0" { assumption }; unfold_at a [xe]
  conjs >> { assumption | { exists "K" "D" "E"; conjs >> { assumption | apply inside_refl | apply keeps_refl } } }
qed

theorem kont_at: !lo hi m0 x Fq u K D E R W t. kont lo hi m0 x Fq u K D E ==> rwperm R W D E ==> untouched W lo hi ==> fines u ==> (!a. lo <= a /\ a < hi ==> memory u a = m0 a) ==> x = elog_of t ==>
  evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v)) u x
proof
  intro; have k "kont lo hi m0 x Fq u K D E" { assumption }; unfold_at k [kont_def]
  apply h7 >> { assumption | { exists "t"; assumption } }
qed

theorem code_tame: !f lo hi m0. code_is f lo hi m0 ==> !p. tame (f p)
proof
  intro; have c "code_is f lo hi m0" { assumption }; have c2 "f = within lo hi (fetch m0)" { unfold_at c [code_is_def]; assumption }; rewrite [c2]
  apply tame_within; apply tame_fetch
qed

theorem kont_tri: !f lo hi m0 x Fq P s K D E. code_is f lo hi m0 ==> tri f P (kont lo hi m0 x Fq) ==> P s K D E ==> kont lo hi m0 x Fq s K D E
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have fw "f = within lo hi (fetch m0)" { unfold_at ci [code_is_def]; assumption }
  have tr "tri f P (kont lo hi m0 x Fq)" { assumption }
  have ps "P s K D E" { assumption }
  unfold [kont_def]; intro
  have pm "rwperm R W D E" { assumption }
  have ut "untouched W lo hi" { assumption }
  have fs "fines s" { assumption }
  have mr "!a. lo <= a /\ a < hi ==> memory s a = m0 a" { assumption }
  have xe "x = elog_of t0" { assumption }
  have ev "evs (arm f R W) (\y. y = x) (\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x"
    { apply tri_at "f" "P" >> assumption }
  obtain "?k. ends (arm f R W) (\y. y = x) k (\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x"
    { apply evs_det "arm f R W" "\s:mach. step s f R W" >> { apply arm_det | assumption } }
  have en "ends (arm f R W) (\y. y = x) k (\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x" { assumption }
  obtain "?u t1 j. reaches_in f R W s u j /\ j <= k /\ (\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) u t1"
    { apply ends_reach "arm f R W" "\y. y = x" "\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" "k" "s" "x" >> { assumption | simp } }
  have pu "(\u y. y = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) u t1" { assumption }
  have pu2 "t1 = x /\ fines u /\ (?K1 D1 E1. kont lo hi m0 x Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" { revert pu; simp [] }
  have fu "fines u" { cases pu2; assumption }
  cases pu2
  have ri "reaches_in f R W s u j" { assumption }
  have ru "reaches f R W s u" { apply reaches_in_plain "f" "R" "W" "s" "u" "j"; assumption }
  have ku "kont lo hi m0 x Fq u K1 D1 E1" { assumption }
  have iu "inside K1 D1 E1 K D E" { assumption }
  have kp "keeps K D s u" { assumption }
  rewrite [xe]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "s" "\y. T" >> { assumption | simp | {
    exists "u"; split
    { unfold_at ru [fw]; assumption }
    { unfold [evg_def]; intro
      have pm1 "rwperm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
      have e2 "evs (tlog R W) (\y. T) (\v y. fines v /\ (?K2 D2 E2. Fq v y K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 u v)) u x" { apply kont_at "lo" "hi" "m0" "x" "Fq" "u" "K1" "D1" "E1" "R" "W" "t0" >> assumption }
      unfold_at e2 [xe]
      apply evs_weak "tlog R W" "\y. T" "\y. T" "\v y. fines v /\ (?K2 D2 E2. Fq v y K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 u v)" >> { assumption | { intro; simp } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "u" >> assumption } } } } } } } } }
qed

theorem tri_meets2t: !f lo hi m0 q n M Z (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool).
  code_is f lo hi m0 ==>
  (!s0 G t. tri f (P s0 G t) (kont lo hi m0 t (Qk s0 G))) ==>
  (!R W s G t. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\
     Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t G ==>
     ?K D E. P s G t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u y K D E. Qk s G u y K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u) y) ==>
  (!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0) ==>
  meets2 tlog (sys_conv lo hi m0) n M anyl Z q
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have tr "!s0 G t. tri f ((P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G t) (kont lo hi m0 t ((Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G))" { assumption }
  have en "!R W s G t. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t G ==> ?K D E. (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u y K D E. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u y K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u) y" { assumption }
  have zl "!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0" { assumption }
  unfold [meets2_def, sys_conv_parts]; intro
  have zq "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en; conjs >> assumption }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
  obtain "?t0. t = elog_of t0" { apply zl "\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "regs s" "memory s" "t" "Q"; assumption }
  have te "t = elog_of t0" { assumption }
  have k "kont lo hi m0 t ((Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q) s K D E"
    { apply kont_tri "f" "lo" "hi" "m0" "t" "Qk s Q" "P s Q t" >> { assumption | apply tr } }
  have e "evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)) s t"
    { apply kont_at "lo" "hi" "m0" "t" "Qk s Q" "s" "K" "D" "E" "R" "W" "t0" >> assumption }
  apply evs_weak "tlog R W" "\y. T" "anyl (regs s) (memory s) t" "\v y. fines v /\ (?K1 D1 E1. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)" >> { assumption | { intro; unfold [anyl_def] } | {
    intro
    have qq "(Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q s' t' K1 D1 E1" { assumption }
    have xx "mpc s' = regs s 30 /\ abi (regs s') (regs s) /\ Q (regs s' 0) (memory s') t'" { apply ex "s" "Q" "s'" "t'" "K1" "D1" "E1"; assumption }
    have kp "keeps K D s s'" { assumption }; unfold_at kp [keeps_def]
    have km "!p. ~D p ==> memory s' p = memory s p" { assumption }
    cases xx; conjs >> { assumption | {
      intro; apply km; intro; have y "(regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { apply dm; assumption }
      cases y { have x "regs s 31 <= p + n /\ p < regs s 31" { split >> assumption }; absurd } { absurd } } } } }
qed

theorem tri_fnt: !f lo hi m0 q n N M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool).
  code_is f lo hi m0 ==>
  (!r z c x U V t G b cs fr. B r x t G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==>
     tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (kont lo hi m0 t (\u y. fpost r (\v h. G v h y) u))) ==>
  (!U V r h t G. Z U V r h t G ==> ?x. holds (stars (L r x) U V) h /\ B r x t G) ==>
  (!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets2 tlog (sys_conv lo hi m0) (n + 8 * N) M anyl Z q
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have t1 "!r z c x U V t G b cs fr. (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) r x t G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==> tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) r x))) U V)) (kont lo hi m0 t (\u y. fpost r (\v h. G v h y) u))" { assumption }
  have t2 "!U V r h t G. Z U V r h t G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) r x t G" { assumption }
  have zl "!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  apply tri_meets2t "f" "lo" "hi" "m0" "q" "n + 8 * N" "M" "Z" "\s0 G t s K D E. ?x U V b cs fr. (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (regs s0) x t G /\ regs s0 31 = b + n + 8 * N /\ MOD (regs s0 31) 16 = 0 /\ regs s0 31 < WORD /\ sq_len cs = n /\ sq_len fr = N /\ cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V) s K D E" "\s0 G u y. fpost (regs s0) (\v h. G v h y) u"
    { assumption }
    { intro1; intro1; intro1; unfold [tri_def]; intro
      apply tri_at "f" "cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V)" "kont lo hi m0 t (\u y. fpost (regs s0) (\v h. G v h y) u)" >> { { apply t1 >> assumption } | assumption } }
    { intro
      have zz "Z (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (regs s) (memory s) t G" { assumption }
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
      obtain "?x. holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31))) (memory s) /\ (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (regs s) x t G" { apply t2 "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "regs s" "memory s" "t" "G"; assumption }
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
    { intro; have y "fpost (regs s) (\v h. G v h y) u K D E" { assumption }; unfold_at y [fpost_def]; conjs >> assumption }
    { assumption }
qed

theorem evs_keeps: !R W Fq K D E s u x. keeps K D s u ==> evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v)) u x ==>
  evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)) u x
proof
  intro
  apply evs_weak "tlog R W" "\y. T" "\y. T" "\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v)" >> { assumption | { intro; simp } | { intro; conjs >> { assumption | { exists "K1" "D1" "E1"; conjs >> { assumption | { apply keeps_trans "K" "D" "K" "D" "s" "u" >> { { intro; assumption } | { intro; assumption } | assumption } } } } } } }
qed

theorem evs_true: !N G (P:'s -> 't -> bool) s t. evs N G P s t ==> evs N (\y. T) P s t
proof
  intro; apply evs_weak "N" "G" "\y. T" "P" "P" >> { { intro; simp } | { intro; assumption } | assumption }
qed

theorem tri_now: !f P Q. (!s K D E. P s K D E ==> Q s K D E) ==> tri f P Q
proof
  intro; apply tri_conseq "f" "P" "P" >> { apply tri_skip | { intro; assumption } | { intro; apply h1; assumption } }
qed

theorem cs_callt: !p1 f lo hi m0 p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> elog -> bool) t Fq.
  f p = Blr x ==> WADD p 4 = p1 ==> meets2 tlog (sys_conv lo hi m0) n M anyl Z qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kont lo hi m0 t1 Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (kont lo hi m0 t Fq)
proof
  intro
  have fp "f p = Blr x" { assumption }
  have e1 "WADD p 4 = p1" { assumption }
  have mt "meets2 tlog (sys_conv lo hi m0) n M anyl Z qc" { assumption }
  have ci "code_is f lo hi m0" { assumption }
  have fw "f = within lo hi (fetch m0)" { unfold_at ci [code_is_def]; assumption }
  have tm "!q. tame (f q)" { apply code_tame "f" "lo" "hi" "m0"; assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { rewrite [e1]; assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h t (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { rewrite [e1]; assumption }
  have kk "!k z1 c1 zs s1 t1. (Post:num -> pieces -> elog -> bool) (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kont lo hi m0 t1 Fq)" { rewrite [e1]; assumption }
  apply tri_now >> { {
  intro
  have pa "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V) s K D E" { assumption }
  unfold [kont_def]; intro
  have pm "rwperm R W D E" { assumption }
  have ut "untouched W lo hi" { assumption }
  have fs "fines s" { assumption }
  have mr "!a. lo <= a /\ a < hi ==> memory s a = m0 a" { assumption }
  have te "t = elog_of t0" { assumption }
  have et "elog_of t0 = t" { rewrite [te] }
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
  have stw "step s (within lo hi (fetch m0)) R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { have a "step s f R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { assumption }; unfold_at a [fw]; assumption }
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
  have zz "Z (\p. R p /\ ~(b + n <= p + n /\ p < b + n)) (\p. W p /\ ~(b + n <= p + n /\ p < b + n)) (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)"
    { rewrite [et]; apply ch >> { assumption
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

  have ru "reaches (within lo hi (fetch m0)) R W s (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)" { apply reaches_in_plain "within lo hi (fetch m0)" "R" "W" "s" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "1"; apply reaches_in_one; assumption }
  rewrite [te]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "s" "\y. T" "\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)" "t0" >> { assumption | simp | {
    exists "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6"; split { assumption } {
    unfold [evg_def]; intro
    have m1 "!a. lo <= a /\ a < hi ==> memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { assumption }
    have ce "c_enter (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) qc"
      { rewrite [sys_conv_parts, regs_def, memory_def]
        split
        { rewrite [mpc_def] }
        { split { apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption } { intro; have a "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) x' = m0 x'" { apply m1; conjs >> assumption }; unfold_at a [memory_def]; assumption } } }
    have run "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (elog_of t0)) (\u t1. c_leave (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!q. ~c_own (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem (sys_conv lo hi m0) u q = c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply meets2_at "tlog" "sys_conv lo hi m0" "n" "M" "anyl" "Z" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "elog_of t0" "\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1" >> { assumption
        | apply ce
        | { rewrite [sys_conv_parts, regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs
            { rewrite [rb]; assumption }
            { arith }
            { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } } { assumption } }
        | { rewrite [sys_conv_parts, regs_def, memory_def, r31]; apply zz } } }
    unfold_at run [sys_conv_parts, regs_def, memory_def, mpc_def, r31, anyl_def]
    have run1 "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u t1. (mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)" { assumption }
    have rinv "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_inv "R" "W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)" "\u t1. (mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)" "x4" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t0" >> { assumption | { intro; rewrite [memory_def] } } }
    have rt "evs (tlog R W) (\y. T) (\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_true "tlog R W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)"; assumption }
    have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
    apply evs_seq "tlog R W" "\y. T" "\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)" >> { assumption | {
      intro
      have mpu "mpc s1 = UPDATE r 30 (WADD p 4) 30" { assumption }
      have mp2 "mpc s1 = WADD p 4" { rewrite [mpu]; simp [UPDATE_def] }
      have ab "abi (regs s1) (UPDATE r 30 (WADD p 4))" { assumption }
      have un "!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory s1 q = x4 q" { assumption }
      have fu "fines s1" { assumption }
      have mw2 "!q. ~W q ==> memory s1 q = x4 q" { assumption }
      have t2e "t1 = elog_of t2" { assumption }
      have pz "Post (regs s1 0) zs t1" { assumption }
      have szs "stars zs U V (feet_d ys) (feet_e ys) (memory s1)" { assumption }
      have ky "kregs (UPDATE r 30 (WADD p 4)) (regs s1) = regs s1" { apply kregs_abi; assumption }
      have out "!q. ~D q ==> memory s1 q = x4 q"
        { intro; apply un
          { intro; have y "D q" { rewrite [ed, cup_at, d1, rng_at]; left; arith }; absurd }
          { intro; have y "D q" { rewrite [ed, cup_at, ed2, cup_at, fdy]; right; left; apply mw; assumption }; absurd } }
      have cs "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V) s1 K D E"
        { unfold [cst_def]; rewrite [ky]; conjs
            { assumption } { assumption } { simp } { simp } { simp }
            { rewrite [stars_cons, one_mu]; unfold [star_def]; exists "D1" "E1" "D2" "E2"
              conjs
              { assumption } { assumption } { assumption }
              { unfold [rep_mut_def, reads_def]; conjs
                { assumption } { assumption } { simp [] } { assumption }
                { intro; split { have y "U (b + i) /\ memory s (b + i) = sq_at s0 i" { apply ub; assumption }; cases y; assumption } { rewrite [sq_at_of_if]; { have il "i < n" { assumption }; simp [il] } } }
                { assumption } }
              { rewrite [stars_pcat]; unfold [star_def]; exists "D1'" "E1'" "D2'" "E2'"
                conjs
                { assumption } { assumption } { assumption }
                { rewrite [fdy, fey]; assumption }
                { apply frame_mem_only "stars ws U V" "D2'" "E2'" "x4" "memory s1" >> { apply stars_onlyin | { unfold_at sws [hx]; assumption } | {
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
                      { use spe2 "p'"; have z "D1' p' /\ E2' p'" { split >> assumption }; absurd } } } } } } } }
      have kt "kont lo hi m0 t1 Fq s1 K D E"
        { apply kont_tri "f" "lo" "hi" "m0" "t1" "Fq" "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V)" >> { assumption | { apply kk >> { assumption | { unfold [evlog_def]; exists "t2"; assumption } | simp [] } } } }
      have mr1 "!a. lo <= a /\ a < hi ==> memory s1 a = m0 a"
        { intro
          have nw "~W a" { apply uu; assumption }
          have a1 "memory s1 a = x4 a" { apply mw2; assumption }
          have a2 "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { apply m1; assumption }
          unfold_at a2 [memory_def]; rewrite [a1]; assumption }
      have ev2 "evs (tlog R W) (\y. T) (\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s1 v)) s1 t1"
        { apply kont_at "lo" "hi" "m0" "t1" "Fq" "s1" "K" "D" "E" "R" "W" "t2" >> assumption }
      have kp "keeps K D s s1" { rewrite [ek]; apply keeps_all; rewrite [hx]; assumption }
      apply evs_keeps "R" "W" "Fq" "K" "D" "E" "s" "s1" "t1" >> assumption } } } } } } }
qed

theorem cs_callpt: !ys ws (Post:num -> pieces -> elog -> bool) qc n M Z p1 x xs f lo hi m0 p r z c b s0 U V t Fq.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets2 tlog (sys_conv lo hi m0) n M anyl Z qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kont lo hi m0 t1 Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) (kont lo hi m0 t Fq)
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_callt "p1" "f" "lo" "hi" "m0" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Post" "t" "Fq" >> assumption
qed

theorem meets2_eqn: !N C a b M (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) Z q. meets2 N C a M A Z q ==> a = b ==> meets2 N C b M A Z q
proof intro; have e "a = b" { assumption }; have m "meets2 N C a M A Z q" { assumption }; unfold_at m [e]; assumption qed

theorem kont_ret: !lo hi m0 x r G u K D E. fpost r (\v h. G v h x) u K D E ==> kont lo hi m0 x (\u y. fpost r (\v h. G v h y) u) u K D E
proof intro; apply kont_here; simp []; assumption qed

theorem liftq_use: !Z U V r h t Q. evlog t ==> Z U V r h (\v h1. Q v h1 t) ==> liftq Z U V r h t Q
proof intro; have l "evlog t" { assumption }; unfold_at l [evlog_def]; unfold [liftq_def]; split >> { { exists "t0"; assumption } | assumption } qed

theorem eapp_back: !a b c. eapp a (eapp b c) = eapp (eapp a b) c
proof intro; rewrite [eapp_assoc] qed

theorem and_iff_r: !a b c. (a ==> (b <=> c)) ==> ((a /\ b) <=> (a /\ c))
proof intro; cases "a" { have x "b <=> c" { apply h1; assumption }; simp [x] } { simp [h2] } qed

theorem kont_nil: !lo hi m0 x r G u K D E. fpost r (\v h. G v h (eapp Enil x)) u K D E ==> kont lo hi m0 x (\u y. fpost r (\v h. G v h y) u) u K D E
proof intro; apply kont_ret; have a "fpost r (\v h. G v h (eapp Enil x)) u K D E" { assumption }; unfold_at a [eapp_def]; assumption qed

theorem ro_nil: reads_only Enil
proof simp [reads_only_def] qed

theorem ecount_nil: ecount Enil = 0
proof rewrite [ecount_def] qed

theorem elen_nil: elen Enil = 0
proof rewrite [elen_def] qed

theorem eapp_nl: !x. eapp Enil x = x
proof intro; rewrite [eapp_def] qed

theorem evs_read: !R W G P k z c p h t nf vf.
  svc h p /\ k 8 = 63 /\ k 0 = 0 /\ G (elog_of t) /\
  (!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==>
     evs (tlog R W) G P (Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf) (elog_of (Got n b t))) /\
  (!v. WORD <= v + 4095 /\ v < WORD ==> evs (tlog R W) G P (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)) ==>
  evs (tlog R W) G P (Mach k z c p h nf vf) (elog_of t)
proof
  intro
  have rd "!n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) ==> evs (tlog R W) G (P:mach -> elog -> bool) (Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf) (elog_of (Got n b t))" { assumption }
  have er "!v. WORD <= v + 4095 /\ v < WORD ==> evs (tlog R W) G (P:mach -> elog -> bool) (Mach (UPDATE k 0 v) z c (p + 4) h nf vf) (elog_of t)" { assumption }
  have k8 "k 8 = 63" { assumption }
  apply evs_rule2
  { assumption }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + 0 then (\i. 0) (DIFF x (k 1)) else h x) nf vf" "elog_of (Got 0 (\i. 0) t)"
    apply tlog_tnext; rewrite [tnext_def]; right; left
    conjs >> { assumption | { exists "0" "\i:num. 0"; conjs >> { arith | simp } } } }
  { intro
    have tn "tlog R W (Mach k z c p h nf vf) (elog_of t) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c p h nf vf) R W t s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c p h nf vf) R W t s1 u1" { assumption }
    have dj "(~svc h p /\ s1 = go (fetch h p) R W k z c p h nf vf /\ u1 = t) \/ (svc h p /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t)) \/ (svc h p /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (p + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t)) \/ (svc h p /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf /\ u1 = t)) \/ (svc h p /\ k 8 = 93 /\ ~closed t /\ s1 = Mach k z c p h nf vf /\ u1 = Exit (k 0) t) \/ (svc h p /\ sysrun (k 8) k h R W z c p nf vf t s1 u1)" { unfold_at tx [tnext_def]; assumption }
    cases dj
    { have no "~svc h p" { assumption }; absurd }
    { have se "s1 = Mach (UPDATE k 0 n) z c (p + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf" { assumption }
      have ue "u1 = Got n b t" { assumption }
      rewrite [se, te, ue]; apply rd; conjs >> assumption }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have se "s1 = Mach (UPDATE k 0 v) z c (p + 4) h nf vf" { assumption }
      have ue "u1 = t" { assumption }
      rewrite [se, te, ue]; apply er >> assumption }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have so "sysrun (k 8) k h R W z c p nf vf t s1 u1" { assumption }; have no "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)" { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "p" "nf" "vf" "t" "s1" "u1"; assumption }; cases no; { absurd | { have a "k 8 = 63 /\ k 0 = 0" { split >> { assumption | arith } }; absurd } | { have a "k 8 = 64 /\ k 0 = 1" { split >> { assumption | arith } }; absurd } } } }
qed

theorem read_piece: !n (b:num -> num) t. elog_of (Got n b t) = eapp (Ev 0 n b Enil) (elog_of t) /\ reads_only (Ev 0 n b Enil) /\ ecount (Ev 0 n b Enil) = 1 /\ elen (Ev 0 n b Enil) = n
proof
  intro
  conjs
  { rewrite [elog_of_def, eapp_def] }
  { simp [reads_only_def] }
  { rewrite [ecount_one] }
  { rewrite [elen_one] }
qed

define kontx lo hi (m0:num -> num) (x:elog) (X:elog -> bool) (Fq:mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (u:mach) (K:num -> bool) (D:num -> bool) (E:num -> bool) =
  !R W. rwperm R W D E ==> untouched W lo hi ==> fines u ==> (!a. lo <= a /\ a < hi ==> memory u a = m0 a) ==> (?t0. x = elog_of t0) ==>
    evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v))) u x;

theorem kontx_here: !lo hi m0 x Fq u K D E X. Fq u x K D E ==> kontx lo hi m0 x X Fq u K D E
proof
  intro; have a "Fq u x K D E" { assumption }; unfold [kontx_def]; intro; apply evs_rule1; right
  have xe "x = elog_of t0" { assumption }; unfold_at a [xe]
  conjs >> { assumption | { exists "K" "D" "E"; conjs >> { assumption | apply inside_refl | apply keeps_refl } } }
qed

theorem kontx_exit: !lo hi m0 x Fq u K D E X. X x ==> kontx lo hi m0 x X Fq u K D E
proof
  intro; unfold [kontx_def]; intro; apply evs_rule1; left; assumption
qed

theorem kontx_at: !lo hi m0 x Fq u K D E R W t X. kontx lo hi m0 x X Fq u K D E ==> rwperm R W D E ==> untouched W lo hi ==> fines u ==> (!a. lo <= a /\ a < hi ==> memory u a = m0 a) ==> x = elog_of t ==>
  evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v))) u x
proof
  intro; have k "kontx lo hi m0 x X Fq u K D E" { assumption }; unfold_at k [kontx_def]
  apply h7 >> { assumption | { exists "t"; assumption } }
qed

theorem kont_x: !lo hi m0 x Fq u K D E X. kont lo hi m0 x Fq u K D E ==> kontx lo hi m0 x X Fq u K D E
proof
  intro; have k "kont lo hi m0 x Fq u K D E" { assumption }; unfold_at k [kont_def]; unfold [kontx_def]; intro
  apply evs_evx; apply h2 >> { assumption | { exists "t0"; assumption } }
qed

theorem kontx_tri: !f lo hi m0 x Fq P s K D E X. code_is f lo hi m0 ==> tri f P (kontx lo hi m0 x X Fq) ==> P s K D E ==> kontx lo hi m0 x X Fq s K D E
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have fw "f = within lo hi (fetch m0)" { unfold_at ci [code_is_def]; assumption }
  have tr "tri f P (kontx lo hi m0 x X Fq)" { assumption }
  have ps "P s K D E" { assumption }
  unfold [kontx_def]; intro
  have pm "rwperm R W D E" { assumption }
  have ut "untouched W lo hi" { assumption }
  have fs "fines s" { assumption }
  have mr "!a. lo <= a /\ a < hi ==> memory s a = m0 a" { assumption }
  have xe "x = elog_of t0" { assumption }
  have ev "evs (arm f R W) (\y. y = x) (\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x"
    { apply tri_at "f" "P" >> assumption }
  obtain "?k. ends (arm f R W) (\y. y = x) k (\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x"
    { apply evs_det "arm f R W" "\s:mach. step s f R W" >> { apply arm_det | assumption } }
  have en "ends (arm f R W) (\y. y = x) k (\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) s x" { assumption }
  obtain "?u t1 j. reaches_in f R W s u j /\ j <= k /\ (\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) u t1"
    { apply ends_reach "arm f R W" "\y. y = x" "\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" "k" "s" "x" >> { assumption | simp } }
  have pu "(\u y. y = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)) u t1" { assumption }
  have pu2 "t1 = x /\ fines u /\ (?K1 D1 E1. kontx lo hi m0 x X Fq u K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s u)" { revert pu; simp [] }
  have fu "fines u" { cases pu2; assumption }
  cases pu2
  have ri "reaches_in f R W s u j" { assumption }
  have ru "reaches f R W s u" { apply reaches_in_plain "f" "R" "W" "s" "u" "j"; assumption }
  have ku "kontx lo hi m0 x X Fq u K1 D1 E1" { assumption }
  have iu "inside K1 D1 E1 K D E" { assumption }
  have kp "keeps K D s u" { assumption }
  rewrite [xe]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "s" "\y. T" >> { assumption | simp | {
    exists "u"; split
    { unfold_at ru [fw]; assumption }
    { unfold [evg_def]; intro
      have pm1 "rwperm R W D1 E1" { apply perm_inside "R" "W" "D" "E" "K1" "D1" "E1" "K" >> assumption }
      have e2 "evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K2 D2 E2. Fq v y K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 u v))) u x" { apply kontx_at "lo" "hi" "m0" "x" "Fq" "u" "K1" "D1" "E1" "R" "W" "t0" >> assumption }
      unfold_at e2 [xe]
      apply evs_weakx "tlog R W" "\y. T" "\y. T" "X" "\v y. fines v /\ (?K2 D2 E2. Fq v y K2 D2 E2 /\ inside K2 D2 E2 K1 D1 E1 /\ keeps K1 D1 u v)" "\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)" >> { assumption | { intro; simp } | {
        intro
        conjs >> { assumption | { exists "K2" "D2" "E2"; conjs >> { assumption
          | { apply inside_trans "K2" "D2" "E2" "K1" "D1" "E1" >> assumption }
          | { have i2 "inside K1 D1 E1 K D E" { assumption }; unfold_at i2 [inside_def]
              apply keeps_trans "K1" "D1" "K" "D" "s" "u" >> assumption } } } } } } } } }
qed

theorem tri_meets2tx: !f lo hi m0 q n M Z (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) X.
  code_is f lo hi m0 ==>
  (!s0 G t. tri f (P s0 G t) (kontx lo hi m0 t (X (regs s0) (memory s0) t) (Qk s0 G))) ==>
  (!R W s G t. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\
     Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t G ==>
     ?K D E. P s G t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)) ==>
  (!s G u y K D E. Qk s G u y K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u) y) ==>
  (!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0) ==>
  meets2x tlog (sys_conv lo hi m0) n M anyl Z X q
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have tr "!s0 G t. tri f ((P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G t) (kontx lo hi m0 t (X (regs s0) (memory s0) t) ((Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s0 G))" { assumption }
  have en "!R W s G t. mpc s = q /\ fine (regs s) (memory s) /\ stack R W (regs s) n /\ Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t G ==> ?K D E. (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)" { assumption }
  have ex "!s G u y K D E. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s G u y K D E ==> mpc u = regs s 30 /\ abi (regs u) (regs s) /\ G (regs u 0) (memory u) y" { assumption }
  have zl "!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0" { assumption }
  unfold [meets2x_def, sys_conv_parts]; intro
  have zq "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  obtain "?K D E. (P:mach -> (num -> (num -> num) -> elog -> bool) -> elog -> mach -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q t s K D E /\ rwperm R W D E /\ (!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p)"
    { apply en; conjs >> assumption }
  have dm "!p. D p ==> (regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { assumption }
  have fs "fines s" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have a "fine (regs s) (memory s)" { assumption }; unfold_at a [se, regs_def, memory_def]; rewrite [se, fines_def]; assumption }
  obtain "?t0. t = elog_of t0" { apply zl "\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)" "regs s" "memory s" "t" "Q"; assumption }
  have te "t = elog_of t0" { assumption }
  have k "kontx lo hi m0 t (X (regs s) (memory s) t) ((Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q) s K D E"
    { apply kontx_tri "f" "lo" "hi" "m0" "t" "Qk s Q" "P s Q t" >> { assumption | apply tr } }
  have e "evs (tlog R W) (\y. T) (\v y. X (regs s) (memory s) t y \/ (fines v /\ (?K1 D1 E1. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v))) s t"
    { apply kontx_at "lo" "hi" "m0" "t" "Qk s Q" "s" "K" "D" "E" "R" "W" "t0" >> assumption }
  apply evs_weakx "tlog R W" "\y. T" "anyl (regs s) (memory s) t" "X (regs s) (memory s) t" "\v y. fines v /\ (?K1 D1 E1. (Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)" "\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~M (regs s) p ==> memory u p = memory s p)" >> { assumption | { intro; unfold [anyl_def] } | {
    intro
    have qq "(Qk:mach -> (num -> (num -> num) -> elog -> bool) -> mach -> elog -> (num -> bool) -> (num -> bool) -> (num -> bool) -> bool) s Q s' t' K1 D1 E1" { assumption }
    have xx "mpc s' = regs s 30 /\ abi (regs s') (regs s) /\ Q (regs s' 0) (memory s') t'" { apply ex "s" "Q" "s'" "t'" "K1" "D1" "E1"; assumption }
    have kp "keeps K D s s'" { assumption }; unfold_at kp [keeps_def]
    have km "!p. ~D p ==> memory s' p = memory s p" { assumption }
    cases xx; conjs >> { assumption | {
      intro; apply km; intro; have y "(regs s 31 <= p + n /\ p < regs s 31) \/ M (regs s) p" { apply dm; assumption }
      cases y { have x "regs s 31 <= p + n /\ p < regs s 31" { split >> assumption }; absurd } { absurd } } } } }
qed

theorem tri_fntx: !f lo hi m0 q n N M Z (L:(num -> num) -> 'a -> pieces) (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) X.
  code_is f lo hi m0 ==>
  (!r z c x U V t G b cs fr h. B r x t G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==>
     tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) (L r x))) U V)) (kontx lo hi m0 t (X r h t) (\u y. fpost r (\v h. G v h y) u))) ==>
  (!U V r h t G. Z U V r h t G ==> ?x. holds (stars (L r x) U V) h /\ B r x t G) ==>
  (!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0) ==>
  (!r x p. feet_d (L r x) p ==> M r p) ==>
  meets2x tlog (sys_conv lo hi m0) (n + 8 * N) M anyl Z X q
proof
  intro
  have ci "code_is f lo hi m0" { assumption }
  have t1 "!r z c x U V t G b cs fr h. (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) r x t G ==> r 31 = b + n + 8 * N ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = N ==> tri f (cst q r z c (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) r x))) U V)) (kontx lo hi m0 t (X r h t) (\u y. fpost r (\v h. G v h y) u))" { assumption }
  have t2 "!U V r h t G. Z U V r h t G ==> ?x. holds (stars ((L:(num -> num) -> 'a -> pieces) r x) U V) h /\ (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) r x t G" { assumption }
  have zl "!U V r h t G. Z U V r h t G ==> ?t0. t = elog_of t0" { assumption }
  have t3 "!r x p. feet_d ((L:(num -> num) -> 'a -> pieces) r x) p ==> M r p" { assumption }
  apply tri_meets2tx "f" "lo" "hi" "m0" "q" "n + 8 * N" "M" "Z" "\s0 G t s K D E. ?x U V b cs fr. (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (regs s0) x t G /\ regs s0 31 = b + n + 8 * N /\ MOD (regs s0 31) 16 = 0 /\ regs s0 31 < WORD /\ sq_len cs = n /\ sq_len fr = N /\ cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V) s K D E" "\s0 G u y. fpost (regs s0) (\v h. G v h y) u" "X"
    { assumption }
    { intro1; intro1; intro1; unfold [tri_def]; intro
      apply tri_at "f" "cst q (regs s0) (zf s0) (cf s0) (stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) N fr) ((L:(num -> num) -> 'a -> pieces) (regs s0) x))) U V)" "kontx lo hi m0 t (X (regs s0) (memory s0) t) (\u y. fpost (regs s0) (\v h. G v h y) u)" >> { { apply t1 >> assumption } | assumption } }
    { intro
      have zz "Z (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (regs s) (memory s) t G" { assumption }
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
      obtain "?x. holds (stars ((L:(num -> num) -> 'a -> pieces) (regs s) x) (\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31))) (memory s) /\ (B:(num -> num) -> 'a -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) (regs s) x t G" { apply t2 "\p. R p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + (n + 8 * N) /\ p < regs s 31)" "regs s" "memory s" "t" "G"; assumption }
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
    { intro; have y "fpost (regs s) (\v h. G v h y) u K D E" { assumption }; unfold_at y [fpost_def]; conjs >> assumption }
    { assumption }
qed

theorem evs_keepsx: !R W Fq K D E s u x X. keeps K D s u ==> evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v))) u x ==>
  evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v))) u x
proof
  intro
  apply evs_weakx "tlog R W" "\y. T" "\y. T" "X" "\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D u v)" "\v y. fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v)" >> { assumption | { intro; simp } | { intro; conjs >> { assumption | { exists "K1" "D1" "E1"; conjs >> { assumption | { apply keeps_trans "K" "D" "K" "D" "s" "u" >> { { intro; assumption } | { intro; assumption } | assumption } } } } } } }
qed

theorem cs_calltx: !p1 f lo hi m0 p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> elog -> bool) t Fq X.
  f p = Blr x ==> WADD p 4 = p1 ==> meets2 tlog (sys_conv lo hi m0) n M anyl Z qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (kontx lo hi m0 t X Fq)
proof
  intro
  have fp "f p = Blr x" { assumption }
  have e1 "WADD p 4 = p1" { assumption }
  have mt "meets2 tlog (sys_conv lo hi m0) n M anyl Z qc" { assumption }
  have ci "code_is f lo hi m0" { assumption }
  have fw "f = within lo hi (fetch m0)" { unfold_at ci [code_is_def]; assumption }
  have tm "!q. tame (f q)" { apply code_tame "f" "lo" "hi" "m0"; assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { rewrite [e1]; assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h t (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { rewrite [e1]; assumption }
  have kk "!k z1 c1 zs s1 t1. (Post:num -> pieces -> elog -> bool) (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)" { rewrite [e1]; assumption }
  apply tri_now >> { {
  intro
  have pa "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V) s K D E" { assumption }
  unfold [kontx_def]; intro
  have pm "rwperm R W D E" { assumption }
  have ut "untouched W lo hi" { assumption }
  have fs "fines s" { assumption }
  have mr "!a. lo <= a /\ a < hi ==> memory s a = m0 a" { assumption }
  have te "t = elog_of t0" { assumption }
  have et "elog_of t0 = t" { rewrite [te] }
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
  have stw "step s (within lo hi (fetch m0)) R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { have a "step s f R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { assumption }; unfold_at a [fw]; assumption }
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
  have zz "Z (\p. R p /\ ~(b + n <= p + n /\ p < b + n)) (\p. W p /\ ~(b + n <= p + n /\ p < b + n)) (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)"
    { rewrite [et]; apply ch >> { assumption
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

  have ru "reaches (within lo hi (fetch m0)) R W s (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)" { apply reaches_in_plain "within lo hi (fetch m0)" "R" "W" "s" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "1"; apply reaches_in_one; assumption }
  rewrite [te]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "s" "\y. T" "\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v))" "t0" >> { assumption | simp | {
    exists "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6"; split { assumption } {
    unfold [evg_def]; intro
    have m1 "!a. lo <= a /\ a < hi ==> memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { assumption }
    have ce "c_enter (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) qc"
      { rewrite [sys_conv_parts, regs_def, memory_def]
        split
        { rewrite [mpc_def] }
        { split { apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption } { intro; have a "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) x' = m0 x'" { apply m1; conjs >> assumption }; unfold_at a [memory_def]; assumption } } }
    have run "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (elog_of t0)) (\u t1. c_leave (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!q. ~c_own (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem (sys_conv lo hi m0) u q = c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply meets2_at "tlog" "sys_conv lo hi m0" "n" "M" "anyl" "Z" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "elog_of t0" "\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1" >> { assumption
        | apply ce
        | { rewrite [sys_conv_parts, regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs
            { rewrite [rb]; assumption }
            { arith }
            { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } } { assumption } }
        | { rewrite [sys_conv_parts, regs_def, memory_def, r31]; apply zz } } }
    unfold_at run [sys_conv_parts, regs_def, memory_def, mpc_def, r31, anyl_def]
    have run1 "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u t1. (mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)" { assumption }
    have rinv "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_inv "R" "W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)" "\u t1. (mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)" "x4" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t0" >> { assumption | { intro; rewrite [memory_def] } } }
    have rt "evs (tlog R W) (\y. T) (\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_true "tlog R W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)"; assumption }
    have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
    apply evs_seq "tlog R W" "\y. T" "\u x. (((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q)) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)" >> { assumption | {
      intro
      have mpu "mpc s1 = UPDATE r 30 (WADD p 4) 30" { assumption }
      have mp2 "mpc s1 = WADD p 4" { rewrite [mpu]; simp [UPDATE_def] }
      have ab "abi (regs s1) (UPDATE r 30 (WADD p 4))" { assumption }
      have un "!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory s1 q = x4 q" { assumption }
      have fu "fines s1" { assumption }
      have mw2 "!q. ~W q ==> memory s1 q = x4 q" { assumption }
      have t2e "t1 = elog_of t2" { assumption }
      have pz "Post (regs s1 0) zs t1" { assumption }
      have szs "stars zs U V (feet_d ys) (feet_e ys) (memory s1)" { assumption }
      have ky "kregs (UPDATE r 30 (WADD p 4)) (regs s1) = regs s1" { apply kregs_abi; assumption }
      have out "!q. ~D q ==> memory s1 q = x4 q"
        { intro; apply un
          { intro; have y "D q" { rewrite [ed, cup_at, d1, rng_at]; left; arith }; absurd }
          { intro; have y "D q" { rewrite [ed, cup_at, ed2, cup_at, fdy]; right; left; apply mw; assumption }; absurd } }
      have cs "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V) s1 K D E"
        { unfold [cst_def]; rewrite [ky]; conjs
            { assumption } { assumption } { simp } { simp } { simp }
            { rewrite [stars_cons, one_mu]; unfold [star_def]; exists "D1" "E1" "D2" "E2"
              conjs
              { assumption } { assumption } { assumption }
              { unfold [rep_mut_def, reads_def]; conjs
                { assumption } { assumption } { simp [] } { assumption }
                { intro; split { have y "U (b + i) /\ memory s (b + i) = sq_at s0 i" { apply ub; assumption }; cases y; assumption } { rewrite [sq_at_of_if]; { have il "i < n" { assumption }; simp [il] } } }
                { assumption } }
              { rewrite [stars_pcat]; unfold [star_def]; exists "D1'" "E1'" "D2'" "E2'"
                conjs
                { assumption } { assumption } { assumption }
                { rewrite [fdy, fey]; assumption }
                { apply frame_mem_only "stars ws U V" "D2'" "E2'" "x4" "memory s1" >> { apply stars_onlyin | { unfold_at sws [hx]; assumption } | {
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
                      { use spe2 "p'"; have z "D1' p' /\ E2' p'" { split >> assumption }; absurd } } } } } } } }
      have kt "kontx lo hi m0 t1 X Fq s1 K D E"
        { apply kontx_tri "f" "lo" "hi" "m0" "t1" "Fq" "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V)" >> { assumption | { apply kk >> { assumption | { unfold [evlog_def]; exists "t2"; assumption } | simp [] } } } }
      have mr1 "!a. lo <= a /\ a < hi ==> memory s1 a = m0 a"
        { intro
          have nw "~W a" { apply uu; assumption }
          have a1 "memory s1 a = x4 a" { apply mw2; assumption }
          have a2 "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { apply m1; assumption }
          unfold_at a2 [memory_def]; rewrite [a1]; assumption }
      have ev2 "evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s1 v))) s1 t1"
        { apply kontx_at "lo" "hi" "m0" "t1" "Fq" "s1" "K" "D" "E" "R" "W" "t2" >> assumption }
      have kp "keeps K D s s1" { rewrite [ek]; apply keeps_all; rewrite [hx]; assumption }
      apply evs_keepsx "R" "W" "Fq" "K" "D" "E" "s" "s1" "t1" >> assumption } } } } } } }
qed

theorem cs_callptx: !ys ws (Post:num -> pieces -> elog -> bool) qc n M Z p1 x xs f lo hi m0 p r z c b s0 U V t Fq X.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets2 tlog (sys_conv lo hi m0) n M anyl Z qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) (kontx lo hi m0 t X Fq)
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_calltx "p1" "f" "lo" "hi" "m0" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Post" "t" "Fq" "X" >> assumption
qed

theorem kontx_ret: !lo hi m0 x r G u K D E X. fpost r (\v h. G v h x) u K D E ==> kontx lo hi m0 x X (\u y. fpost r (\v h. G v h y) u) u K D E
proof intro; apply kontx_here; simp []; assumption qed

theorem kontx_nil: !lo hi m0 x r G u K D E X. fpost r (\v h. G v h (eapp Enil x)) u K D E ==> kontx lo hi m0 x X (\u y. fpost r (\v h. G v h y) u) u K D E
proof intro; apply kontx_ret; have a "fpost r (\v h. G v h (eapp Enil x)) u K D E" { assumption }; unfold_at a [eapp_def]; assumption qed

theorem cs_calltxx: !p1 f lo hi m0 p x qc n M Z r z c b s0 ys ws U V (Post:num -> pieces -> elog -> bool) t Fq X XK.
  f p = Blr x ==> WADD p 4 = p1 ==> meets2x tlog (sys_conv lo hi m0) n M anyl Z XK qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h y. XK (UPDATE r 30 p1) h t y ==> X y) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V)) (kontx lo hi m0 t X Fq)
proof
  intro
  have fp "f p = Blr x" { assumption }
  have e1 "WADD p 4 = p1" { assumption }
  have mt "meets2x tlog (sys_conv lo hi m0) n M anyl Z XK qc" { assumption }
  have ci "code_is f lo hi m0" { assumption }
  have fw "f = within lo hi (fetch m0)" { unfold_at ci [code_is_def]; assumption }
  have tm "!q. tame (f q)" { apply code_tame "f" "lo" "hi" "m0"; assumption }
  have rx "r x = qc" { assumption }
  have al "MOD (r 31) 16 = 0" { assumption }
  have rb "b + n = r 31" { assumption }
  have mw "!q. M (UPDATE r 30 (WADD p 4)) q ==> feet_d ys q" { rewrite [e1]; assumption }
  have xk "!h y. XK (UPDATE r 30 (WADD p 4)) h t y ==> X y" { rewrite [e1]; assumption }
  have ch "!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==> Z U1 V1 (UPDATE r 30 (WADD p 4)) h t (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)" { rewrite [e1]; assumption }
  have kk "!k z1 c1 zs s1 t1. (Post:num -> pieces -> elog -> bool) (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)" { rewrite [e1]; assumption }
  apply tri_now >> { {
  intro
  have pa "cst p r z c (stars (Pcons (Mu b n s0) (pcat ys ws)) U V) s K D E" { assumption }
  unfold [kontx_def]; intro
  have pm "rwperm R W D E" { assumption }
  have ut "untouched W lo hi" { assumption }
  have fs "fines s" { assumption }
  have mr "!a. lo <= a /\ a < hi ==> memory s a = m0 a" { assumption }
  have te "t = elog_of t0" { assumption }
  have et "elog_of t0 = t" { rewrite [te] }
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
  have stw "step s (within lo hi (fetch m0)) R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { have a "step s f R W = Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" { assumption }; unfold_at a [fw]; assumption }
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
  have zz "Z (\p. R p /\ ~(b + n <= p + n /\ p < b + n)) (\p. W p /\ ~(b + n <= p + n /\ p < b + n)) (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)"
    { rewrite [et]; apply ch >> { assumption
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

  have ru "reaches (within lo hi (fetch m0)) R W s (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)" { apply reaches_in_plain "within lo hi (fetch m0)" "R" "W" "s" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "1"; apply reaches_in_one; assumption }
  rewrite [te]
  apply seg_go2 "R" "W" "lo" "hi" "m0" "s" "\y. T" "\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s v))" "t0" >> { assumption | simp | {
    exists "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6"; split { assumption } {
    unfold [evg_def]; intro
    have m1 "!a. lo <= a /\ a < hi ==> memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { assumption }
    have ce "c_enter (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) qc"
      { rewrite [sys_conv_parts, regs_def, memory_def]
        split
        { rewrite [mpc_def] }
        { split { apply fines_fine "UPDATE r 30 (WADD p 4)" "x1" "x2" "qc" "x4" "x5" "x6"; assumption } { intro; have a "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) x' = m0 x'" { apply m1; conjs >> assumption }; unfold_at a [memory_def]; assumption } } }
    have run "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (elog_of t0)) (\u t1. XK (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) (elog_of t0) t1 \/ (c_leave (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) u /\ (\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!q. ~c_own (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) n q /\ ~M (c_args (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6)) q ==> c_mem (sys_conv lo hi m0) u q = c_mem (sys_conv lo hi m0) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) q))) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply meets2x_at "tlog" "sys_conv lo hi m0" "n" "M" "anyl" "Z" "XK" "qc" "R" "W" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "elog_of t0" "\v h1 t1. ?zs. (Post:num -> pieces -> elog -> bool) v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1" >> { assumption
        | apply ce
        | { rewrite [sys_conv_parts, regs_def]; split { unfold [stack_def]; rewrite [r31]; conjs
            { rewrite [rb]; assumption }
            { arith }
            { intro; apply pd; rewrite [ed, cup_at, d1, rng_at]; left; arith } } { assumption } }
        | { rewrite [sys_conv_parts, regs_def, memory_def, r31]; apply zz } } }
    unfold_at run [sys_conv_parts, regs_def, memory_def, mpc_def, r31, anyl_def]
    have run1 "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u t1. XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) t1 \/ ((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q))) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)" { assumption }
    have rinv "evs (tlog R W) (anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)) (\u x. ((XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) x \/ ((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q))) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_inv "R" "W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)" "\u t1. XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) t1 \/ ((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q))" "x4" "Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6" "t0" >> { assumption | { intro; rewrite [memory_def] } } }
    have rt "evs (tlog R W) (\y. T) (\u x. ((XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) x \/ ((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q))) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)) (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) (elog_of t0)"
      { apply evs_true "tlog R W" "anyl (UPDATE r 30 (WADD p 4)) x4 (elog_of t0)"; assumption }
    have uu "!q. lo <= q /\ q < hi ==> ~W q" { unfold_at ut [untouched_def]; assumption }
    apply evs_seq "tlog R W" "\y. T" "\u x. ((XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) x \/ ((mpc u = UPDATE r 30 (WADD p 4) 30 /\ abi (regs u) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs u 0) zs x /\ stars zs U V (feet_d ys) (feet_e ys) (memory u)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory u q = x4 q))) /\ (?t2. x = elog_of t2)) /\ fines u /\ (!q. ~W q ==> memory u q = x4 q)" >> { assumption | {
      intro
      have d "XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) t1 \/ ((mpc s1 = UPDATE r 30 (WADD p 4) 30 /\ abi (regs s1) (UPDATE r 30 (WADD p 4))) /\ (?zs. Post (regs s1 0) zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) (memory s1)) /\ (!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory s1 q = x4 q))" { assumption }
      cases d
      { have a "XK (UPDATE r 30 (WADD p 4)) x4 (elog_of t0) t1" { assumption }; unfold_at a [et]; apply evs_rule1; left; apply xk "x4"; assumption }
      {
      have mpu "mpc s1 = UPDATE r 30 (WADD p 4) 30" { assumption }
      have mp2 "mpc s1 = WADD p 4" { rewrite [mpu]; simp [UPDATE_def] }
      have ab "abi (regs s1) (UPDATE r 30 (WADD p 4))" { assumption }
      have un "!q. ~(b + n <= q + n /\ q < b + n) /\ ~M (UPDATE r 30 (WADD p 4)) q ==> memory s1 q = x4 q" { assumption }
      have fu "fines s1" { assumption }
      have mw2 "!q. ~W q ==> memory s1 q = x4 q" { assumption }
      have t2e "t1 = elog_of t2" { assumption }
      have pz "Post (regs s1 0) zs t1" { assumption }
      have szs "stars zs U V (feet_d ys) (feet_e ys) (memory s1)" { assumption }
      have ky "kregs (UPDATE r 30 (WADD p 4)) (regs s1) = regs s1" { apply kregs_abi; assumption }
      have out "!q. ~D q ==> memory s1 q = x4 q"
        { intro; apply un
          { intro; have y "D q" { rewrite [ed, cup_at, d1, rng_at]; left; arith }; absurd }
          { intro; have y "D q" { rewrite [ed, cup_at, ed2, cup_at, fdy]; right; left; apply mw; assumption }; absurd } }
      have cs "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V) s1 K D E"
        { unfold [cst_def]; rewrite [ky]; conjs
            { assumption } { assumption } { simp } { simp } { simp }
            { rewrite [stars_cons, one_mu]; unfold [star_def]; exists "D1" "E1" "D2" "E2"
              conjs
              { assumption } { assumption } { assumption }
              { unfold [rep_mut_def, reads_def]; conjs
                { assumption } { assumption } { simp [] } { assumption }
                { intro; split { have y "U (b + i) /\ memory s (b + i) = sq_at s0 i" { apply ub; assumption }; cases y; assumption } { rewrite [sq_at_of_if]; { have il "i < n" { assumption }; simp [il] } } }
                { assumption } }
              { rewrite [stars_pcat]; unfold [star_def]; exists "D1'" "E1'" "D2'" "E2'"
                conjs
                { assumption } { assumption } { assumption }
                { rewrite [fdy, fey]; assumption }
                { apply frame_mem_only "stars ws U V" "D2'" "E2'" "x4" "memory s1" >> { apply stars_onlyin | { unfold_at sws [hx]; assumption } | {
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
                      { use spe2 "p'"; have z "D1' p' /\ E2' p'" { split >> assumption }; absurd } } } } } } } }
      have kt "kontx lo hi m0 t1 X Fq s1 K D E"
        { apply kontx_tri "f" "lo" "hi" "m0" "t1" "Fq" "cst (WADD p 4) (kregs (UPDATE r 30 (WADD p 4)) (regs s1)) (zf s1) (cf s1) (stars (Pcons (Mu b n (sq_of n (\i. memory s1 (b + i)))) (pcat zs ws)) U V)" >> { assumption | { apply kk >> { assumption | { unfold [evlog_def]; exists "t2"; assumption } | simp [] } } } }
      have mr1 "!a. lo <= a /\ a < hi ==> memory s1 a = m0 a"
        { intro
          have nw "~W a" { apply uu; assumption }
          have a1 "memory s1 a = x4 a" { apply mw2; assumption }
          have a2 "memory (Mach (UPDATE r 30 (WADD p 4)) x1 x2 qc x4 x5 x6) a = m0 a" { apply m1; assumption }
          unfold_at a2 [memory_def]; rewrite [a1]; assumption }
      have ev2 "evs (tlog R W) (\y. T) (\v y. X y \/ (fines v /\ (?K1 D1 E1. Fq v y K1 D1 E1 /\ inside K1 D1 E1 K D E /\ keeps K D s1 v))) s1 t1"
        { apply kontx_at "lo" "hi" "m0" "t1" "Fq" "s1" "K" "D" "E" "R" "W" "t2" >> assumption }
      have kp "keeps K D s s1" { rewrite [ek]; apply keeps_all; rewrite [hx]; assumption }
      apply evs_keepsx "R" "W" "Fq" "K" "D" "E" "s" "s1" "t1" >> assumption } } } } } } } }
qed

theorem cs_callptxx: !ys ws (Post:num -> pieces -> elog -> bool) qc n M Z p1 x xs f lo hi m0 p r z c b s0 U V t Fq X XK.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets2x tlog (sys_conv lo hi m0) n M anyl Z XK qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h y. XK (UPDATE r 30 p1) h t y ==> X y) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) (kontx lo hi m0 t X Fq)
proof
  intro
  have e "xs = pcat ys ws" { simp [] }
  rewrite [e]
  apply cs_calltxx "p1" "f" "lo" "hi" "m0" "p" "x" "qc" "n" "M" "Z" "r" "z" "c" "b" "s0" "ys" "ws" "U" "V" "Post" "t" "Fq" "X" "XK" >> assumption
qed

theorem cs_callptq: !ys ws (Post:num -> pieces -> elog -> bool) qc n M Z XK p1 x xs f lo hi m0 p r z c b s0 U V t Fq X.
  pcat ys ws = xs ==> f p = Blr x ==> WADD p 4 = p1 ==> meets2x tlog (sys_conv lo hi m0) n M anyl Z XK qc ==> code_is f lo hi m0 ==> r x = qc ==>
  MOD (r 31) 16 = 0 ==> b + n = r 31 ==>
  (!q. M (UPDATE r 30 p1) q ==> feet_d ys q) ==>
  (!h y. XK (UPDATE r 30 p1) h t y ==> X y) ==>
  (!h. holds (stars (pcat ys ws) U V) h ==> !U1 V1. (!q. feet_d (pcat ys ws) q ==> U1 q /\ V1 q) ==> (!q. feet_e (pcat ys ws) q ==> U1 q) ==>
      Z U1 V1 (UPDATE r 30 p1) h t (\v h1 t1. ?zs. Post v zs t1 /\ stars zs U V (feet_d ys) (feet_e ys) h1)) ==>
  (!k z1 c1 zs s1 t1. Post (k 0) zs t1 ==> evlog t1 ==> sq_len s1 = n ==> tri f (cst p1 (kregs (UPDATE r 30 p1) k) z1 c1 (stars (Pcons (Mu b n s1) (pcat zs ws)) U V)) (kontx lo hi m0 t1 X Fq)) ==>
  tri f (cst p r z c (stars (Pcons (Mu b n s0) xs) U V)) (kontx lo hi m0 t X Fq)
proof
  intro
  apply cs_callptxx "ys" "ws" "Post" "qc" "n" "M" "Z" "p1" "x" "xs" "f" "lo" "hi" "m0" "p" "r" "z" "c" "b" "s0" "U" "V" "t" "Fq" "X" "XK" >> assumption
qed
