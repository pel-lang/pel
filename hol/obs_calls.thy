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
