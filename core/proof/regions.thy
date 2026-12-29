define visits ring ask grant answer R W s (P:(num -> bool) -> (num -> bool) -> mach -> bool) =
  !X. (!A B t. P A B t ==> X A B t) ==>
    (!A B t u. runs A B t u ==> X A B u ==> X A B t) ==>
    (!A B (r:num -> num) z c p (h:num -> num) nf vf. rings ring h p ==> ask A B r h ==>
      (!w v e y d m a b U V. grant A B r h w v e m U V ==> answer r v e w d ==>
        X U V (Mach w y d (p + 4) m a b)) ==>
      X A B (Mach r z c p h nf vf)) ==>
    X R W s;

theorem visits_leave: !ring ask grant answer R W s P. P R W s ==> visits ring ask grant answer R W s P
proof
  intro; unfold [visits_def]; intro; apply h2; assumption
qed

theorem visits_runs: !t ring ask grant answer R W s P.
  runs R W s t ==> visits ring ask grant answer R W t P ==> visits ring ask grant answer R W s P
proof
  intro; unfold_at h2 [visits_def]; unfold [visits_def]; intro
  apply h4 "R" "W" "s" "t" { assumption } { apply h2 >> assumption }
qed

theorem visits_step: !ring ask grant answer R W s P.
  visits ring ask grant answer R W (dstep s R W) P ==> visits ring ask grant answer R W s P
proof
  intro; apply visits_runs "dstep s R W" { apply runs_rule2; apply runs_rule1 } { assumption }
qed

theorem visits_ring: !ring ask grant answer R W r z c p h nf vf P.
  rings ring h p ==> ask R W r h ==>
  (!w v e y d m a b U V. grant R W r h w v e m U V ==> answer r v e w d ==>
    visits ring ask grant answer U V (Mach w y d (p + 4) m a b) P) ==>
  visits ring ask grant answer R W (Mach r z c p h nf vf) P
proof
  intro; unfold [visits_def]; intro; apply h6 { assumption } { assumption }
  intro; have next "visits ring ask grant answer U V (Mach w y d (p + 4) m a b) P" { apply h3 "w" "v" "e" >> assumption }
  unfold_at next [visits_def]; apply h9 >> assumption
qed

theorem visits_follow: !Q ring ask grant answer R W s P.
  visits ring ask grant answer R W s Q ==> (!A B t. Q A B t ==> visits ring ask grant answer A B t P) ==>
  visits ring ask grant answer R W s P
proof
  intro; unfold_at h1 [visits_def]
  apply h1 "\A B t. visits ring ask grant answer A B t P"
  { assumption }
  { intro; apply visits_runs "u" >> assumption }
  { intro; apply visits_ring >> assumption }
qed

theorem visits_weaken: !Q ring ask grant answer R W s P.
  visits ring ask grant answer R W s Q ==> (!A B t. Q A B t ==> P A B t) ==>
  visits ring ask grant answer R W s P
proof
  intro; apply visits_follow "Q" { assumption } { intro; apply visits_leave; apply h2; assumption }
qed

theorem visits_lift: !lo hi ring ask grant answer R W r z c p h nf vf P.
  untouched W lo hi ==>
  returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) (\t. visits ring ask grant answer R W t P) ==>
  visits ring ask grant answer R W (Mach r z c p h nf vf) P
proof
  intro; use from_returns "lo" "hi" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "\t. visits ring ask grant answer R W t P"
  apply visits_runs "t" >> assumption
qed

theorem visits_pure: !lo hi ring ask grant answer R W r z c p h nf vf P.
  untouched W lo hi ==> returns (within lo hi (fetch h)) R W (Mach r z c p h nf vf) (P R W) ==>
  visits ring ask grant answer R W (Mach r z c p h nf vf) P
proof
  intro; apply visits_lift "lo" "hi" { assumption }
  apply returns_weaken "within lo hi (fetch h)" "R" "W" "Mach r z c p h nf vf" "P R W"
    { intro; apply visits_leave; assumption } { assumption }
qed

define fixed_grant reply (R:num -> bool) (W:num -> bool) (r:num -> num) h (w:num -> num) v e m U V =
  reply R W r h w v e m /\ framed W h m /\ U = R /\ V = W;

theorem obeys_visits: !ring ask reply answer R W s P.
  obeys ring ask reply answer R W s (P R W) ==>
  visits ring ask (fixed_grant reply) answer R W s P
proof
  intro; unfold_at h1 [obeys_def]
  apply h1 "\t. visits ring ask (fixed_grant reply) answer R W t P"
  { intro; apply visits_leave; assumption }
  { intro; apply visits_runs "t" >> assumption }
  { intro; apply visits_ring { assumption } { assumption }
    intro; unfold_at h5 [fixed_grant_def, framed_def]; rewrite [h8, h9]
    apply h4 "w" "v" "e" >> assumption }
qed

theorem visits_obeys: !ring ask reply answer R W s P.
  visits ring ask (fixed_grant reply) answer R W s P ==>
  obeys ring ask reply answer R W s (P R W)
proof
  intro; unfold_at h1 [visits_def]
  apply h1 "\A B t. obeys ring ask reply answer A B t (P A B)"
  { intro; unfold [obeys_def]; intro; apply h3; assumption }
  { intro; unfold_at h3 [obeys_def]; unfold [obeys_def]; intro
    apply h5 "t" "u" { assumption } { apply h3 >> assumption } }
  { intro; unfold [obeys_def]; intro
    apply h7 { assumption } { assumption }
    intro; have next "obeys ring ask reply answer A B (Mach w y d (p + 4) m a b) (P A B)"
    { apply h4 "w" "v" "e" { unfold [fixed_grant_def, framed_def]; conjs >> { assumption | simp } } { assumption } }
    unfold_at next [obeys_def]; apply h11 >> assumption }
qed

define add_region (R:num -> bool) p n x = R x \/ byte_in p n x;

define grant_region p n R W h m U V =
  0 < n /\ clear R p n /\ clear W p n /\ ordinary p n m /\
  U = add_region R p n /\ V = add_region W p n /\ framed (byte_in p n) h m;

define revoke_region p n R W h m U V =
  0 < n /\ p + n < WORD /\ permits R p n /\ permits W p n /\
  U = minus R (byte_in p n) /\ V = minus W (byte_in p n) /\ framed (byte_in p n) h m;

theorem region_permits: !R p n. permits (add_region R p n) p n
proof
  intro; unfold [permits_def, add_region_def, byte_in_def]; intro; right; split >> arith
qed

theorem region_clear: !R p n. clear (minus R (byte_in p n)) p n
proof
  intro; unfold [clear_def, minus_def, byte_in_def]; intro
  apply h4 >> assumption
qed

theorem region_restore: !R p n. clear R p n ==> minus (add_region R p n) (byte_in p n) = R
proof
  intro; unfold_at h1 [clear_def]; ext; rewrite [minus_def, add_region_def]; split
  { intro; cases h2 { assumption } { absurd } }
  { intro; split { left; assumption }
    intro; unfold_at h3 [byte_in_def]; have no "~R x" { apply h1 >> assumption }; absurd }
qed

theorem grant_region_permits: !p n R W h m U V.
  grant_region p n R W h m U V ==>
  permits U p n /\ permits V p n /\ ordinary p n m /\ framed (byte_in p n) h m
proof
  intro; unfold_at h1 [grant_region_def]; rewrite [h5, h6]; conjs >> { apply region_permits | assumption }
qed

theorem revoke_region_clear: !p n R W h m U V.
  revoke_region p n R W h m U V ==> clear U p n /\ clear V p n /\ framed (byte_in p n) h m
proof
  intro; unfold_at h1 [revoke_region_def]; rewrite [h5, h6]; conjs >> { apply region_clear | assumption }
qed

theorem grant_region_protected: !p n R W h m U V lo k.
  grant_region p n R W h m U V ==> untouched W lo (lo + k) ==> separate lo k p n ==>
  untouched V lo (lo + k) /\ (!x. byte_in lo k x ==> m x = h x)
proof
  intro; unfold_at h1 [grant_region_def]; unfold_at h2 [untouched_def]
  have away "!x. byte_in lo k x ==> ~byte_in p n x"
  { unfold_at h3 [separate_def]; unfold [byte_in_def]; intro; cases h3 >> arith }
  split
  { rewrite [h8]; unfold [untouched_def, add_region_def]; intro; cases h12
    { have no "~W q" { apply h2 >> assumption }; absurd }
    { have no "~byte_in p n q" { apply away; unfold [byte_in_def]; split >> assumption }; absurd } }
  { intro; apply frame_at "byte_in p n" { assumption } { apply away; assumption } }
qed

theorem grant_region_kept: !p n R W h m U V x.
  grant_region p n R W h m U V ==> R x \/ W x ==> U x = R x /\ V x = W x /\ m x = h x
proof
  intro; unfold_at h1 [grant_region_def]; unfold_at h3 [clear_def]; unfold_at h4 [clear_def]
  have out "~byte_in p n x"
  { intro; unfold_at h9 [byte_in_def]; cases h2
    { have no "~R x" { apply h3 >> assumption }; absurd }
    { have no "~W x" { apply h4 >> assumption }; absurd } }
  have same "m x = h x" { apply frame_at "byte_in p n" >> assumption }
  rewrite [h6, h7, add_region_def]; simp [out, same]
qed

theorem runs_frame: !R W s t. runs R W s t ==> framed W (memory s) (memory t)
proof
  apply runs_induct
  { intro; apply frame_empty }
  { intro; unfold_at h1 [framed_def]; unfold [framed_def]; intro; use mach_cases "s"
    have rest "memory t x = memory (dstep s R W) x" { apply h1; assumption }
    have same "memory (go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6) x = x4 x" { apply go_memory; assumption }
    rewrite [rest, h3, dstep_def, same, memory_def] }
qed

theorem region_round_trip: !p n R W h g U V j m A B.
  grant_region p n R W h g U V ==> framed V g j ==> revoke_region p n U V j m A B ==>
  A = R /\ B = W /\ framed V h m
proof
  intro; unfold_at h1 [grant_region_def]; unfold_at h3 [revoke_region_def]; conjs
  { rewrite [h12, h7]; apply region_restore; assumption }
  { rewrite [h13, h8]; apply region_restore; assumption }
  { unfold [framed_def]; intro
    have out "~byte_in p n x" { intro; apply h15; rewrite [h8, add_region_def]; right; assumption }
    have first "g x = h x" { apply frame_at "byte_in p n" >> assumption }
    have middle "j x = g x" { apply frame_at "V" >> assumption }
    have last "m x = j x" { apply frame_at "byte_in p n" >> assumption }
    rewrite [last, middle, first] }
qed

theorem region_hidden: !W p n h m.
  framed (add_region W p n) h m ==> framed W h (veil (byte_in p n) h m)
proof
  intro; unfold [framed_def]; intro; cases "byte_in p n x"
  { apply veil_in; assumption }
  { have away "veil (byte_in p n) h m x = m x" { apply veil_out; assumption }
    rewrite [away]; apply frame_at "add_region W p n" { assumption }
    unfold [add_region_def]; intro; cases h4 >> absurd }
qed
