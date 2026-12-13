define ref_tag g x = (DIV x 65536 = g);
define ref_dead x = (MOD x 65536 = 0);

theorem ref_change: !x a b v. pel_main_ensures x a b v ==>
  DIV v 65536 = DIV x 65536 /\
  (ref_dead x ==> v = x) /\
  (~(DIV x 65536 = b) ==> v = x) /\
  (a = 1 /\ MOD x 65536 = 65535 ==> v = x)
proof
  intro; unfold_at h1 [pel_main_ensures_def]
  cases "DIV x 65536 = b"
  { cases "MOD x 65536 = 0"
    { simp_at h1 []; rewrite [h1]; simp }
    { simp_at h1 []
      have pos "0 < 65536" { simp }
      use div_mod "x" "65536"
      have low "0 < MOD x 65536" { arith }
      have preserve "DIV v 65536 = DIV x 65536"
        { cases "a = 0"
          { simp_at h1 []
            have x1 "1 <= x" { arith }
            have m1 "1 <= MOD x 65536" { arith }
            use diff_spec "x" "1"; use diff_spec "MOD x 65536" "1"
            apply arith_div "v" "65536" "DIV x 65536" "DIFF (MOD x 65536) 1" >> arith }
          { cases "a = 1 /\ MOD x 65536 < 65535"
            { simp_at h1 []
              apply arith_div "v" "65536" "DIV x 65536" "MOD x 65536 + 1" >> arith }
            { simp_at h1 []; simp } } }
      unfold [ref_dead_def]; split { assumption }
      conjs >> { { intro; arith } |
        { intro; have nz "~(a = 0)" { arith }
          have full "~(MOD x 65536 < 65535)" { arith }; simp_at h1 []; assumption } } } }
  { simp_at h1 []; rewrite [h1]; simp }
qed

theorem ref_tag_closed: !g. lse_closed pel_main_ensures (ref_tag g)
proof
  intro; unfold [lse_closed_def, ref_tag_def]; intro
  use ref_change "x" "a" "b" "v"; rewrite [h5, h1]
qed

theorem ref_dead_closed: !z. ref_dead z ==> lse_closed pel_main_ensures (\x. x = z)
proof
  intro; unfold [lse_closed_def]; intro
  use ref_change "x" "a" "b" "v"
  have d "ref_dead x" { rewrite [h2]; assumption }
  use h7; rewrite [h10, h2]
qed

theorem refs_machine: !g. lse_preserves atomic_machine atomic_size pel_main_ensures @STACK@ (ref_tag g)
proof
  intro; apply lse_invariant
  { unfold [lse_api_def]; intro; apply atomic_machine_code >> assumption }
  { apply ref_tag_closed }
qed

theorem refs_retired: !x y. lse_history pel_main_ensures x y ==> ref_dead x ==> y = x
proof
  intro; note all lse_chain_closed "pel_main_ensures" "x" "y"
  apply all "\z. z = x" { apply ref_dead_closed; assumption } { simp }
qed

theorem refs_last: !x g v y.
  ref_tag g x /\ MOD x 65536 = 1 /\ pel_main_ensures x 0 g v /\ lse_history pel_main_ensures v y ==>
  ref_dead v /\ y = v
proof
  intro; use ref_change "x" "0" "g" "v"
  unfold_at h1 [ref_tag_def]
  simp_at h3 [pel_main_ensures_def]
  have pos "0 < 65536" { simp }
  use div_mod "x" "65536"
  have x1 "1 <= x" { arith }
  use diff_spec "x" "1"
  have expired "ref_dead v"
    { unfold [ref_dead_def]; apply arith_mod "v" "65536" "DIV x 65536" "0" >> { arith | simp } }
  split { assumption } { apply refs_retired >> assumption }
qed
