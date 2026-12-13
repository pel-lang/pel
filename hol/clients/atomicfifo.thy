define fifo_valid x = (x < 65536 /\ (256 <= x ==> 0 < MOD x 256));

theorem fifo_put: !x v. x < 256 /\ 0 < v /\ v < 256 ==>
  fifo_valid (x * 256 + v) /\ DIV (x * 256 + v) 256 = x /\ MOD (x * 256 + v) 256 = v
proof
  intro
  have m "MOD (x * 256 + v) 256 = v" { apply arith_mod "x * 256 + v" "256" "x" "v" >> { simp | arith } }
  have d "DIV (x * 256 + v) 256 = x" { apply arith_div "x * 256 + v" "256" "x" "v" >> { simp | arith } }
  unfold [fifo_valid_def]; conjs >> { assumption | arith | { intro; arith } }
qed

theorem fifo_pop: !x. fifo_valid x /\ 256 <= x ==>
  0 < DIV x 256 /\ DIV x 256 < 256 /\ 0 < MOD x 256 /\ MOD x 256 < 256
proof
  intro; unfold_at h1 [fifo_valid_def]
  have pos "0 < 256" { simp }
  use div_mod "x" "256"
  conjs >> { arith | { apply h3; assumption } }
qed

theorem fifo_closed: lse_closed pel_main_ensures fifo_valid
proof
  unfold [lse_closed_def]; intro; unfold_at h4 [pel_main_ensures_def]
  cases "a = 0"
  { cases "x < 256"
    { simp_at h4 []; simp [fifo_valid_def] }
    { have hi "256 <= x" { arith }; use fifo_pop "x"
      simp_at h4 []; unfold [fifo_valid_def]; conjs >> { arith | { intro; arith } } } }
  { cases "((a = 1 /\ x < 256) /\ 0 < b) /\ b < 256"
    { simp_at h4 []; use fifo_put "x" "b"; rewrite [h4]; assumption }
    { simp_at h4 []; rewrite [h4]; assumption } }
qed

theorem fifo_machine: lse_preserves atomic_machine atomic_size pel_main_ensures @STACK@ fifo_valid
proof
  apply lse_invariant
  { unfold [lse_api_def]; intro; apply atomic_machine_code >> assumption }
  { apply fifo_closed }
qed

theorem fifo_history: !x y. lse_history pel_main_ensures x y ==> fifo_valid x ==> fifo_valid y
proof
  intro; note all lse_chain_closed "pel_main_ensures" "x" "y"
  apply all { apply fifo_closed } { assumption }
qed

theorem fifo_order: !a b s t u v.
  0 < a /\ a < 256 /\ 0 < b /\ b < 256 /\
  pel_main_ensures 0 1 a s /\ pel_main_ensures s 1 b t /\
  pel_main_ensures t 0 0 u /\ pel_main_ensures u 0 0 v ==>
  s = a /\ DIV t 256 = a /\ u = b /\ v = 0
proof
  intro; use fifo_put "a" "b"
  simp_at h5 [pel_main_ensures_def]; simp_at h6 [pel_main_ensures_def]
  have tail "~(a * 256 + b < 256)" { arith }
  simp_at h7 [pel_main_ensures_def]; simp_at h8 [pel_main_ensures_def]
  simp
qed
