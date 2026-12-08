evaluate fast_size fast_sized = size fast_code [fast_code_def];

theorem fast_bytes: blen fast_machine = fast_size
proof simp [fast_machine_def, fast_size_def] qed

theorem fast_contract: !f q n. installed fast_code f q /\ q + fast_size < WORD ==>
  meets f q n pel_same_writes pel_same_spec
proof
  intro
  have code "installed same_neon f q" { rewrite [fast_is_neon]; assumption }
  have lim "q + fast_size < WORD" { assumption }
  unfold_at lim [fast_size_def]
  unfold [meets_def]; intro
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have words "!y. (r:num -> num) y < WORD" { assumption }
  have open "pel_same_spec (safe R r n) (safe W r n) r h Q" { assumption }
  unfold_at open [pel_same_spec_def, pel_same_call_def, contract_def, reads_def]
  have post "!v. pel_same_ensures s_a s_b (v = 1) /\ (v = 0 \/ v = 1) ==> (!h1. (Q:num -> (num -> num) -> bool) v h1)" { assumption }
  have ra "!i. i < r 1 ==> safe R r n (r 0 + i) /\ h (r 0 + i) = sq_at s_a i" { assumption }
  have rb "!i. i < r 3 ==> safe R r n (r 2 + i) /\ h (r 2 + i) = sq_at s_b i" { assumption }
  have la "sq_len s_a = r 1" { assumption }
  have lb2 "sq_len s_b = r 3" { assumption }
  have small "r 1 < WORD" { apply words }
  have can "r 3 = r 1 ==> canread R (r 0) (r 2) (r 1)"
    { intro1
      have e "(r:num -> num) 3 = r 1" { assumption }
      unfold_at rb [e]
      have rc "!i. i < r 1 ==> safe R r n (r 2 + i) /\ h (r 2 + i) = sq_at s_b i" { assumption }
      have lb "r 2 + r 3 < WORD" { assumption }
      unfold_at lb [e]
      unfold [canread_def]; conjs
      { assumption }
      { assumption }
      { intro1; intro1; use ra "j"
        have t "safe R r n (r 0 + j)" { assumption }
        unfold_at t [safe_def]; assumption }
      { intro1; intro1; use rc "j"
        have t "safe R r n (r 2 + j)" { assumption }
        unfold_at t [safe_def]; assumption } }
  obtain "?m z1 c1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach m z1 c1 (r 30) h nf1 vf1) /\ abi m r /\ m 0 = (if r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1) then 1 else 0)"
    { apply same_neon_run { assumption } { assumption } { simp } { simp } { simp } { assumption } { assumption } }
  have res "m 0 = (if r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1) then 1 else 0)" { assumption }
  exists "m" "z1" "c1" "h" "nf1" "vf1"; conjs
  { assumption }
  { note pv post "m 0"
    have pm "!h1. (Q:num -> (num -> num) -> bool) (m 0) h1"
    { apply pv
    { unfold [pel_same_ensures_def, spec_equal_def, la, lb2]
      cases "r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)"
      { have same "(r:num -> num) 1 = r 3" { assumption }
        have eq "eqmem h (r 0) (r 2) (r 1)" { assumption }
        have yes "(r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)) <=> T" { split { intro; simp } { intro; split >> assumption } }
        unfold_at res [yes, cond_true]
        unfold_at eq [eqmem_def]
        have one "(m:num -> num) 0 = 1" { assumption }
        have each "!j. j < r 1 ==> h (r 0 + j) = (h:num -> num) (r 2 + j)" { assumption }
        rewrite [one]; split
        { intro1; split
          { assumption }
          { intro1; intro1
            have b1 "v_j < r 1" { rewrite [same]; arith }
            have b3 "v_j < r 3" { arith }
            use ra "v_j"; use rb "v_j"
            have x1 "h (r 0 + v_j) = sq_at s_a v_j" { assumption }
            have x2 "h (r 2 + v_j) = sq_at s_b v_j" { assumption }
            have x3 "h (r 0 + v_j) = h (r 2 + v_j)" { apply each; assumption }
            unfold_at x3 [x1, x2]; assumption } }
        { intro; simp } }
      { have no "(r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)) <=> F" { split { intro1; have both "r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)" { split >> assumption }; absurd } { intro; absurd } }
        unfold_at res [no, cond_false]
        have zero "(m:num -> num) 0 = 0" { assumption }
        rewrite [zero]; split
        { intro1; absurd }
        { intro1
          have same "(r:num -> num) 1 = r 3" { assumption }
          have all "!v_j. 0 <= v_j /\ v_j < r 3 ==> sq_at s_a v_j = sq_at s_b v_j" { assumption }
          have yes "r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)"
            { split { assumption }
              { unfold [eqmem_def]; intro1; intro1
                have b3 "j < r 3" { arith }
                have z0 "0 <= j" { arith }
                use ra "j"; use rb "j"
                have x1 "h (r 0 + j) = sq_at s_a j" { assumption }
                have x2 "h (r 2 + j) = sq_at s_b j" { assumption }
                have x3 "sq_at s_a j = sq_at s_b j" { apply all >> assumption }
                rewrite [x1, x2, x3] } }
          absurd } } }
    { cases "r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)"
      { have yes "(r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)) <=> T" { split { intro; simp } { intro; split >> assumption } }
        unfold_at res [yes, cond_true]
        right; assumption }
      { have no "(r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)) <=> F" { split { intro1; have both "r 1 = r 3 /\ eqmem h (r 0) (r 2) (r 1)" { split >> assumption }; absurd } { intro; absurd } }
        unfold_at res [no, cond_false]
        left; assumption } } }
    apply pm }
  { assumption }
  { intro; simp }
qed
