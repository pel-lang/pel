theorem program_steps_weaken: !B A f q n M Z. meets_in B f q n M Z /\ (!r. B r <= A r) ==> meets_in A f q n M Z
proof
  intro; unfold [meets_in_def]; intro
  have m "meets_in B f q n M Z" { assumption }
  unfold_at m [meets_in_def]
  obtain "?k z1 c1 h1 j nf1 vf1. j <= B r /\ took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 (r 30) h1 nf1 vf1) /\ (Q:num -> (num -> num) -> bool) (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { apply h6 >> assumption }
  have "B r <= A r" { apply h2 }
  exists "k" "z1" "c1" "h1" "j" "nf1" "vf1"
  conjs >> { assumption | arith }
qed

theorem program_step_limit: !h p n. aligned p /\ loaded program_machine h p /\ p + program_size < WORD ==>
  meets_in (\r. @BASE@ + @RATE@ * r 1) (within p (p + program_size) (fetch h)) p n pel_main_writes pel_main_spec
proof
  intro
  have all "loaded program_image h p" { rewrite [program_made]; assumption }
  unfold_at all [program_image_def, program_g0_image_def]
  have total "program_size = pel_main_size" { simp [program_size_def, pel_main_size_def] }
  have "installed pel_main_code (within p (p + program_size) (fetch h)) p"
    { apply installed_within { apply pel_main_installed >> assumption } { arith } { rewrite [pel_main_sized]; arith } }
  apply program_steps_weaken "\r. @BOUND@"
    { apply pel_main_steps >> { assumption | arith } }
    { intro; arith }
qed
