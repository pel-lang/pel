theorem file_ready: !input out st.
  sq_len input <= 1 /\ sq_len out = 1 /\ sq_len st = 1048576 ==> pel_main_requires input out st
proof
  intro; unfold [pel_main_requires_def]; conjs >> { assumption | arith | simp }
qed

theorem file_env: !R W p e B base h0.
  loaded program_machine h0 (p + 260) /\ aligned p /\ e = p + 260 + program_size /\
  installed (fd_code @OFF@) (within p e (fetch h0)) p /\ svc h0 (p + 236) /\
  untouched W p e /\ p + 264 <= e /\ e < WORD /\ WADD p @OFF@ = B /\ B + 3145728 < WORD /\
  stack R W base @NEED@ /\
  (!i. i < 3145728 ==> R (B + i) /\ W (B + i) /\ ~(base 31 <= B + i + @NEED@ /\ B + i < base 31)) ==>
  fd_env R W p e @OFF@ B (base 31) pel_main_ensures h0
proof
  intro
  have buf "!i. i < 3145728 ==> R (B + i) /\ W (B + i) /\ ~(base 31 <= B + i + @NEED@ /\ B + i < base 31)" { assumption }
  have stk "stack R W base @NEED@" { assumption }
  unfold_at stk [stack_def]
  have stackarea "!q. base 31 <= q + @NEED@ /\ q < base 31 ==> R q /\ W q" { assumption }
  have w0 "W B" { have sm "0 < 3145728" { arith }; use buf "0"; have wb "W (B + 0)" { assumption }; simp_at wb []; assumption }
  unfold [fd_env_def]; conjs >> { assumption |
    { intro
      have r31 "r 31 = base 31" { assumption }
      have r30 "r 30 = p + 52" { assumption }
      have r0 "r 0 = B" { assumption }
      have r2 "r 2 = B + 1048576" { assumption }
      have r3 "r 3 = 1" { assumption }
      have r4 "r 4 = B + 2097152" { assumption }
      have r5 "r 5 = 1048576" { assumption }
      have ut "untouched W p e" { assumption }
      unfold_at ut [untouched_def]
      have un "!q. p <= q /\ q < e ==> ~W q" { assumption }
      have same "!q. ~W q ==> h q = h0 q" { assumption }
      have ld "loaded program_machine h (p + 260)"
        { apply loaded_kept "program_machine" "h0" "h" "p + 260" { assumption }
          { intro; apply same; apply un >> { arith | { have b "q < p + 260 + blen program_machine" { assumption }; unfold_at b [program_sized]; arith } } } }
      have al "aligned (p + 260)"
        { have a "aligned (p + 4 * 65)" { apply aligned_far; assumption }; have d "p + 4 * 65 = p + 260" { arith }; unfold_at a [d]; assumption }
      have safe "untouched W (p + 260) (p + 260 + program_size)"
        { unfold [untouched_def]; intro; have nw "~W q" { apply un >> arith }; absurd }
      obtain "?k z1 w1 g nf1 vf1. runs R W (Mach r z w (p + 260) h nf vf) (Mach k z1 w1 (r 30) g nf1 vf1) /\ (?u u2. (sq_len u = r 3 /\ (!i. i < r 3 ==> g (r 2 + i) = sq_at u i)) /\ (sq_len u2 = r 5 /\ (!i. i < r 5 ==> g (r 4 + i) = sq_at u2 i)) /\ pel_main_ensures (sq_of (r 1) (view r h 0)) (sq_of (r 3) (view r h 2)) (sq_of (r 5) (view r h 4)) u u2 (k 0)) /\ abi k r /\ (!j. ~(r 31 <= j + @NEED@ /\ j < r 31) /\ ~(r 2 <= j /\ j < r 2 + r 3) /\ ~(r 4 <= j /\ j < r 4 + r 5) ==> g j = h j)"
        { apply program_machine_code "R" "W" "h" "p + 260" "r" "z" "w" >> { assumption | arith | { apply stack_same "base" >> assumption } |
            { intro; rewrite [r0, r31]; have il "i < 3145728" { arith }; use buf "i"; split >> assumption } |
            { intro; rewrite [r2, r31]; have d "B + 1048576 + i = B + (1048576 + i)" { arith }; rewrite [d]; have il "1048576 + i < 3145728" { arith }; use buf "1048576 + i"; conjs >> assumption } |
            { intro; rewrite [r4, r31]; have d "B + 2097152 + i = B + (2097152 + i)" { arith }; rewrite [d]; have il "2097152 + i < 3145728" { arith }; use buf "2097152 + i"; conjs >> assumption } |
            { intro; intro; arith } | { apply file_ready >> { simp [sq_len_of]; assumption } } } }
      have ru "runs R W (Mach r z w (p + 260) h nf vf) (Mach k z1 w1 (r 30) g nf1 vf1)" { assumption }
      unfold_at ru [r30]
      have fr "!j. ~(r 31 <= j + @NEED@ /\ j < r 31) /\ ~(r 2 <= j /\ j < r 2 + r 3) /\ ~(r 4 <= j /\ j < r 4 + r 5) ==> g j = h j" { assumption }
      have ou "!i. i < r 3 ==> g (r 2 + i) = sq_at u i" { assumption }
      have ou2 "!i. i < r 5 ==> g (r 4 + i) = sq_at u2 i" { assumption }
      have en "pel_main_ensures (sq_of (r 1) (view r h 0)) (sq_of (r 3) (view r h 2)) (sq_of (r 5) (view r h 4)) u u2 (k 0)" { assumption }
      have i0 "sq_of (r 1) (view r h 0) = sq_of (r 1) (\i. x)"
        { apply sq_of_cong; intro; have iz "i = 0" { arith }; have len "r 1 = 1 ==> h B = x" { assumption }
          unfold [view_def]; rewrite [r0, iz, add_zero]; apply len; arith }
      have o0 "sq_of (r 3) (view r h 2) = sq_of 1 (\i. h (B + 1048576))"
        { rewrite [r3]; apply sq_of_cong; intro; have iz "i = 0" { arith }; unfold [view_def]; rewrite [r2, iz, add_zero] }
      have s0 "sq_of (r 5) (view r h 4) = fd_state B h" { unfold [view_def, fd_state_def]; rewrite [r5, r4] }
      have s1 "fd_state B g = u2"
        { unfold [fd_state_def]; apply sq_of_eq { arith }
          { intro; have val "g (r 4 + i) = sq_at u2 i" { apply ou2; arith }; unfold_at val [r4]; assumption } }
      have val "g (r 2 + 0) = sq_at u 0" { apply ou; arith }
      unfold_at val [r2, add_zero]
      unfold_at en [i0, o0, s0]
      exists "k" "z1" "w1" "g" "nf1" "vf1"; conjs
      { assumption }
      { unfold [fd_turn_def]; rewrite [s1]; exists "h (B + 1048576)" "u"; conjs >> { assumption | arith } }
      { assumption }
      { intro; apply fr
        { intro; have a1 "base 31 <= q + @NEED@" { arith }; have a2 "q < base 31" { arith }; use stackarea "q"; have wr "W q" { assumption }; absurd }
        { intro; have d "q = B + 1048576" { arith }; have il "1048576 < 3145728" { arith }; use buf "1048576"; have wr "W q" { rewrite [d]; assumption }; absurd }
        { intro
          obtain "?j. q = r 4 + j" { exists "DIFF q (r 4)"; apply diff_spec; arith }
          have d "q = B + (2097152 + j)" { arith }
          have il "2097152 + j < 3145728" { arith }
          use buf "2097152 + j"
          have wr "W q" { rewrite [d]; assumption }
          absurd } } } }
qed

compute fd_machine = lay (fd_code @OFF@) [fd_code_def, split_word_def];

theorem fd_installed: !mem p.
  aligned p /\ loaded fd_machine mem p ==> installed (fd_code @OFF@) (fetch mem) p
proof
  unfold [fd_machine_def, fd_code_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

evaluate fd_size fd_sized = blen fd_machine [fd_machine_def];

evaluate file_machine file_made = join fd_machine program_machine [fd_machine_def, program_machine_def];

evaluate file_size file_sized = blen file_machine [file_machine_def];

theorem program_file: !R W h0 p r z c nf vf.
  loaded file_machine h0 p /\ aligned p /\ p + file_size < WORD /\ untouched W p (p + file_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ p + @OFF@ + 3145728 < WORD /\
  (!i. i < 3145728 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) /\
  (!i. i < 1048576 ==> h0 (p + @OFF@ + 2097152 + i) = 0) ==>
  !s t. fd_reaches R W (Mach r z c p h0 nf vf) Opened s t ==> fd_obeys (p + @OFF@) pel_main_ensures s t
proof
  intro
  have all "loaded (join fd_machine program_machine) h0 p" { rewrite [file_made]; assumption }
  unfold_at all [loaded_join, fd_sized, fd_size_def]
  have total "file_size = 260 + program_size" { simp [file_size_def, program_size_def] }
  have psz "4 <= program_size" { simp [program_size_def] }
  have zero "!i. i < 1048576 ==> (h0:num -> num) (p + @OFF@ + 2097152 + i) = 0" { assumption }
  have init "fd_state (p + @OFF@) h0 = sq_of 1048576 (\i. 0)" { unfold [fd_state_def]; apply sq_of_cong; intro; apply zero; assumption }
  have b "loaded fd_machine h0 p" { assumption }
  unfold_at b [fd_machine_def, loaded_def, add_assoc]
  have sv "svc h0 (p + 236)"
    { have a "aligned (p + 4 * 59)" { apply aligned_far; assumption }
      have d "p + 4 * 59 = p + 236" { arith }
      unfold_at a [d]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have sz "size (fd_code @OFF@) = 260" { simp [fd_code_def, size_def] }
  have env "fd_env R W p (p + file_size) @OFF@ (p + @OFF@) (r 31) pel_main_ensures h0"
    { apply file_env "R" "W" "p" "p + file_size" "p + @OFF@" "r" "h0" >> { assumption | arith |
        { apply installed_within { apply fd_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } } }
  have ok "!u t1. fd_reaches R W (Mach r z c p h0 nf vf) Opened u t1 ==> fd_obeys (p + @OFF@) pel_main_ensures u t1"
    { apply fd_trace "R" "W" "p" "p + file_size" "@OFF@" "p + @OFF@" "r 31" "pel_main_ensures" "h0" >> { assumption | simp } }
  apply ok; assumption
qed
