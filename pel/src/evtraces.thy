compute start_machine = lay (start_split @OFF@) [start_split_def, split_word_def];

theorem start_installed: !mem p.
  aligned p /\ loaded start_machine mem p ==> installed (start_split @OFF@) (fetch mem) p
proof
  unfold [start_machine_def, start_split_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

evaluate start_size start_sized = blen start_machine [start_machine_def];

evaluate linux_machine linux_made = join start_machine program_machine [start_machine_def, program_machine_def];

evaluate linux_size linux_sized = blen linux_machine [linux_machine_def];

define program_allowed n (b:num -> num) t0 t1 = ?o. pel_main_may (sq_of n b) (sq_of 1048576 o) t0 t1;

define program_ensures n (a:num -> num) m (b:num -> num) (u:num -> num) k t0 t1 = ?e w. t1 = eapp e t0 /\ sq_len w = m /\ (!i. i < m ==> u i = sq_at w i) /\ pel_main_ensures (sq_of n a) (sq_of m b) w k (gread e);

theorem program_back: !a b t0 d k m c. program_allowed a b t0 (Ev k m c (eapp d t0)) ==> program_allowed a b t0 (eapp d t0)
proof
  intro
  have al "program_allowed a b t0 (Ev k m c (eapp d t0))" { assumption }
  unfold_at al [program_allowed_def, pel_main_may_def]
  unfold [program_allowed_def, pel_main_may_def]; exists "o"; apply rd_ok_back_any; exists "k" "m" "c"; assumption
qed

theorem program_traces: !R W h0 p r z c nf vf.
  loaded linux_machine h0 p /\ aligned p /\ p + linux_size < WORD /\ untouched W p (p + linux_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ p + @OFF@ + 2097152 < WORD /\
  (!i. i < 2097152 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> ev_told program_allowed (\n b t0 t1 k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures n b 1048576 o u k t0 t1) t2
proof
  intro
  have all "loaded (join start_machine program_machine) h0 p" { rewrite [linux_made]; assumption }
  unfold_at all [loaded_join, start_sized, start_size_def]
  have ls "loaded start_machine h0 p" { assumption }
  have lp "loaded program_machine h0 (p + 172)" { assumption }
  have tot "linux_size = 172 + program_size" { simp [linux_size_def, program_size_def] }
  have psz "4 <= program_size" { simp [program_size_def] }
  have u0 "untouched W p (p + linux_size)" { assumption }
  unfold_at u0 [untouched_def]
  have un0 "!q. p <= q /\ q < p + linux_size ==> ~W q" { assumption }
  have u2 "untouched W p (p + 172 + program_size)" { unfold [untouched_def]; intro; have nw "~W q" { apply un0 >> arith }; absurd }
  have st "stack R W r @NEED@" { assumption }
  unfold_at st [stack_def]
  have b "loaded start_machine h0 p" { assumption }
  unfold_at b [start_machine_def, loaded_def, add_assoc]
  have s32 "svc h0 (p + 32)"
    { have a "aligned (p + 4 * 8)" { apply aligned_far; assumption }
      have e "p + 4 * 8 = p + 32" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s68 "svc h0 (p + 68)"
    { have a "aligned (p + 4 * 17)" { apply aligned_far; assumption }
      have e "p + 4 * 17 = p + 68" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s140 "svc h0 (p + 140)"
    { have a "aligned (p + 4 * 35)" { apply aligned_far; assumption }
      have e "p + 4 * 35 = p + 140" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s168 "svc h0 (p + 168)"
    { have a "aligned (p + 4 * 42)" { apply aligned_far; assumption }
      have e "p + 4 * 42 = p + 168" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have sz "size (start_split @OFF@) = 172" { simp [start_split_def, size_def] }
  have env "ev_env R W p (p + linux_size) @OFF@ (p + @OFF@) (r 31) program_allowed (\n b t0 t1 k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures n b 1048576 o u k t0 t1) h0"
    { apply ev_split_env "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "@NEED@" "pel_main_writes" "pel_main_allowed" "pel_main_spec" "program_allowed" "program_allowed" "\n b t0 t1 k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures n b 1048576 o u k t0 t1" "h0" >> { assumption | arith |
        { apply installed_within { apply start_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } |
        { apply program_contract >> { assumption | arith | { have a "aligned (p + 4 * 43)" { apply aligned_far; assumption }; have e "p + 4 * 43 = p + 172" { arith }; unfold_at a [e]; assumption } } } |
        { apply program_back } |
        { intro; assumption } |
        { intro_as "U" "V" "a" "m" "tt"; intro
          have r0 "a 0 = p + @OFF@" { assumption }
          have r1 "a 1 < 1048576" { assumption }
          have r2 "a 2 = p + @OFF@ + 1048576" { assumption }
          have r3 "a 3 = 1048576" { assumption }
          have uv "!i. i < 2097152 ==> U (p + @OFF@ + i) /\ V (p + @OFF@ + i)" { assumption }
          have fn "fine a m" { assumption }
          unfold [pel_main_spec_def, pel_main_call_def, contract_ev_def, reads_def]
          split
          { { exists "tt"; simp } | { unfold [evlog_def]; exists "tt"; simp } }
          { exists "sq_of (a 1) (\i. m (p + @OFF@ + i))" "sq_of 1048576 (\i. m (p + @OFF@ + 1048576 + i))"
            rewrite [r0, r2, r3]
            conjs
            { simp [sq_len_of] }
            { arith }
            { intro; split { have x "U (p + @OFF@ + i) /\ V (p + @OFF@ + i)" { apply uv; arith }; cases x; assumption } { simp [sq_at_of_if] } }
            { arith | auto }
            { simp [sq_len_of] }
            { arith }
            { intro; split { have x "U (p + @OFF@ + 1048576 + i) /\ V (p + @OFF@ + 1048576 + i)" { have e "p + @OFF@ + 1048576 + i = p + @OFF@ + (1048576 + i)" { arith }; rewrite [e]; apply uv; arith }; cases x; assumption } { simp [sq_at_of_if] } }
            { arith | auto }
            { intro; have x "U (p + @OFF@ + 1048576 + i) /\ V (p + @OFF@ + 1048576 + i)" { have e "p + @OFF@ + 1048576 + i = p + @OFF@ + (1048576 + i)" { arith }; rewrite [e]; apply uv; arith }; cases x; assumption }
            { intro; arith }
            { unfold [pel_main_requires_def]; { { arith } | { simp } | { auto 100 [] } } }
            { intro
              have hw "!i. i < 1048576 ==> h1 (p + @OFF@ + 1048576 + i) = sq_at w i" { assumption }
              split
              { exists "\i. m (p + @OFF@ + 1048576 + i)" "sq_at w"
                split
                { intro; apply hw; assumption }
                { unfold [program_ensures_def]; exists "e" "w"; conjs >> { simp | assumption | { intro; simp } } } }
              { unfold [program_allowed_def, pel_main_may_def, rd_ok_def]; exists "\i. m (p + @OFF@ + 1048576 + i)" "e"; conjs >> { simp | assumption } } } } } } }
  have k "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> ev_told program_allowed (\n b t0 t1 k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures n b 1048576 o u k t0 t1) t2"
    { apply ev_split_traces "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "program_allowed" "\n b t0 t1 k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures n b 1048576 o u k t0 t1" "h0" "r" "z" "c" >> { assumption | simp } }
  apply k "s2" "t2"; assumption
qed
