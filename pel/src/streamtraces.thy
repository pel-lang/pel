compute start_machine = lay (start_stream @OFF@) [start_stream_def, split_word_def];

theorem start_installed: !mem p.
  aligned p /\ loaded start_machine mem p ==> installed (start_stream @OFF@) (fetch mem) p
proof
  unfold [start_machine_def, start_stream_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

evaluate start_size start_sized = blen start_machine [start_machine_def];

evaluate linux_machine linux_made = join start_machine program_machine [start_machine_def, program_machine_def];

evaluate linux_size linux_sized = blen linux_machine [linux_machine_def];

define program_allowed (b:num -> num) x = pel_main_may (sq_of 1048576 b) Enil x;

define program_ensures (b:num -> num) e k (y:num -> num) =
  program_allowed b e /\ ?w. sq_len w = 1048576 /\ (!i. i < 1048576 ==> y i = sq_at w i) /\
    pel_main_ensures (sq_of 1048576 b) w k@READ@;

theorem eapp_empty: !e. eapp e Enil = e
proof apply elog_induct { rewrite [eapp_def] } { intro; rewrite [eapp_def, h1] } qed

theorem program_traces: !R W h0 p r z c nf vf.
  loaded linux_machine h0 p /\ aligned p /\ p + linux_size < WORD /\ untouched W p (p + linux_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ p + @OFF@ + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==>
    stream_told (program_allowed (\i. h0 (p + @OFF@ + i))) (program_ensures (\i. h0 (p + @OFF@ + i))) t2
proof
  intro
  have all "loaded (join start_machine program_machine) h0 p" { rewrite [linux_made]; assumption }
  unfold_at all [loaded_join, start_sized, start_size_def]
  have ls "loaded start_machine h0 p" { assumption }
  have lp "loaded program_machine h0 (p + 140)" { assumption }
  have tot "linux_size = 140 + program_size" { simp [linux_size_def, program_size_def] }
  have psz "4 <= program_size" { simp [program_size_def] }
  have st "stack R W r @NEED@" { assumption }
  unfold_at st [stack_def]
  have b "loaded start_machine h0 p" { assumption }
  unfold_at b [start_machine_def, loaded_def, add_assoc]
  have s68 "svc h0 (p + 68)"
    { have a "aligned (p + 4 * 17)" { apply aligned_far; assumption }
      have e "p + 4 * 17 = p + 68" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s96 "svc h0 (p + 96)"
    { have a "aligned (p + 4 * 24)" { apply aligned_far; assumption }
      have e "p + 4 * 24 = p + 96" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s108 "svc h0 (p + 108)"
    { have a "aligned (p + 4 * 27)" { apply aligned_far; assumption }
      have e "p + 4 * 27 = p + 108" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s136 "svc h0 (p + 136)"
    { have a "aligned (p + 4 * 34)" { apply aligned_far; assumption }
      have e "p + 4 * 34 = p + 136" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have sz "size (start_stream @OFF@) = 140" { simp [start_stream_def, size_def] }
  have env "stream_env R W p (p + linux_size) @OFF@ (p + @OFF@) (r 31) (program_allowed (\i. h0 (p + @OFF@ + i))) (program_ensures (\i. h0 (p + @OFF@ + i))) h0 (r 2) (r 3)"
    { apply stream_link "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "@NEED@" "pel_main_writes" "pel_main_allowed" "pel_main_spec" "program_allowed (\i. h0 (p + @OFF@ + i))" "program_ensures (\i. h0 (p + @OFF@ + i))" "h0" "r 2" "r 3" "\q:num. F" >> { assumption | arith | { intro; absurd } |
        { apply installed_within { apply start_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } |
        { apply program_contract >> { assumption | arith | { have a "aligned (p + 4 * 35)" { apply aligned_far; assumption }; have e "p + 4 * 35 = p + 140" { arith }; unfold_at a [e]; assumption } } } |
        { unfold [program_allowed_def, pel_main_may_def]; conjs >> { apply @BOUND@_refl | apply watch_empty } } |
        { intro_as "a" "x"; intro
          have al "pel_main_allowed a h0 Enil x" { assumption }
          have r0 "a 0 = p + @OFF@" { assumption }
          have r1 "a 1 = 1048576" { assumption }
          unfold_at al [pel_main_allowed_def, r0, r1, view_def]
          unfold [program_allowed_def]; assumption } |
        { intro_as "U" "V" "a"; intro
          have r0 "a 0 = p + @OFF@" { assumption }
          have r1 "a 1 = 1048576" { assumption }
          have uv "!i. i < 1048576 ==> U (p + @OFF@ + i) /\ V (p + @OFF@ + i)" { assumption }
          unfold [pel_main_spec_def, pel_main_call_def, @CALL@_def, reads_def]
          split
          { { exists "Quiet"; simp [elog_of_def] } | { unfold [evlog_def]; exists "Quiet"; simp [elog_of_def] } }
          { exists "sq_of 1048576 (\i. h0 (p + @OFF@ + i))"
            rewrite [r0, r1]
            conjs
            { simp [sq_len_of] }
            { simp | arith }
            { intro; split { use uv "i"; assumption } { simp [sq_at_of_if] } }
            { simp | arith }
            { intro; use uv "i"; assumption }
            { unfold [pel_main_requires_def]; simp [sq_len_of]; { arith | auto } }
            { intro
              unfold [program_ensures_def]
              rewrite [eapp_empty]
              split
              { unfold [program_allowed_def, pel_main_may_def]; conjs >> {
                  { unfold [@BOUND@_def]; exists "e"; conjs >> { assumption | rewrite [eapp_empty] } }
                | { unfold [watches_def]; exists "e"; split { rewrite [eapp_empty] } { auto [pel_main_ensures_def] } } } }
              { exists "w"; conjs >> assumption } } } } } }
  have k "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told (program_allowed (\i. h0 (p + @OFF@ + i))) (program_ensures (\i. h0 (p + @OFF@ + i))) t2"
    { apply stream_traces "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "program_allowed (\i. h0 (p + @OFF@ + i))" "program_ensures (\i. h0 (p + @OFF@ + i))" "h0" "r 2" "r 3" "r" "z" "c" "nf" "vf" >> { assumption | simp } }
  apply k "s2" "t2"; assumption
qed
