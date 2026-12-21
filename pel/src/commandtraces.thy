compute argv_machine = lay (start_argv @OFFA@) [start_argv_def, split_word_def];

theorem argv_installed: !mem p.
  aligned p /\ loaded argv_machine mem p ==> installed (start_argv @OFFA@) (fetch mem) p
proof
  unfold [argv_machine_def, start_argv_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

compute start_machine = lay (start_stream @OFFS@) [start_stream_def, split_word_def];

theorem start_installed: !mem p.
  aligned p /\ loaded start_machine mem p ==> installed (start_stream @OFFS@) (fetch mem) p
proof
  unfold [start_machine_def, start_stream_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

evaluate argv_size argv_sized = blen argv_machine [argv_machine_def];

evaluate start_size start_sized = blen start_machine [start_machine_def];

evaluate head_machine head_made = join argv_machine start_machine [argv_machine_def, start_machine_def];

evaluate head_size head_sized = blen head_machine [head_machine_def];

evaluate linux_machine linux_made = join head_machine program_machine [head_machine_def, program_machine_def];

evaluate linux_size linux_sized = blen linux_machine [linux_machine_def];

define program_allowed (a:seq) (b:num -> num) x = pel_main_may (sq_of 1048576 b) a Enil x;

define program_ensures (a:seq) (b:num -> num) e k (y:num -> num) =
  program_allowed a b e /\ ?w. sq_len w = 1048576 /\ (!i. i < 1048576 ==> y i = sq_at w i) /\
    pel_main_ensures (sq_of 1048576 b) a w k@READ@;

theorem eapp_empty: !e. eapp e Enil = e
proof apply elog_induct { rewrite [eapp_def] } { intro; rewrite [eapp_def, h1] } qed

theorem tail_env: !R W h1 q e sp (a:seq) (b:num -> num) A.
  loaded start_machine h1 q /\ loaded program_machine h1 (q + 140) /\ aligned q /\ e = q + 140 + program_size /\ e < WORD /\
  untouched W q e /\ MOD sp 16 = 0 /\ @NEED@ <= sp /\ (!x. sp <= x + @NEED@ /\ x < sp ==> R x /\ W x) /\
  q + @OFFS@ + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (q + @OFFS@ + i) /\ W (q + @OFFS@ + i) /\ ~(sp <= q + @OFFS@ + i + @NEED@ /\ q + @OFFS@ + i < sp)) /\
  sq_len a <= 1048576 /\ A + 1048576 < WORD /\
  (!i. i < sq_len a ==> R (A + i) /\ ~(sp <= A + i + @NEED@ /\ A + i < sp) /\ h1 (A + i) = sq_at a i) /\
  (!i j. i < 1048576 ==> j < sq_len a ==> ~(q + @OFFS@ + i = A + j)) /\
  (!i. i < 1048576 ==> h1 (q + @OFFS@ + i) = b i) ==>
  stream_env R W q e @OFFS@ (q + @OFFS@) sp (program_allowed a b) (program_ensures a b) h1 A (sq_len a)
proof
  intro
  have ls "loaded start_machine h1 q" { assumption }
  have lp "loaded program_machine h1 (q + 140)" { assumption }
  have psz "4 <= program_size" { simp [program_size_def] }
  have ee "e = q + 140 + program_size" { assumption }
  have args "!i. i < sq_len a ==> R (A + i) /\ ~(sp <= A + i + @NEED@ /\ A + i < sp) /\ h1 (A + i) = sq_at a i" { assumption }
  have outb "!i. i < 1048576 ==> h1 (q + @OFFS@ + i) = b i" { assumption }
  have apart "!i j. i < 1048576 ==> j < sq_len a ==> ~(q + @OFFS@ + i = A + j)" { assumption }
  have eo "sq_of 1048576 (\i. h1 (q + @OFFS@ + i)) = sq_of 1048576 b"
    { apply sq_of_eq >> { { simp [sq_len_of] } | { intro; simp [sq_at_of_if]; apply outb; assumption } } }
  have ea "sq_of (sq_len a) (\i. h1 (A + i)) = a"
    { apply sq_of_eq >> { { simp } | { intro; simp []; have x "R (A + i) /\ ~(sp <= A + i + @NEED@ /\ A + i < sp) /\ h1 (A + i) = sq_at a i" { apply args; assumption }; cases x; assumption } } }
  have bb "loaded start_machine h1 q" { assumption }
  unfold_at bb [start_machine_def, loaded_def, add_assoc]
  have s68 "svc h1 (q + 68)"
    { have al "aligned (q + 4 * 17)" { apply aligned_far; assumption }
      have e1 "q + 4 * 17 = q + 68" { arith }
      unfold_at al [e1]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s96 "svc h1 (q + 96)"
    { have al "aligned (q + 4 * 24)" { apply aligned_far; assumption }
      have e1 "q + 4 * 24 = q + 96" { arith }
      unfold_at al [e1]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s108 "svc h1 (q + 108)"
    { have al "aligned (q + 4 * 27)" { apply aligned_far; assumption }
      have e1 "q + 4 * 27 = q + 108" { arith }
      unfold_at al [e1]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s136 "svc h1 (q + 136)"
    { have al "aligned (q + 4 * 34)" { apply aligned_far; assumption }
      have e1 "q + 4 * 34 = q + 136" { arith }
      unfold_at al [e1]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have sz "size (start_stream @OFFS@) = 140" { simp [start_stream_def, size_def] }
  apply stream_link "R" "W" "q" "e" "@OFFS@" "q + @OFFS@" "sp" "@NEED@" "pel_main_writes" "pel_main_allowed" "pel_main_spec" "program_allowed a b" "program_ensures a b" "h1" "A" "sq_len a" "\x. ?i. i < sq_len a /\ x = A + i" >> { assumption | arith |
        { apply installed_within { apply start_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } |
        { apply program_contract >> { assumption | arith | { have al "aligned (q + 4 * 35)" { apply aligned_far; assumption }; have e1 "q + 4 * 35 = q + 140" { arith }; unfold_at al [e1]; assumption } } } |
        { unfold [program_allowed_def, pel_main_may_def]; conjs >> { apply @BOUND@_refl | apply watch_empty } } |
        { intro; have xe "q' = A + i" { assumption }; have x "R (A + i) /\ ~(sp <= A + i + @NEED@ /\ A + i < sp) /\ h1 (A + i) = sq_at a i" { apply args; assumption }; cases x; rewrite [xe]; split >> assumption } |
        { intro_as "g" "x"; intro
          have al "pel_main_allowed g h1 Enil x" { assumption }
          have r0 "g 0 = q + @OFFS@" { assumption }
          have r1 "g 1 = 1048576" { assumption }
          have r2 "g 2 = A" { assumption }
          have r3 "g 3 = sq_len a" { assumption }
          unfold_at al [pel_main_allowed_def, r0, r1, r2, r3, view_def, eo, ea]
          unfold [program_allowed_def]; assumption } |
        { intro_as "U" "V" "g"; intro
          have r0 "g 0 = q + @OFFS@" { assumption }
          have r1 "g 1 = 1048576" { assumption }
          have r2 "g 2 = A" { assumption }
          have r3 "g 3 = sq_len a" { assumption }
          have uv "!i. i < 1048576 ==> U (q + @OFFS@ + i) /\ V (q + @OFFS@ + i)" { assumption }
          have ug "!x. (?i. i < sq_len a /\ x = A + i) ==> U x" { assumption }
          unfold [pel_main_spec_def, pel_main_call_def, @CALL@_def, reads_def]
          split
          { { exists "Quiet"; simp [elog_of_def] } | { unfold [evlog_def]; exists "Quiet"; simp [elog_of_def] } }
          { exists "sq_of 1048576 b" "a"
            rewrite [r0, r1, r2, r3]
            conjs >> {
              { simp [sq_len_of] }
            | { simp | arith }
            | { intro; split { use uv "i"; assumption } { simp [sq_at_of_if]; apply outb; assumption } }
            | { intro; use uv "i"; assumption }
            | { intro; have x "R (A + i) /\ ~(sp <= A + i + @NEED@ /\ A + i < sp) /\ h1 (A + i) = sq_at a i" { apply args; assumption }; cases x; split { apply ug; exists "i"; split { assumption } { simp } } { assumption } }
            | { intro; apply apart >> assumption }
            | { unfold [pel_main_requires_def]; simp [sq_len_of]; { arith | auto } }
            | { intro
                unfold [program_ensures_def]
                rewrite [eapp_empty]
                split
                { unfold [program_allowed_def, pel_main_may_def]; conjs >> {
                  { unfold [@BOUND@_def]; exists "e'"; conjs >> { assumption | rewrite [eapp_empty] } }
                | { unfold [watches_def]; exists "e'"; split { rewrite [eapp_empty] } { auto [pel_main_ensures_def] } } } }
                { exists "w"; conjs >> assumption } } } } } }
qed

theorem program_traces: !R W h0 p r z c nf vf argc (ptr:num -> num) (len:num -> num).
  loaded linux_machine h0 p /\ aligned p /\ p + linux_size < WORD /\ untouched W p (p + linux_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ entry_args R W h0 (r 31) argc ptr len /\ p + @ARGS@ + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) /\
  (!i. i < 1048576 ==> R (p + @ARGS@ + i) /\ W (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==>
    stream_told (program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) (program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) t2
proof
  intro
  have all "loaded (join head_machine program_machine) h0 p" { rewrite [linux_made]; assumption }
  unfold_at all [loaded_join, head_sized, head_size_def]
  have lh "loaded (join argv_machine start_machine) h0 p" { rewrite [head_made]; assumption }
  unfold_at lh [loaded_join, argv_sized, argv_size_def]
  have la "loaded argv_machine h0 p" { assumption }
  have tot "linux_size = 240 + program_size" { simp [linux_size_def, program_size_def] }
  have psz "4 <= program_size" { simp [program_size_def] }
  have stk "stack R W r @NEED@" { assumption }
  unfold_at stk [stack_def]
  have utd "!x. p <= x /\ x < p + linux_size ==> ~W x"
    { have z "untouched W p (p + linux_size) ==> (!x. p <= x /\ x < p + linux_size ==> ~W x)" { unfold [untouched_def]; auto }
      apply z; assumption }
  have fn "fine r h0" { assumption }
  have outw "!i. i < 1048576 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)" { assumption }
  have argw "!i. i < 1048576 ==> R (p + @ARGS@ + i) /\ W (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31)" { assumption }
  have bb "loaded argv_machine h0 p" { assumption }
  unfold_at bb [argv_machine_def, loaded_def, add_assoc]
  have s96 "svc h0 (p + 96)"
    { have al "aligned (p + 4 * 24)" { apply aligned_far; assumption }
      have e1 "p + 4 * 24 = p + 96" { arith }
      unfold_at al [e1]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have asz "size (start_argv @OFFA@) = 100" { simp [start_argv_def, size_def] }
  have k "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> stream_told (program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) (program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) t2"
    { apply argv_traces "R" "W" "p" "p + linux_size" "@OFFA@" "p + @ARGS@" "@OFFS@" "p + @OFF@" "r 31" "program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))" "program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))" "h0" "r" "z" "c" "nf" "vf" "argc" "ptr" "len" >> { assumption | arith | simp |
        { apply installed_within { apply argv_installed >> assumption } { arith } { rewrite [asz]; arith } } |
        { have w "WADD (p + 8) @OFFA@ = p + 8 + @OFFA@" { apply wadd_plus; arith }; rewrite [w]; arith } |
        { intro; have x "R (p + @ARGS@ + i) /\ W (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31)" { apply argw; assumption }; cases x; assumption } |
        { unfold [program_allowed_def, pel_main_may_def]; conjs >> { apply @BOUND@_refl | apply watch_empty } } |
        { intro
          have keep "!x. ~W x ==> h1 x = h0 x" { assumption }
          have rest "!x. ~(p + @ARGS@ <= x /\ x < p + @ARGS@ + 1048576) ==> h1 x = h0 x" { assumption }
          have img "sq_of (argsize argc len) (\i. h1 (p + @ARGS@ + i)) = argseq argc h0 ptr len" { assumption }
          have alen "sq_len (argseq argc h0 ptr len) = argsize argc len" { apply argseq_len }
          have same "!x. p <= x /\ x < p + linux_size ==> h1 x = h0 x" { intro; apply keep; apply utd >> assumption }
          have l1 "loaded linux_machine h1 p" { apply loaded_kept "linux_machine" "h0" "h1" "p" >> { assumption | { intro; apply same; have sl "blen linux_machine = linux_size" { rewrite [linux_sized] }; arith } } }
          have all1 "loaded (join head_machine program_machine) h1 p" { rewrite [linux_made]; assumption }
          unfold_at all1 [loaded_join, head_sized, head_size_def]
          have lh1 "loaded (join argv_machine start_machine) h1 p" { rewrite [head_made]; assumption }
          unfold_at lh1 [loaded_join, argv_sized, argv_size_def]
          have al1 "aligned (p + 100)" { have al "aligned (p + 4 * 25)" { apply aligned_far; assumption }; have e1 "p + 4 * 25 = p + 100" { arith }; unfold_at al [e1]; assumption }
          have lp1 "loaded program_machine h1 (p + 100 + 140)" { have e9 "p + 100 + 140 = p + 240" { arith }; rewrite [e9]; assumption }
          have ut1 "untouched W (p + 100) (p + linux_size)" { unfold [untouched_def]; intro_as "x"; intro; have nw "~W x" { apply utd >> arith }; absurd }
          have ow1 "!i. i < 1048576 ==> R (p + 100 + @OFFS@ + i) /\ W (p + 100 + @OFFS@ + i) /\ ~(r 31 <= p + 100 + @OFFS@ + i + @NEED@ /\ p + 100 + @OFFS@ + i < r 31)"
            { intro; have e2 "p + 100 + @OFFS@ + i = p + @OFF@ + i" { arith }; rewrite [e2]; apply outw; assumption }
          have aw1 "!i. i < sq_len (argseq argc h0 ptr len) ==> R (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31) /\ h1 (p + @ARGS@ + i) = sq_at (argseq argc h0 ptr len) i"
            { intro
              have i2 "i < argsize argc len" { arith }
              have x "R (p + @ARGS@ + i) /\ W (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31)" { apply argw; arith }
              cases x
              have v "sq_at (argseq argc h0 ptr len) i = h1 (p + @ARGS@ + i)"
                { have w "sq_at (argseq argc h0 ptr len) i = sq_at (sq_of (argsize argc len) (\i. h1 (p + @ARGS@ + i))) i" { rewrite [img] }
                  rewrite [w, sq_at_of_if]; simp [i2] }
              conjs >> { assumption | { rewrite [v] } } }
          have ap1 "!i j. i < 1048576 ==> j < sq_len (argseq argc h0 ptr len) ==> ~(p + 100 + @OFFS@ + i = p + @ARGS@ + j)" { intro; arith }
          have ob1 "!i. i < 1048576 ==> h1 (p + 100 + @OFFS@ + i) = h0 (p + @OFF@ + i)"
            { intro; have e2 "p + 100 + @OFFS@ + i = p + @OFF@ + i" { arith }; rewrite [e2]; apply rest; intro; arith }
          have sl1 "sq_len (argseq argc h0 ptr len) <= 1048576" { arith }
          have te "stream_env R W (p + 100) (p + linux_size) @OFFS@ (p + 100 + @OFFS@) (r 31) (program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) (program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) h1 (p + @ARGS@) (sq_len (argseq argc h0 ptr len))"
            { apply tail_env "R" "W" "h1" "p + 100" "p + linux_size" "r 31" "argseq argc h0 ptr len" "\i. h0 (p + @OFF@ + i)" "p + @ARGS@" >> { assumption | arith } }
          have e3 "p + 100 + @OFFS@ = p + @OFF@" { arith }
          unfold_at te [e3, alen]
          assumption } } }
  apply k "s2" "t2"; assumption
qed

theorem command_events: !a b x. program_allowed a b x ==> sys_only x
proof
  intro
  have allowed "program_allowed a b x" { assumption }
  unfold_at allowed [program_allowed_def, pel_main_may_def, @BOUND@_def, eapp_empty]
  have eq "x = (e:elog)" { assumption }
  rewrite [eq]
  assumption | { apply io_sys; assumption } | { apply ro_sys; assumption }
qed

theorem program_status: !R W h0 p r z c nf vf argc (ptr:num -> num) (len:num -> num).
  loaded linux_machine h0 p /\ aligned p /\ p + linux_size < WORD /\ untouched W p (p + linux_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ entry_args R W h0 (r 31) argc ptr len /\ p + @ARGS@ + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) /\
  (!i. i < 1048576 ==> R (p + @ARGS@ + i) /\ W (p + @ARGS@ + i) /\ ~(r 31 <= p + @ARGS@ + i + @NEED@ /\ p + @ARGS@ + i < r 31)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==>
    command_status (program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) t2
proof
  intro
  apply command_told_status "program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))" "program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))" "t2"
  { have all "!u t. treaches R W (Mach r z c p h0 nf vf) Quiet u t ==> stream_told (program_allowed (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) (program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i))) t"
      { apply program_traces "R" "W" "h0" "p" "r" "z" "c" "nf" "vf" "argc" "ptr" "len" >> assumption }
    apply all "s2" "t2"; assumption }
  { intro; apply command_events "argseq argc h0 ptr len" "\i. h0 (p + @OFF@ + i)" "x"; assumption }
  { intro; have e "program_ensures (argseq argc h0 ptr len) (\i. h0 (p + @OFF@ + i)) x k y" { assumption }
    unfold_at e [program_ensures_def]; assumption }
qed
