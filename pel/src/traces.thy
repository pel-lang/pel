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

define program_ensures n (a:num -> num) m (b:num -> num) (u:num -> num) k = (?t. sq_len t = m /\ (!i. i < m ==> u i = sq_at t i) /\ pel_main_ensures (sq_of n a) (sq_of m b) t k);

theorem program_main: !R W h0 p. loaded program_machine h0 (p + 172) /\ aligned p /\ p + 172 + program_size < WORD /\ untouched W p (p + 172 + program_size) ==>
  !h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r @NEED@ /\
     r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + @NEED@ /\ r 0 + i < r 31)) /\
     r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + @NEED@ /\ r 2 + i < r 31)) /\
     (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 ==>
     ?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\
       (?u. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ program_ensures (r 1) (view r h 0) (r 3) (view r h 2) u (k 0)) /\ abi k r /\
       (!x. ~(r 31 <= x + @NEED@ /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)
proof
  intro
  have u "untouched W p (p + 172 + program_size)" { assumption }
  unfold_at u [untouched_def]
  have un "!q. p <= q /\ q < p + 172 + program_size ==> ~W q" { assumption }
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have ld "loaded program_machine h (p + 172)" { apply loaded_kept "program_machine" "h0" "h" "p + 172" { assumption } { intro; apply same; apply un >> { arith | { have b "q < p + 172 + blen program_machine" { assumption }; unfold_at b [program_sized]; assumption } } } }
  have al "aligned (p + 172)" { have a "aligned (p + 4 * 43)" { apply aligned_far; assumption }; have e "p + 4 * 43 = p + 172" { arith }; unfold_at a [e]; assumption }
  have ut "untouched W (p + 172) (p + 172 + program_size)" { unfold [untouched_def]; intro; have nw "~W q" { apply un >> arith }; absurd }
  obtain "?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 172) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u. (sq_len u = r 3 /\ (!i. i < r 3 ==> g1 (r 2 + i) = sq_at u i)) /\ pel_main_ensures (sq_of (r 1) (view r h 0)) (sq_of (r 3) (view r h 2)) u (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + @NEED@ /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> g1 x = h x)"
    { apply program_machine_code "R" "W" "h" "p + 172" "r" "z" "w" >> { assumption | arith | { apply program_start >> assumption } } }
  exists "k" "z1" "w1" "g1" "nf1" "vf1"; conjs >> { assumption |
    { exists "sq_at u"; split { assumption } { unfold [program_ensures_def]; exists "u"; conjs >> { assumption | { intro; simp [] } } } } }
qed

theorem program_traces: !R W h0 p r z c nf vf.
  loaded linux_machine h0 p /\ aligned p /\ p + linux_size < WORD /\ untouched W p (p + linux_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ p + @OFF@ + 2097152 < WORD /\
  (!i. i < 2097152 ==> R (p + @OFF@ + i) /\ W (p + @OFF@ + i) /\ ~(r 31 <= p + @OFF@ + i + @NEED@ /\ p + @OFF@ + i < r 31)) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> told (\a b k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures a b 1048576 o u k) t2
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
  have env "start_env R W p (p + linux_size) @OFF@ (p + @OFF@) (r 31) (\a b k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures a b 1048576 o u k) h0"
    { apply split_env "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "@NEED@" "program_ensures" "h0" >> { assumption | arith |
        { apply installed_within { apply start_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } |
        { apply program_main "R" "W" "h0" "p" >> { assumption | arith } } } }
  have k "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> told (\a b k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures a b 1048576 o u k) t2"
    { apply start_split_traces "R" "W" "p" "p + linux_size" "@OFF@" "p + @OFF@" "r 31" "\a b k y. ?o u. (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ program_ensures a b 1048576 o u k" "h0" "r" "z" "c" >> { assumption | simp } }
  apply k "s2" "t2"; assumption
qed
