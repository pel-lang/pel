compute keep_machine = lay (keep_code @SOFF@) [keep_code_def, split_word_def];

theorem keep_installed: !mem p.
  aligned p /\ loaded keep_machine mem p ==> installed (keep_code @SOFF@) (fetch mem) p
proof
  unfold [keep_machine_def, keep_code_def]
  repeat {
    apply load_word { { simp [word_def, svc_stops] } | { @DECODE@ } }
  }
  intro; apply load_nil >> assumption
qed

evaluate keep_size keep_sized = blen keep_machine [keep_machine_def];

evaluate served_machine served_made = join keep_machine program_machine [keep_machine_def, program_machine_def];

evaluate served_size served_sized = blen served_machine [served_machine_def];

theorem program_again: !R W h0 p. loaded program_machine h0 (p + 168) /\ aligned p /\ p + 168 + program_size < WORD /\ untouched W p (p + 168 + program_size) ==>
  !h r z w nf vf. (!q. ~W q ==> h q = (h0:num -> num) q) /\ fine r h /\ stack R W r @NEED@ /\
     r 0 + r 1 < WORD /\ (!i. i < r 1 ==> R (r 0 + i) /\ ~(r 31 <= r 0 + i + @NEED@ /\ r 0 + i < r 31)) /\
     r 2 + r 3 < WORD /\ (!i. i < r 3 ==> R (r 2 + i) /\ W (r 2 + i) /\ ~(r 31 <= r 2 + i + @NEED@ /\ r 2 + i < r 31)) /\
     r 4 + r 5 < WORD /\ (!i. i < r 5 ==> R (r 4 + i) /\ W (r 4 + i) /\ ~(r 31 <= r 4 + i + @NEED@ /\ r 4 + i < r 31)) /\
     (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\ (!i j. i < r 3 ==> j < r 5 ==> ~(r 2 + i = r 4 + j)) /\
     (!i j. i < r 5 ==> j < r 1 ==> ~(r 4 + i = r 0 + j)) /\ r 1 < 1048576 /\ r 3 = 1048576 /\ r 5 = 1048576 /\
     program_requires (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) ==>
     ?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\
       (?u u2. (!i. i < r 3 ==> g1 (r 2 + i) = u i) /\ (!i. i < r 5 ==> g1 (r 4 + i) = u2 i) /\ program_ensures (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4) u u2 (k 0)) /\ abi k r /\
       (!x. ~(r 31 <= x + @NEED@ /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> g1 x = h x)
proof
  intro
  have u "untouched W p (p + 168 + program_size)" { assumption }
  unfold_at u [untouched_def]
  have un "!q. p <= q /\ q < p + 168 + program_size ==> ~W q" { assumption }
  have same "!q. ~W q ==> (h:num -> num) q = h0 q" { assumption }
  have ld "loaded program_machine h (p + 168)" { apply loaded_kept "program_machine" "h0" "h" "p + 168" { assumption } { intro; apply same; apply un >> { arith | { have b "q < p + 168 + blen program_machine" { assumption }; unfold_at b [program_sized]; assumption } } } }
  have al "aligned (p + 168)" { have a "aligned (p + 4 * 42)" { apply aligned_far; assumption }; have e "p + 4 * 42 = p + 168" { arith }; unfold_at a [e]; assumption }
  have ut "untouched W (p + 168) (p + 168 + program_size)" { unfold [untouched_def]; intro; have nw "~W q" { apply un >> arith }; absurd }
  have rq "program_requires (r 1) (view r h 0) (r 3) (view r h 2) (r 5) (view r h 4)" { assumption }
  unfold_at rq [program_requires_def]
  obtain "?k z1 w1 g1 nf1 vf1. runs R W (Mach r z w (p + 168) h nf vf) (Mach k z1 w1 (r 30) g1 nf1 vf1) /\ (?u u2. (sq_len u = r 3 /\ (!i. i < r 3 ==> g1 (r 2 + i) = sq_at u i)) /\ (sq_len u2 = r 5 /\ (!i. i < r 5 ==> g1 (r 4 + i) = sq_at u2 i)) /\ pel_main_ensures (sq_of (r 1) (view r h 0)) (sq_of (r 3) (view r h 2)) (sq_of (r 5) (view r h 4)) u u2 (k 0)) /\ abi k r /\ (!x. ~(r 31 <= x + @NEED@ /\ x < r 31) /\ ~(r 2 <= x /\ x < r 2 + r 3) /\ ~(r 4 <= x /\ x < r 4 + r 5) ==> g1 x = h x)"
    { apply program_machine_code "R" "W" "h" "p + 168" "r" "z" "w" >> { assumption | arith } }
  exists "k" "z1" "w1" "g1" "nf1" "vf1"; conjs >> { assumption |
    { exists "sq_at u" "sq_at u2"; conjs >> { assumption | { unfold [program_ensures_def]; exists "u" "u2"; conjs >> { assumption | { intro; simp [] } } } } } }
qed

theorem program_serves: !R W h0 p r z c nf vf.
  loaded served_machine h0 p /\ aligned p /\ p + served_size < WORD /\ untouched W p (p + served_size) /\
  fine r h0 /\ stack R W r @NEED@ /\ p + @SOFF@ + 3145728 < WORD /\
  (!i. i < 3145728 ==> R (p + @SOFF@ + i) /\ W (p + @SOFF@ + i) /\ ~(r 31 <= p + @SOFF@ + i + @NEED@ /\ p + @SOFF@ + i < r 31)) /\
  (!i. i < 1048576 ==> h0 (p + @SOFF@ + 2097152 + i) = 0) ==>
  !s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==>
    kept_state (\a b s k y s2. ?o s0 u u2. (!i. i < 1048576 ==> (s:num -> num) i = s0 i) /\ (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ program_ensures a b 1048576 o 1048576 s0 u u2 k)
      (\s. !i. i < 1048576 ==> (s:num -> num) i = 0) t2
proof
  intro
  have all "loaded (join keep_machine program_machine) h0 p" { rewrite [served_made]; assumption }
  unfold_at all [loaded_join, keep_sized, keep_size_def]
  have ls "loaded keep_machine h0 p" { assumption }
  have lp "loaded program_machine h0 (p + 168)" { assumption }
  have tot "served_size = 168 + program_size" { simp [served_size_def, program_size_def] }
  have psz "4 <= program_size" { simp [program_size_def] }
  have u0 "untouched W p (p + served_size)" { assumption }
  unfold_at u0 [untouched_def]
  have un0 "!q. p <= q /\ q < p + served_size ==> ~W q" { assumption }
  have u2 "untouched W p (p + 168 + program_size)" { unfold [untouched_def]; intro; have nw "~W q" { apply un0 >> arith }; absurd }
  have st "stack R W r @NEED@" { assumption }
  unfold_at st [stack_def]
  have zero "!i. i < 1048576 ==> (h0:num -> num) (p + @SOFF@ + 2097152 + i) = 0" { assumption }
  have b "loaded keep_machine h0 p" { assumption }
  unfold_at b [keep_machine_def, loaded_def, add_assoc]
  have s36 "svc h0 (p + 36)"
    { have a "aligned (p + 4 * 9)" { apply aligned_far; assumption }
      have e "p + 4 * 9 = p + 36" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s128 "svc h0 (p + 128)"
    { have a "aligned (p + 4 * 32)" { apply aligned_far; assumption }
      have e "p + 4 * 32 = p + 128" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s156 "svc h0 (p + 156)"
    { have a "aligned (p + 4 * 39)" { apply aligned_far; assumption }
      have e "p + 4 * 39 = p + 156" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have s164 "svc h0 (p + 164)"
    { have a "aligned (p + 4 * 41)" { apply aligned_far; assumption }
      have e "p + 4 * 41 = p + 164" { arith }
      unfold_at a [e]
      unfold [svc_def, word_def, add_assoc]; split { assumption } { simp } }
  have sz "size (keep_code @SOFF@) = 168" { simp [keep_code_def, size_def] }
  have env "keep_env R W p (p + served_size) @SOFF@ (p + @SOFF@) (r 31) (\a b s k y s2. ?o s0 u u2. (!i. i < 1048576 ==> (s:num -> num) i = s0 i) /\ (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ program_ensures a b 1048576 o 1048576 s0 u u2 k) (\s. !i. i < 1048576 ==> (s:num -> num) i = 0) (\s. !a b o. a < 1048576 ==> program_requires a b 1048576 o 1048576 (s:num -> num)) h0"
    { apply keep_arena_env "R" "W" "p" "p + served_size" "@SOFF@" "p + @SOFF@" "r 31" "@NEED@" "program_ensures" "program_requires" "\s. !i. i < 1048576 ==> (s:num -> num) i = 0" "h0" >> { assumption | arith |
        { apply installed_within { apply keep_installed >> assumption } { arith } { rewrite [sz]; arith } } |
        { apply wadd_plus; arith } |
        { apply program_next } |
        { intro; apply program_next "a" "b" "o" "s" "u" "u2" "k" >> assumption } |
        { apply program_again "R" "W" "h0" "p" >> { assumption | arith } } } }
  have k "!s2 t2. treaches R W (Mach r z c p h0 nf vf) Quiet s2 t2 ==> kept_state (\a b s k y s2. ?o s0 u u2. (!i. i < 1048576 ==> (s:num -> num) i = s0 i) /\ (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ program_ensures a b 1048576 o 1048576 s0 u u2 k) (\s. !i. i < 1048576 ==> (s:num -> num) i = 0) t2"
    { apply keep_traces "R" "W" "p" "p + served_size" "@SOFF@" "p + @SOFF@" "r 31" "\a b s k y s2. ?o s0 u u2. (!i. i < 1048576 ==> (s:num -> num) i = s0 i) /\ (!i. i < 1048576 ==> (y:num -> num) i = u i) /\ (!i. i < 1048576 ==> (s2:num -> num) i = u2 i) /\ program_ensures a b 1048576 o 1048576 s0 u u2 k" "\s. !i. i < 1048576 ==> (s:num -> num) i = 0" "\s. !a b o. a < 1048576 ==> program_requires a b 1048576 o 1048576 (s:num -> num)" "h0" "r" "z" "c" >> { assumption | { intro; apply zero; assumption } | { intro; apply program_first >> { assumption | { intro; apply zero; assumption } } } | { simp []; intro; apply zero; assumption } | simp } }
  apply k "s2" "t2"; assumption
qed
