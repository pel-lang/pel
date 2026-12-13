evaluate atomic_machine atomic_made = lse_image program_machine
  [lse_image_def, lse_ldar_def, lse_prefix_def, lse_suffix_def, lse_casal_def, lse_leave_def, program_machine_def];

evaluate atomic_size atomic_sized = blen atomic_machine [atomic_machine_def];

theorem atomic_requires: lse_total pel_main_requires
proof
  unfold [lse_total_def, pel_main_requires_def]; intro; { simp | arith [WORD_def] | auto 80 [] }
qed

theorem atomic_machine_code: !R W h p r z c nf vf schedule.
  loaded atomic_machine h p /\ aligned p /\ p + atomic_size < WORD /\
  (!q. p <= q /\ q < p + atomic_size ==> R q /\ ~W q) /\
  fine r h /\ stack R W r @STACK@ /\
  lse_owner R W (r 0) (r 31) @STACK@ /\ lse_schedule schedule ==>
  lse_runs schedule R W (r 0) (Mach r z c p h nf vf) (lse_post @STACK@ pel_main_ensures r h)
proof
  intro
  have n "atomic_size = 92 + program_size" { simp [atomic_size_def, program_size_def] }
  have code "loaded (lse_image program_machine) h p" { rewrite [atomic_made]; assumption }
  have ro "untouched W p (p + 92 + program_size)"
    { unfold [untouched_def]; intro
      have rw "R q /\ ~W q" { apply h4 >> { assumption | rewrite [n]; arith } }
      cases rw; apply h13; assumption }
  have body "lse_function program_machine program_size @NEED@ pel_main_requires pel_main_ensures"
    { unfold [lse_function_def]; intro; apply program_machine_code >> assumption }
  have total "lse_total pel_main_requires" { apply atomic_requires }
  have sz "blen program_machine = program_size" { apply program_sized }
  note run lse_linked "program_machine" "program_size" "@NEED@" "pel_main_requires" "pel_main_ensures"
  unfold_at h3 [n]; simp_at run []
  apply h9 >> assumption
qed
