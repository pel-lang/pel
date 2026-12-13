evaluate region_machine region_made = join region_stub (join vm_machine program_machine)
  [region_stub_def, vm_machine_def, program_machine_def];

evaluate region_size region_sized = blen region_machine [region_machine_def];

theorem region_requires: !s n m x.
  region_bounds s n m x ==> pel_main_requires s n m x
proof
  intro; unfold_at h1 [region_bounds_def, region_limit_def]
  unfold [pel_main_requires_def]; { { arith [WORD_def] } | { simp } | { auto 100 [] } }
qed

theorem region_result: !s n m x u v.
  region_bounds s n m x /\ sq_len u = sq_len s /\ pel_main_ensures s n m x u v ==> v < 18446744073709551615
proof
  intro; unfold_at h1 [region_bounds_def, region_limit_def]
  unfold_at h3 [pel_main_ensures_def]; arith [WORD_def]
qed

theorem region_machine_code: !R W h p r z c nf vf a n t.
  loaded region_machine h p /\ aligned p /\ p + region_size < WORD /\
  (!q. p <= q /\ q < p + region_size ==> R q /\ ~W q) /\
  fine r h /\ stack R W r @NEED@ /\ region_owner R W (r 0) (r 31) @NEED@ h a n ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping a n t) (region_post R W @NEED@ pel_main_ensures r h a n t)
proof
  intro
  have total "region_size = 276 + program_size" { simp [region_size_def, program_size_def] }
  have gate "region_interface pel_main_requires pel_main_ensures"
    { unfold [region_interface_def]; split { apply region_requires } { apply region_result } }
  have proc "region_function program_machine program_size @NEED@ pel_main_requires pel_main_ensures"
    { unfold [region_function_def]; intro; apply program_machine_code >> assumption }
  have ld "loaded (join region_stub (join vm_machine program_machine)) h p" { rewrite [region_made]; assumption }
  apply region_linked "program_machine" "program_size" "@NEED@" "pel_main_requires" "pel_main_ensures" >> { assumption |
    apply program_sized | { unfold_at h3 [total]; assumption } | { unfold_at h4 [total]; assumption } }
qed
