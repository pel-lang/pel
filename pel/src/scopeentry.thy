evaluate scope_machine scope_made = join scope_stub region_machine [scope_stub_def, region_machine_def];

evaluate scope_size scope_sized = blen scope_machine [scope_machine_def];

theorem scope_machine_code: !R W h p r z c nf vf a n t.
  loaded scope_machine h p /\ aligned p /\ p + scope_size < WORD /\
  (!q. p <= q /\ q < p + scope_size ==> R q /\ ~W q) /\
  fine r h /\ stack R W r @STACK@ /\ region_owner R W (r 0) (r 31) @STACK@ h a n ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping a n t) (scope_post R W p @NEED@ @E@ r h a n t)
proof
  intro
  have total "scope_size = 68 + region_size" { simp [scope_size_def, region_size_def] }
  have stacksize "@NEED@ + 32 = @STACK@" { simp }
  have ld "loaded (join scope_stub region_machine) h p" { rewrite [scope_made]; assumption }
  apply scope_wrapper
  { unfold_at h3 [total]; unfold_at h4 [total]
    apply scope_attach "R" "W" "p" "@NEED@" "@E@" "h" "region_machine" "region_size" >>
      { assumption | apply region_sized | { intro; apply region_machine_code >> assumption } } }
  { assumption } { rewrite [stacksize]; assumption } { rewrite [stacksize]; assumption }
qed
