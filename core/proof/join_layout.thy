theorem chain_join: !a b. regions_join a b = join a b
proof
  apply bytes_induct
  { intro; simp [regions_join_def, join_def] }
  { intro; simp [regions_join_def, join_def] }
qed

theorem chain_load: !before steps after h p.
  loaded (join before (join steps after)) h p ==>
  loaded steps h (p + extent before)
proof
  intro
  use grouped_load "before" "join steps after" "h" "p"
  use grouped_load "steps" "after" "h" "p + extent before"
  assumption
qed
