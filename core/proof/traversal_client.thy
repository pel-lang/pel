theorem tree_delivered: tree_guaranteed body
proof
  note facts tree_source_valid
  unfold_at facts [tree_definition_ok_def, tree_offered_def]
  have offers "!image. tree_request image ==> tree_guaranteed image" { assumption }
  apply offers; apply tree_exact_image
qed
