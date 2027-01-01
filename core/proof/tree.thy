
theorem select_contract: tree_guaranteed body ==> request body
proof
  intro
  unfold_at h1 [tree_guaranteed_def, certified_def]
  unfold_at h1 [conforms_def]
  unfold [request_def, conforms_def]; intro
  have allowed "admitted R W r h" { assumption }
  unfold_at allowed [admitted_def]
  have accepted "tree_admitted R W r h" { unfold [tree_admitted_def]; conjs >> assumption }
  obtain "?u. reaches (within p (p + extent body) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ tree_expected r h u /\ promises 16 tree_laws r h u"
  { apply h1 >> assumption }
  exists "u"; split { assumption }; split { assumption }
  have result "promises 16 tree_laws r h u" { assumption }
  unfold_at result [promises_def, tree_laws_def]
  unfold [expected_def, promises_def, agreed_def]
  exists "v"; exists "m"; conjs >> assumption
qed

theorem exact_image: request body
proof
  apply select_contract
  note facts tree_source_valid
  unfold_at facts [tree_definition_ok_def, tree_offered_def]
  have offers "!image. tree_request image ==> tree_guaranteed image" { assumption }
  apply offers; apply tree_exact_image
qed
