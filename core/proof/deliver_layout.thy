theorem delivered_layout: layouts guaranteed
proof
  note facts source_valid
  unfold_at facts [definition_ok_def, offered_def]
  have offers "!image. request image ==> guaranteed image" { assumption }
  note checked exact_image
  unfold_at checked [layouts_def]
  unfold [layouts_def]; intro
  apply offers; apply h3 >> assumption
qed
