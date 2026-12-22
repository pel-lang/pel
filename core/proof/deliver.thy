theorem delivered: guaranteed body
proof
  note facts source_valid
  unfold_at facts [definition_ok_def, offered_def]
  have offers "!image. request image ==> guaranteed image" { assumption }
  apply offers; apply exact_image
qed
