theorem relax_registers: !input law image.
  complete 16 input law image ==> complete 18 input law image
proof
  intro; unfold_at h1 [complete_def, certified_def]
  have lift "!r h t. promises 16 law r h t ==> promises 18 law r h t"
  { intro; apply forward_result "law" "r" "r" "16" "18" >> { assumption | arith | { intro; simp } | { intro; assumption } } }
  unfold [complete_def]; split { assumption }
  unfold [certified_def]; split
  { unfold_at h2 [conforms_def]
    unfold [conforms_def]; intro
    obtain "?u. reaches (within p (p + extent image) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ T /\ promises 16 law r h u"
    { apply h2 >> assumption }
    exists "u"; conjs >> { assumption | simp | { apply lift; assumption } } }
  intro
  have valid "runs R W (Mach r z c p h nf vf) t /\ T /\ promises 16 law r h t"
  { apply h3 >> assumption }
  cases valid; conjs >> { assumption | simp | { apply lift; assumption } }
qed
