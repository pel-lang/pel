  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; unfold [go_def]
    cases "r x2 + r x3 + x0 < WORD /\ (!q. r x2 + r x3 <= q /\ q < r x2 + r x3 + x0 ==> (W:num -> bool) q)"
    { have out "~(r x2 + r x3 <= q /\ q < r x2 + r x3 + x0)"
        { intro; have yes "(W:num -> bool) q" { apply h3 >> assumption }; absurd }
      simp [splice_def] }
    { simp } }
  { intro; simp }
