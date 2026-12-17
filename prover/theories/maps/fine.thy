  { intro; unfold [go_def, fines_def]; apply fine_setv { assumption }
    { intro; have pos "0 < 256" { simp }; note v div_mod "x1 + 32 * x2" "256"; arith [WORD_def] } }
  { intro; unfold [go_def, fines_def]; apply fine_setv { assumption }
    { intro; have pos "0 < 256" { simp }; note v div_mod "lanes r x1 i + lanes r x2 i" "256"; arith [WORD_def] } }
  { intro; unfold [go_def, fines_def]; apply fine_setv { assumption }
    { intro; have w255 "255 < WORD" { arith [WORD_def] }
      cases "MOD (lanes r x2 i) 256 <= MOD (lanes r x1 i) 256" >> simp } }
  { intro; unfold [go_def]
    cases "r x2 + r x3 + x0 < WORD /\ (!q. r x2 + r x3 <= q /\ q < r x2 + r x3 + x0 ==> (W:num -> bool) q)"
    { simp; unfold_at h2 [fine_def]; unfold [fine_def, splice_def]; split
      { assumption }
      { intro; cases "r x2 + r x3 <= q /\ q < r x2 + r x3 + x0"
        { have pos "0 < 256" { simp }; note v div_mod "lanes r x1 (DIFF q (r x2 + r x3))" "256"; simp }
        { simp } } }
    { simp } }
  { intro; unfold [go_def, fines_def]; apply fine_setv { assumption }
    { intro; have pos "0 < 256" { simp }; note v div_mod "r x1" "256"; arith [WORD_def] } }
