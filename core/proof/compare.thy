theorem compare_word: !x k. x < WORD ==> k < 4096 ==>
  (MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)
proof
  intro
  have limit "alim 1 = WORD" { simp [alim_def] }
  have own "MOD x WORD = x" { apply within_word; assumption }
  have small "MOD k WORD = k" { apply within_word; simp [WORD_def]; arith }
  have big "WORD = 18446744073709551616" { simp [WORD_def] }
  have flip "asum 1 1 (MOD x WORD) k T = x + DIFF WORD k"
  { unfold [asum_def, anot_def]; rewrite [limit, own, small, select_yes, select_no]; { arith | { diffs; arith } | { rewrite [big]; diffs; arith } } }
  rewrite [limit]; rewrite [flip]
  cases "k <= x"
  { have wrap "WSUB x k = DIFF x k" { apply checked_sub >> assumption }
    unfold_at wrap [WSUB_def]
    have wrap "MOD (x + DIFF WORD k) WORD = DIFF x k" { assumption }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
  { have wrap "MOD (x + DIFF WORD k) WORD = x + DIFF WORD k" { apply within_word; { arith | { diffs; arith } } }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
qed

theorem compare_small: !k n x q f R W r z c p h nf vf P.
  f p = Ext (AddI 1 1 1 31 n k) ==> r n = x ==> x < WORD ==> k < 4096 ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = k) (k <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)" { apply compare_word >> assumption }
  cases both
  have same "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0) = (x = k)" { assumption }
  have more "(alim 1 <= asum 1 1 (MOD x (alim 1)) k T) = (k <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have own "r n = x" { assumption }
  apply enter "Ext (AddI 1 1 1 31 n k)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, agetsp_def, own, same, more, pc]
  simp; assumption
qed

theorem word_top: !x. x < WORD ==> x <= 18446744073709551615
proof
  intro; unfold_at h1 [WORD_def]; arith
qed
