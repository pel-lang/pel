theorem pack_sub_branch: !d k off q t f R W v z c p m nf vf post.
  f p = Ext (AddI 1 1 1 d d k) ==> f (p + 4) = Bhs off ==>
  WADD (p + 4) off = q ==> p + 8 < WORD ==> d < 31 ==> k < WORD ==>
  v d = t ==> t < WORD ==>
  (k <= t ==> !z c nf vf. returns f R W (Mach (UPDATE v d (DIFF t k)) z c q m nf vf) post) ==>
  (t < k ==> !x z c nf vf. returns f R W (Mach (UPDATE v d x) z c (p + 8) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have first "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have next "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have own "agetsp 1 v d = t"
  { have read "MOD t WORD = t" { apply within_word; assumption }
    simp [agetsp_def, alim_def, h7, read] }
  have dest "~(d = 31)" { arith }
  have small "MOD k WORD = k" { apply within_word; assumption }
  have sum "asum 1 1 t k T = t + DIFF WORD k"
  { unfold [asum_def, anot_def]; simp [alim_def, small]; diffs; arith }
  have carry "(WORD <= t + DIFF WORD k) = (k <= t)"
  { have span "WORD = k + DIFF WORD k" { apply diff_spec; arith }
    split >> intro >> arith }
  apply enter "Ext (AddI 1 1 1 d d k)" { assumption }
  rewrite [go_def, ago_def, own, aadd_def, first]
  simp [aput_def, alim_def, sum, dest, carry]
  apply enter "Bhs off" { assumption }
  rewrite [go_def, h3, next]
  cases "k <= t"
  { have diff "WSUB t k = DIFF t k" { apply checked_sub >> assumption }
    unfold_at diff [WSUB_def]
    have value "MOD (t + DIFF WORD k) WORD = DIFF t k" { assumption }
    simp [value]; apply h9; assumption }
  { simp; apply h10; arith }
qed

theorem pack_advance: !f R W v z c p m nf vf post q t.
  f p = Ext (AddI 1 1 1 1 1 64) ==> f (p + 4) = Bhs 18446744073709551372 ==>
  q + 240 = p ==> p + 8 < WORD ==> v 1 = t ==> t < WORD ==>
  (64 <= t ==> !z c nf vf. returns f R W (Mach (UPDATE v 1 (DIFF t 64)) z c q m nf vf) post) ==>
  (t < 64 ==> !x z c nf vf. returns f R W (Mach (UPDATE v 1 x) z c (p + 8) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  have back "WADD (p + 4) 18446744073709551372 = q"
  { unfold [WADD_def]
    apply arith_mod "p + 4 + 18446744073709551372" "WORD" "1" "q"
    { rewrite [WORD_def]; arith } { arith } }
  apply pack_sub_branch "1" "64" "18446744073709551372" "q" "t" >> { assumption | { simp [WORD_def] } }
qed
