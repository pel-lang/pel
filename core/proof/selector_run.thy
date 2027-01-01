define selector_words m a p i = pack_words (unpack_words
  (count_low m 4112 158782817667724909582135624279842383188 325796146621045775713516282589746 158798437896437949597794739394448947062)
  (count_high m 4112 158782817667724909582135624279842383188 325796146621045775713516282589746 158798437896437949597794739394448947062)
  (load 16 a (p + i)) (load 16 a (p + i + 16)) (load 16 a (p + i + 32)) (load 16 a (p + i + 48)));

theorem selector_unpack: !keep f h p i x y.
  (!r. r < 64 ==> h (p + i + r) < 256) ==>
  (!t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    DIFF (f (i + 8 * t + j)) (f (i + 8 * t)) < 8 /\
    unpack_digit (if t < 4 then x else y) (MOD t 4) (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = j) ==>
  !t j. t < 8 ==> j < 8 ==> keep (i + 8 * t + j) ==>
    vbyte (pack_words (unpack_words x y
      (load 16 h (p + i)) (load 16 h (p + i + 16)) (load 16 h (p + i + 32)) (load 16 h (p + i + 48))) t)
      (DIFF (f (i + 8 * t + j)) (f (i + 8 * t))) = h (p + i + 8 * t + j)
proof
  intro; unfold [pack_words_def]
  apply unpack_words64 "x" "y" "load 16 h (p + i)" "load 16 h (p + i + 16)" "load 16 h (p + i + 32)" "load 16 h (p + i + 48)" "keep"
  { apply unpack_windows; assumption } { assumption } { assumption } { assumption } { assumption }
qed

theorem selector_mix64: !edit h p n keep f a i k m.
  pack_rank f keep n ==> pack_state edit h p n keep f a i k ==>
  i + 64 <= n ==> f (i + 64) + 8 <= f n ==>
  (!r. r < 64 ==> h (p + i + r) < 256) ==> drop_masks (\r. keep (i + r)) m ==>
  (!x. x < 256 ==> edit x < 256) ==>
  pack_state edit h p n keep f (pack_stores 8 a p i f (selector_words m (\j. edit (a j)) p i)) (i + 64) (f (i + 64)) /\
  (!q. q < p + k \/ p + f (i + 56) + 8 <= q ==> pack_stores 8 a p i f (selector_words m (\j. edit (a j)) p i) q = a q)
proof
  intro
  have old "!r. r < 64 ==> a (p + i + r) = h (p + i + r)"
  { apply pack_unread64 "edit" "h" "p" "n" "keep" "f" "a" "i" "k" >> assumption }
  have bound "!r. r < 64 ==> edit (a (p + i + r)) < 256"
  { intro; note same old "r"; rewrite [same]; apply h7; apply h5; assumption }
  use selector_lanes "f" "keep" "n" "i" "m"
  apply pack_store64 { assumption } { assumption } { assumption } { assumption }
  intro
  have same "h (p + i + 8 * t + j) = a (p + i + 8 * t + j)"
  { have at "p + i + 8 * t + j = p + i + (8 * t + j)" { arith }
    have inside "8 * t + j < 64" { arith }
    note equal old "8 * t + j"; rewrite [at, equal] }
  unfold [selector_words_def]; rewrite [same]
  apply selector_unpack "keep" "f" "\j. edit (a j)" >> assumption
qed

theorem selector_no_write: !edit h p n keep f a i k.
  pack_rank f keep n ==> pack_state edit h p n keep f a i k ==>
  i + 64 <= n ==> f (i + 64) = k \/ (f (i + 64) = k + 64 /\ k = i /\ edit = pack_plain) ==>
  pack_state edit h p n keep f a (i + 64) (f (i + 64))
proof
  intro
  have start "k = f i" { unfold_at h2 [pack_state_def]; assumption }
  have bounded "f (i + 64) <= i + 64" { apply pack_limit "f" "keep" "n" >> assumption }
  have tail "f (i + 64) <= f n /\ f n + (i + 64) <= f (i + 64) + n"
  { apply pack_bounds "n" "f" "keep" "n" { assumption } { assumption } { arith } }
  have end "k + DIFF (f (i + 64)) k = f (i + 64)" { cases h4 { diffs; arith } { cases h4; diffs; arith } }
  cases tail
  apply pack_tile "edit" "h" "p" "n" "keep" "f" "a" "i" "k" "64" "DIFF (f (i + 64)) k"
  { assumption } { assumption } { assumption } { arith } { arith } { arith }
  { intro; cases h4
    { have row "f i <= f j /\ f j + i <= f i + j" { apply pack_bounds "j" "f" "keep" "n" >> { assumption | arith } }
      have live "f j < f (i + 64)" { apply pack_strict "f" "keep" "n" >> assumption }
      cases row; arith }
    { cases h4
      have full "f j + i = k + j" { apply pack_full_rank "f" "keep" "n" >> assumption }
      have at "f j = j" { arith }
      have plain "edit = pack_plain" { assumption }; rewrite [at, plain, pack_plain_def] } }
  { intro; simp }
qed

define selector_run edit m a p i k f =
  if selector_counts m = 0 then a else
  if selector_counts m = 578721382704613384 then
    (if k = i /\ edit = pack_plain then a else pack_store_pairs a (p + k) (\t. load 16 (\j. edit (a j)) (p + i + 16 * t)))
  else pack_stores 8 a p i f (selector_words m (\j. edit (a j)) p i);

theorem selector_run64: !edit h p n keep f a i k m.
  pack_rank f keep n ==> pack_state edit h p n keep f a i k ==>
  i + 64 <= n ==> f (i + 64) + 8 <= f n ==>
  (!r. r < 64 ==> h (p + i + r) < 256) ==> drop_masks (\r. keep (i + r)) m ==>
  (!x. x < 256 ==> edit x < 256) ==>
  pack_state edit h p n keep f (selector_run edit m a p i k f) (i + 64) (f (i + 64))
proof
  intro; use selector_extremes "f" "keep" "n" "i" "m"
  have start "k = f i" { unfold_at h2 [pack_state_def]; assumption }
  unfold [selector_run_def]; rewrite [h8, h9]
  cases "f (i + 64) = f i"
  { have empty "(f (i + 64) = f i) = T" { simp }
    rewrite [empty, select_yes]
    apply selector_no_write "edit" "h" "p" "n" "keep" "f" "a" "i" "k"
    { assumption } { assumption } { assumption } { left; arith } }
  { have some "(f (i + 64) = f i) = F" { simp }; rewrite [some, select_no]
    cases "f (i + 64) = f i + 64"
    { have full "(f (i + 64) = f i + 64) = T" { simp }; rewrite [full, select_yes]
      cases "k = i /\ edit = pack_plain"
      { have place "(k = i /\ edit = pack_plain) = T" { clear start; simp }
        rewrite [place, select_yes]
        apply selector_no_write "edit" "h" "p" "n" "keep" "f" "a" "i" "k"
        { assumption } { assumption } { assumption } { right; conjs >> { assumption | arith } } }
      { have next "f (i + 64) = k + 64" { arith }
        have loaded "!t. t < 4 ==> load 16 (\j. edit (a j)) (p + i + 16 * t) = load 16 (\j. edit (a j)) (p + i + 16 * t)" { simp }
        use pack_full64_loads "edit" "h" "p" "n" "keep" "f" "a" "i" "k" "\t. load 16 (\j. edit (a j)) (p + i + 16 * t)"
        have away "(k = i /\ edit = pack_plain) = F" { clear start; simp }; rewrite [away, select_no, next]; assumption } }
    { have part "(f (i + 64) = f i + 64) = F" { simp }
      rewrite [part, select_no]
      use selector_mix64 "edit" "h" "p" "n" "keep" "f" "a" "i" "k" "m"; assumption } }
qed

theorem selector_outside: !edit m a p i k f keep n q.
  pack_rank f keep n ==> k = f i ==> i + 64 <= n ==>
  q < p + k \/ p + i + 64 <= q ==> selector_run edit m a p i k f q = a q
proof
  intro
  have limit "f i <= i" { apply pack_limit "f" "keep" "n" { assumption } { arith } }
  have pair "!v. pack_store_pairs a (p + k) v q = a q"
  { intro; apply pack_pairs_outside; cases h4 { left; assumption } { right; arith } }
  have group "!w. pack_stores 8 a p i f w q = a q"
  { intro; apply pack_stores_outside; intro
    have span "f i <= f (i + 8 * t) /\ f (i + 8 * t) + i <= f i + (i + 8 * t)"
    { apply pack_bounds "i + 8 * t" "f" "keep" "n" { assumption } { arith } { arith } }
    cases span; cases h4 { left; arith } { right; arith } }
  clear h2; unfold [selector_run_def]
  cases "selector_counts m = 0" { simp }
  cases "selector_counts m = 578721382704613384"
  { cases "k = i /\ edit = pack_plain" >> { simp [pair] } }
  { simp [group] }
qed

theorem selector_frame: !edit h p n keep f a i k m.
  pack_rank f keep n ==> k = f i ==> i + 64 <= n ==> framed (byte_in p n) h a ==>
  framed (byte_in p n) h (selector_run edit m a p i k f)
proof
  intro; unfold [framed_def]; intro
  have away "x < p + k \/ p + i + 64 <= x"
  { cases "x < p" { left; arith }
    cases "x < p + n" { have hit "byte_in p n x" { unfold [byte_in_def]; split >> arith }; absurd }
    right; arith }
  note same selector_outside "edit" "m" "a" "p" "i" "k" "f" "keep" "n" "x"
  rewrite [same]; unfold_at h4 [framed_def]; apply h4; assumption
qed

theorem selector_step64: !edit h p n keep f a i k m.
  ordinary p n h ==> pack_rank f keep n ==> pack_state edit h p n keep f a i k ==>
  framed (byte_in p n) h a ==> i + 64 <= n ==> f (i + 64) + 8 <= f n ==>
  drop_masks (\r. keep (i + r)) m ==>
  (!x. x < 256 ==> edit x < 256) ==>
  pack_state edit h p n keep f (selector_run edit m a p i k f) (i + 64) (f (i + 64)) /\
  framed (byte_in p n) h (selector_run edit m a p i k f)
proof
  intro; split
  { apply selector_run64 { assumption } { assumption } { assumption } { assumption }
    { intro; unfold_at h1 [ordinary_def]; rewrite [add_assoc]; apply h10; arith }
    { assumption } { assumption } }
  { apply selector_frame "edit" "h" "p" "n" "keep" { assumption }
    { unfold_at h3 [pack_state_def]; assumption } { assumption } { assumption } }
qed
