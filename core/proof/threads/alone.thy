theorem gone_plain: !f h i M n a b t q. plain f h i M n a b ==> owed a t ==> spans (M t) q ==> t <= seen a q ==> owed b t /\ t <= seen b q
proof
  intro; unfold_at h1 [plain_def]
  split
  { rewrite [h9]; split { assumption }
    { intro
      note w h6 "q'"; unfold_at w [h11]
      have same "q = q'" { unfold_at h3 [h12]; assumption }
      have less "seen a q < t" { rewrite [same]; assumption }
      arith } }
  { cases "asks_write f (core a) q"
    { note w h6 "q"; cases w; arith }
    { cases "asks_read f (core a) q"
      { note w h5 "q"; cases w; arith }
      { have u "seen b q = seen a q" { apply h7; assumption }; rewrite [u]; assumption } } }
qed

theorem gone_alone: !f act h i a M n c N k. alone f act h i a M n c N k ==>
  (!p. act p = Quiet \/ act p = Rest) ==>
  !t q. t <= n ==> owed a t ==> spans (M t) q ==> t <= seen a q ==> owed c t
proof
  apply alone_induct
  { intro; assumption }
  { intro; unfold_at h1 [moves_def]; have k "act (counter (core a)) = Quiet \/ act (counter (core a)) = Rest" { apply h3 }; cases k
    { unfold_at h1 [h8, does_def]
      have both "owed b t /\ t <= seen b q" { apply gone_plain "f" "h" "i" "M" "n" "a" >> assumption }
      cases both
      have next "!t q. t <= l ==> owed b t ==> spans (L t) q ==> t <= seen b q ==> owed c t" { apply h2; assumption }
      unfold_at next [h9, h10]
      apply h13 "t" "q" >> assumption }
    { unfold_at h1 [h8, does_def]; absurd } }
  { intro; unfold_at h1 [intends_def]
    have next "!t q. t <= n + 1 ==> owed b t ==> spans (L t) q ==> t <= seen b q ==> owed c t" { apply h2; assumption }
    have off "~(t = n + 1)" { arith }
    have same "L t = M t" { rewrite [h1]; simp [UPDATE_def, off] }
    apply next "t" "q" >> { arith | { rewrite [h15]; left; assumption } | { rewrite [same]; assumption } | { rewrite [h9]; assumption } } }
qed
