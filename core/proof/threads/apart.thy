theorem update_off: !(M:num -> 'a) k x t. ~(t = k) ==> UPDATE M k x t = M t
proof intro; simp [UPDATE_def, h1] qed

theorem last_grow: !M n x k q p. k <= n ==> last M k q p ==> last (UPDATE M (n + 1) x) k q p
proof
  intro; unfold_at h2 [last_def]; unfold [last_def]; split
  { cases h2 { left; assumption } { right; have e "UPDATE M (n + 1) x p = M p" { apply update_off; arith }; rewrite [e]; split >> assumption } }
  { intro; have e "UPDATE M (n + 1) x t = M t" { apply update_off; arith }; unfold_at h6 [e]; have no "~spans (M t) q" { apply h3; assumption }; absurd }
qed

theorem newest_grow: !M h n x k q. k <= n ==> newest (UPDATE M (n + 1) x) h k q = newest M h k q
proof
  intro; obtain "?p. last M k q p" { apply last_some }
  have a "last (UPDATE M (n + 1) x) k q p" { apply last_grow >> assumption }
  have b "newest M h k q = (if p = 0 then h q else carries (M p) q)" { apply newest_is; assumption }
  have c "newest (UPDATE M (n + 1) x) h k q = (if p = 0 then h q else carries (UPDATE M (n + 1) x p) q)" { apply newest_is; assumption }
  rewrite [b, c]; cases "p = 0" { simp }
  { unfold_at h2 [last_def]; have e "UPDATE M (n + 1) x p = M p" { apply update_off; cases h2 >> arith }; rewrite [e] }
qed

theorem tied_other: !f act R W h z i M n a v x. tied f act R W h z i M n a v ==>
  (!q. spans x q ==> ~own R W q) ==> ~(writer x = i) ==> tied f act R W h z i (UPDATE M (n + 1) x) (n + 1) a v
proof
  intro; unfold_at h1 [tied_def]; unfold [tied_def]; conjs
  { assumption } { assumption } { arith } { assumption }
  { intro; have s "seen a q <= n" { apply h11; assumption }
    have l "later z (seen a q) <= n" { apply later_most >> assumption }
    have e "newest (UPDATE M (n + 1) x) h (later z (seen a q)) q = newest M h (later z (seen a q)) q" { apply newest_grow; assumption }
    rewrite [e]; apply h7; assumption }
  { exists "g"; split >> assumption }
  { intro; note w h10 "t"; have b "t <= n" { cases w; assumption }; have e "UPDATE M (n + 1) x t = M t" { apply update_off; arith }
    rewrite [e]; split { arith } { cases w; assumption } }
  { intro; have s "seen a q <= n" { apply h11; assumption }; arith }
  { intro; by_cases "t = n + 1"
    { unfold_at h17 [h18, update_at]; have no "~own R W q" { apply h2; assumption }; absurd }
    { have e "UPDATE M (n + 1) x t = M t" { apply update_off; assumption }; unfold_at h17 [e]; rewrite [e]; apply h12 >> { assumption | arith } } }
  { intro; by_cases "t = n + 1"
    { unfold_at h16 [h17, update_at]; absurd }
    { have e "UPDATE M (n + 1) x t = M t" { apply update_off; assumption }; unfold_at h16 [e]; apply h13 >> { assumption | arith } } }
qed

theorem tied_promise: !f act R W h z i M n a b v L. tied f act R W h z i M n a v ==>
  intends i a M n b L ==> tied f act R W h z i L (n + 1) b v
proof
  intro; unfold_at h1 [tied_def]; unfold_at h2 [intends_def]; unfold [tied_def]; conjs
  { rewrite [h15]; assumption } { rewrite [h16]; assumption } { arith } { rewrite [h13]; assumption }
  { intro; have s "seen a q <= n" { apply h10; assumption }
    have l "later z (seen a q) <= n" { apply later_most >> assumption }
    have e "newest (UPDATE M (n + 1) (Note i D m)) h (later z (seen a q)) q = newest M h (later z (seen a q)) q" { apply newest_grow; assumption }
    rewrite [h2, h14, e]; apply h6; assumption }
  { exists "g"; split >> assumption }
  { intro; by_cases "t = n + 1"
    { split { arith } { rewrite [h2, h22, update_at, writer_def] } }
    { have o "owed a t" { unfold_at h21 [h20]; cases h21 { assumption } { absurd } }
      note w h9 "t"; have b "t <= n" { cases w; assumption }; have e "UPDATE M (n + 1) (Note i D m) t = M t" { apply update_off; assumption }
      rewrite [h2, e]; split { arith } { cases w; assumption } } }
  { intro; have s "seen a q <= n" { apply h10; assumption }; rewrite [h14]; arith }
  { intro; by_cases "t = n + 1"
    { rewrite [h2, h25, update_at, writer_def]; split { simp } { left; rewrite [h20]; right; simp } }
    { have e "UPDATE M (n + 1) (Note i D m) t = M t" { apply update_off; assumption }; unfold_at h24 [h2, e]
      have k "writer (M t) = i /\ (owed a t \/ t <= seen a q)" { apply h11 >> { assumption | arith } }
      rewrite [h2, e, h14, h20]; split { cases k; assumption }
      { have k2 "owed a t \/ t <= seen a q" { cases k; assumption }; by_cases "owed a t" { left; left; assumption } { right; cases k2 >> { absurd | assumption } } } } }
  { intro; by_cases "t = n + 1"
    { left; rewrite [h20]; right; assumption }
    { have e "UPDATE M (n + 1) (Note i D m) t = M t" { apply update_off; assumption }; unfold_at h23 [h2, e]
      have k "owed a t \/ t <= wpast a" { apply h12 >> { assumption | arith } }
      by_cases "owed a t" { left; rewrite [h20]; left; assumption } { right; rewrite [h18]; cases k >> { absurd | assumption } } } }
qed

theorem plain_owed: !f h i M n a b t. plain f h i M n a b ==> owed b t ==> owed a t
proof intro; unfold_at h1 [plain_def]; unfold_at h2 [h7]; assumption qed

theorem tied_bound: !f act R W h z i M n a v t. tied f act R W h z i M n a v ==> owed a t ==> t <= n /\ writer (M t) = i
proof intro; unfold_at h1 [tied_def]; apply h9; assumption qed

theorem ahead: !f act h i b M n c N k. alone f act h i b M n c N k ==> (!p. act p = Quiet \/ act p = Rest) ==> (!t. ~owed c t) ==>
  (!t. owed b t ==> t <= n) ==> !t q. owed b t ==> spans (M t) q ==> seen b q < t
proof
  intro; by_cases "seen b q < t" >> { assumption |
    { have low "t <= n" { apply h4; assumption }
      have up "t <= seen b q" { arith }
      have all "!t q. t <= n ==> owed b t ==> spans (M t) q ==> t <= seen b q ==> owed c t" { apply gone_alone "f" "act" "h" "i" "b" "M" "n" "c" "N" "k" >> assumption }
      have o "owed c t" { apply all "t" "q" >> assumption }
      have no "~owed c t" { apply h3 }; absurd } }
qed

theorem alone_both: !f act h i a M n c N k. alone f act h i a M n c N k ==> alone f act h i a M n c N k /\
  ((!p. act p = Quiet \/ act p = Rest) ==> (!t. ~owed c t) ==>
   !R W z v. tied f act R W h z i M n a v ==> !t q. owed a t ==> spans (M t) q ==> W q)
proof
  apply alone_induct
  { intro; split { apply alone_rule1 } { intro; have no "~owed a t" { apply h2 }; absurd } }
  { intro; cases h2; split { apply alone_rule2 "f" "act" "h" "i" "a" "M" "n" "b" "L" "l" >> assumption }
    { intro; unfold_at h1 [moves_def]; have k "act (counter (core a)) = Quiet \/ act (counter (core a)) = Rest" { apply h4 }
      cases k
      { unfold_at h1 [h9, does_def]
        have low "!t. owed b t ==> t <= n" { intro; have o "owed a t'" { apply plain_owed "f" "h" "i" "M" "n" "a" "b" >> assumption }; note w tied_bound "f" "act" "R" "W" "h" "z" "i" "M" "n" "a" "v" "t'"; cases w; assumption }
        have tail "alone f act h i b M n c N k" { unfold_at h2 [h10, h11]; assumption }
        have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { apply ahead "f" "act" "h" "i" "b" "M" "n" "c" "N" "k" >> assumption }
        have both "tied f act R W h z i M n b (step v f R W) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> W q)" { apply tied_plain >> assumption }
        have ih "!R W z v. tied f act R W h z i L l b v ==> (!t q. owed b t ==> spans (L t) q ==> W q)" { apply h3 >> assumption }
        have ih2 "!t q. owed b t ==> spans (L t) q ==> W q" { apply ih "R" "W" "z" "step v f R W"; rewrite [h10, h11]; cases both; assumption }
        by_cases "owed b t" { apply ih2 "t" "q" { assumption } { rewrite [h10]; assumption } }
        { have rest "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> W q" { cases both; assumption }; apply rest "t" "q" >> assumption } }
      { unfold_at h1 [h9, does_def]; absurd } } }
  { intro; cases h2; split { apply alone_rule3 "f" "act" "h" "i" "a" "M" "n" "b" "L" >> assumption }
    { intro; have g "tied f act R W h z i L (n + 1) b v" { apply tied_promise "f" "act" "R" "W" "h" "z" "i" "M" "n" "a" >> assumption }
      have ih "!R W z v. tied f act R W h z i L (n + 1) b v ==> (!t q. owed b t ==> spans (L t) q ==> W q)" { apply h3 >> assumption }
      have ih2 "!t q. owed b t ==> spans (L t) q ==> W q" { apply ih "R" "W" "z" "v"; assumption }
      note w tied_bound "f" "act" "R" "W" "h" "z" "i" "M" "n" "a" "v" "t"; have low "t <= n" { cases w; assumption }
      unfold_at h1 [intends_def]
      have e "L t = M t" { rewrite [h1]; apply update_off; arith }
      apply ih2 "t" "q" { rewrite [h16]; left; assumption } { rewrite [e]; assumption } } }
qed

define unshared c (R:num -> num -> bool) (W:num -> num -> bool) =
  !i j q. i < c ==> j < c ==> ~(i = j) ==> W i q ==> ~R j q /\ ~W j q;

theorem unshared_own: !c R W i j q. unshared c R W ==> i < c ==> j < c ==> ~(i = j) ==> W i q ==> ~own (R j) (W j) q
proof
  intro; unfold_at h1 [unshared_def]; have n "~R (j:num) q /\ ~W j q" { apply h1 "i" >> assumption }; cases n; unfold_at h6 [own_def]; cases h6 >> absurd
qed

define extends c (W:num -> num -> bool) M n N k =
  (n <= k /\ (!t. t <= n ==> N t = (M:num -> note) t) /\
   (!t q. n < t ==> t <= k ==> spans (N t) q ==> ?i. i < c /\ W i q));

theorem extends_same: !c W M n. extends c W M n M n
proof intro; unfold [extends_def]; conjs { arith } { intro; simp } { intro; arith } qed

theorem extends_note: !c W M n x N k i. i < c ==> (!q. spans x q ==> W i q) ==>
  extends c W (UPDATE M (n + 1) x) (n + 1) N k ==> extends c W M n N k
proof
  intro; unfold_at h3 [extends_def]; unfold [extends_def]; conjs
  { arith }
  { intro; have e "N t = UPDATE M (n + 1) x t" { apply h4; arith }; have e2 "UPDATE M (n + 1) x t = M t" { apply update_off; arith }; rewrite [e, e2] }
  { intro; by_cases "t = n + 1"
    { have e "N (n + 1) = UPDATE M (n + 1) x (n + 1)" { apply h4; arith }; unfold_at h8 [h9, e, update_at]
      exists "i"; split { assumption } { apply h2; assumption } }
    { apply h5 "t" "q" >> { assumption | arith } } }
qed

theorem late_tied: !f act h c X M n Y N k. late f act h c X M n Y N k ==>
  (!p. act p = Quiet \/ act p = Rest) ==> !R W. unshared c R W ==> !z v.
  (!i. i < c ==> tied f act (R i) (W i) h (z i) i M n (X i) (v i)) ==>
  extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)
proof
  apply late_induct
  { intro; split { apply extends_same }; exists "v"; intro; split { apply reaches_rule1 } { apply h3; assumption } }
  { intro; have own_tie "tied f act (R i) (W i) h (z i) i M n (X i) (v i)" { apply h7; assumption }
    unfold_at h2 [moves_def]; have kd "act (counter (core (X (i:num)))) = Quiet \/ act (counter (core (X i))) = Rest" { apply h5 }
    cases kd
    { unfold_at h2 [h8, does_def]; unfold_at h3 [honest_def, h9, h10]
      have low "!t. owed b t ==> t <= n" { intro; have o "owed (X (i:num)) t" { apply plain_owed "f" "h" "i" "M" "n" "X i" "b" >> assumption }; note w tied_bound "f" "act" "R i" "W i" "h" "z i" "i" "M" "n" "X i" "v i" "t"; cases w; assumption }
      have K "!t q. owed b t ==> spans (M t) q ==> seen b q < t" { apply ahead "f" "act" "h" "i" "b" "M" "n" "b'" "N'" "k'" >> assumption }
      have both "tied f act (R i) (W i) h (z i) i M n b (step (v i) f (R i) (W i)) /\ (!t q. owed (X i) t ==> ~owed b t ==> spans (M t) q ==> W i q)" { apply tied_plain >> assumption }
      cases both
      have ih "!R W. unshared c R W ==> (!z v. (!i'. i' < c ==> tied f act (R i') (W i') h (z i') i' L l (UPDATE X i b i') (v i')) ==> extends c W L l N k /\ (?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)))" { apply h4; assumption }
      have ih2 "!z v. (!i'. i' < c ==> tied f act (R i') (W i') h (z i') i' L l (UPDATE X i b i') (v i')) ==> extends c W L l N k /\ (?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i))" { apply ih; assumption }
      have all "!j. j < c ==> tied f act (R j) (W j) h (z j) j L l (UPDATE X i b j) (UPDATE v i (step (v i) f (R i) (W i)) j)"
      { intro; rewrite [h9, h10]; by_cases "j = i" { rewrite [h15]; simp [update_at]; assumption }
        { have e1 "UPDATE X i b j = X j" { apply update_off; assumption }
          have e2 "UPDATE v i (step (v i) f (R i) (W i)) j = v j" { apply update_off; assumption }
          rewrite [e1, e2]; apply h7; assumption } }
      have pair "extends c W L l N k /\ (?u. !i'. i' < c ==> reaches f (R i') (W i') (UPDATE v i (step (v i) f (R i) (W i)) i') (u i') /\ tied f act (R i') (W i') h (z i') i' N k (Y i') (u i'))" { apply ih2 "z" "UPDATE v i (step (v i) f (R i) (W i))"; assumption }
      have pe "extends c W M n N k" { cases pair; unfold_at h14 [h9, h10]; assumption }
      split { assumption }
      obtain "?u. !i'. i' < c ==> reaches f (R i') (W i') (UPDATE v i (step (v i) f (R i) (W i)) i') (u i') /\ tied f act (R i') (W i') h (z i') i' N k (Y i') (u i')" { cases pair; exists "u"; assumption }
      exists "u"; intro; note w h14 "i'"; split
      { by_cases "i' = i" { rewrite [h16]; apply reaches_rule2; have r "reaches f (R i') (W i') (UPDATE v i (step (v i) f (R i) (W i)) i') (u i')" { cases w; assumption }; unfold_at r [h16, update_at]; assumption }
        { have e2 "UPDATE v i (step (v i) f (R i) (W i)) i' = v i'" { apply update_off; assumption }; have r "reaches f (R i') (W i') (UPDATE v i (step (v i) f (R i) (W i)) i') (u i')" { cases w; assumption }; unfold_at r [e2]; assumption } }
      { cases w; assumption } }
    { unfold_at h2 [h8, does_def]; absurd } }
  { intro; have own_tie "tied f act (R i) (W i) h (z i) i M n (X i) (v i)" { apply h7; assumption }
    have new "tied f act (R i) (W i) h (z i) i L (n + 1) b (v i)" { apply tied_promise "f" "act" "R i" "W i" "h" "z i" "i" "M" "n" "X i" >> assumption }
    unfold_at h2 [intends_def]; unfold_at h3 [honest_def]
    have two "alone f act h i b L (n + 1) b' N' k' /\ ((!p. act p = Quiet \/ act p = Rest) ==> (!t. ~owed b' t) ==> !R W z v. tied f act R W h z i L (n + 1) b v ==> !t q. owed b t ==> spans (L t) q ==> W q)" { apply alone_both; assumption }
    cases two
    have in1 "!R W z v. tied f act R W h z i L (n + 1) b v ==> !t q. owed b t ==> spans (L t) q ==> W q" { apply h17 >> assumption }
    have in2 "!t q. owed b t ==> spans (L t) q ==> W i q" { apply in1 "R i" "W i" "z i" "v i"; assumption }
    have mine "!q. (D:num -> bool) q ==> W (i:num) q" { intro; apply in2 "n + 1" "q" { rewrite [h15]; right; simp } { rewrite [h2]; simp [update_at, spans_def]; assumption } }
    have ih "!R W. unshared c R W ==> (!z v. (!i'. i' < c ==> tied f act (R i') (W i') h (z i') i' L (n + 1) (UPDATE X i b i') (v i')) ==> extends c W L (n + 1) N k /\ (?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)))" { apply h4; assumption }
    have ih2 "!z v. (!i'. i' < c ==> tied f act (R i') (W i') h (z i') i' L (n + 1) (UPDATE X i b i') (v i')) ==> extends c W L (n + 1) N k /\ (?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i))" { apply ih; assumption }
    have all "!i'. i' < c ==> tied f act (R i') (W i') h (z i') i' L (n + 1) (UPDATE X i b i') (v i')"
    { intro; by_cases "i' = i" { rewrite [h19, update_at]; assumption }
    { have e1 "UPDATE X i b i' = X i'" { apply update_off; assumption }
      rewrite [e1, h2]; apply tied_other { apply h7; assumption }
      { intro; unfold_at h20 [spans_def]; have m "W (i:num) q" { apply mine; assumption }
        have ne "~(i = i')" { intro; have s "i' = i" { rewrite [h22] }; absurd }
        have no "~own (R (i':num)) (W i') q" { apply unshared_own "c" "R" "W" "i" >> assumption }; absurd }
      { rewrite [writer_def]; intro; have s "i' = i" { rewrite [h20] }; absurd } } }
    have pair "extends c W L (n + 1) N k /\ (?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i))" { apply ih2; assumption }
    split
    { have pe "extends c W L (n + 1) N k" { cases pair; assumption }
      unfold_at pe [h2]; apply extends_note "c" "W" "M" "n" "Note i D m" "N" "k" "i" { assumption } { rewrite [spans_def]; assumption } { assumption } }
    { cases pair; exists "u"; assumption } }
qed
