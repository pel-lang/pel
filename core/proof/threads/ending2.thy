theorem newest_put: !M h n i D g. newest (UPDATE M (n + 1) (Note i D g)) h (n + 1) = (\q. if D q then g q else newest M h n q)
proof
  intro; ext; have at_new "UPDATE M (n + 1) (Note i D g) (n + 1) = Note i D g" { rewrite [update_at] }
  by_cases "D (x:num)"
  { have dx "D (x:num)" { assumption }
    have l "last (UPDATE M (n + 1) (Note i D g)) (n + 1) x (n + 1)" { unfold [last_def]; split { right; split { arith } { rewrite [at_new, spans_def]; assumption } } { intro; arith } }
    have e "newest (UPDATE M (n + 1) (Note i D g)) h (n + 1) x = (if n + 1 = 0 then h x else carries (UPDATE M (n + 1) (Note i D g) (n + 1)) x)" { apply newest_is; assumption }
    have nz "~(n + 1 = 0)" { arith }
    rewrite [e, at_new, carries_def]; simp [nz, dx] }
  { have dx "~D (x:num)" { assumption }
    have e1 "newest (UPDATE M (n + 1) (Note i D g)) h (n + 1) x = newest (UPDATE M (n + 1) (Note i D g)) h n x"
    { apply newest_same { arith } { intro; intro; have tn "t = n + 1" { arith }; have z "spans (UPDATE M (n + 1) (Note i D g) t) x" { assumption }; unfold_at z [tn, at_new, spans_def]; absurd } }
    have e2 "newest (UPDATE M (n + 1) (Note i D g)) h n x = newest M h n x" { apply newest_before; intro; apply update_off; arith }
    rewrite [e1, e2]; simp [dx] }
qed

theorem way_last: !f act h c p m i t x P v. i < c ==> act (counter (p i)) = Last 8 T t x ==> bank (p i) x = P ==> cell_ok 8 P ==>
  aget 1 (bank (p i)) t = v ==>
  way f act h c (UPDATE p i (pass (p i))) (\q. if cell 8 P q then store 8 (\x. 0) P v q else m q) ==> way f act h c p m
proof
  intro; apply way_move "f" "act" "h" "c" "p" "m" "i" "pass (p i)" "\q. if cell 8 P q then store 8 (\x. 0) P v q else m q" { assumption }
  { intro; unfold_at h7 [good_def]; have r "calm_at (X i) n /\ core (X i) = p i" { apply h7; assumption }; cases r
    have ce "core (X i) = p i" { assumption }; have ne "newest M h n = m" { assumption }; have aq "act (counter (p i)) = Last 8 T t x" { assumption }
    have bp "bank (p i) x = P" { assumption }; have av "aget 1 (bank (p i)) t = v" { assumption }
    have cm "calm_at (X i) n" { assumption }; unfold_at cm [calm_at_def]
    have se "!q. seen (X i) q <= n" { assumption }
    exists "Self (pass (p i)) (\q. spot 8 P q (n + 1) (seen (X i) q)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (n + 1) (n + 1) (owed (X i))"
    exists "UPDATE M (n + 1) (Note i (cell 8 P) (store 8 (\x. 0) P v))"; exists "n + 1"; conjs
    { unfold [moves_def]; rewrite [ce, aq]; unfold [does_def, store_last_def]; exists "n + 1"; rewrite [ce, bp, av, core_def]; conjs
      { assumption }
      { unfold [lands_def]; rewrite [seen_def, wpast_def, strong_def]; conjs { arith } { intro; note k se "q"; arith } { arith } { intro; simp } { intro; conjs >> arith } }
      { unfold [leaves_def]; simp; exists "store 8 (\x. 0) P v"; conjs { unfold [puts_def]; intro; simp } { simp } { rewrite [owed_def] } }
      { simp }
      { unfold [rises_def]; rewrite [rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> arith } }
    { arith }
    { unfold [calm_at_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { assumption | arith | { intro; note k se "q"; unfold [spot_def]; by_cases "cell 8 P q" { simp [h18]; arith } { simp [h18]; arith } } } }
    { rewrite [core_def] }
    { rewrite [newest_put, ne] } }
  { assumption }
qed

theorem store_some: !f h i L k a q0 v u. (!t. owed a t <=> t = k) ==> (!q. seen a q < k) ==> rfloor a < k ==> wfloor a < k ==>
  rpast a <= k ==> wpast a <= k ==> strong a <= k ==> spans (L k) = (\x. x = q0) ==> carries (L k) q0 = v ==>
  (!q. asks_write f (core a) q <=> q = q0) ==> (!g. memory (step (placed_on (core a) g) f anywhere anywhere) q0 = v) ==>
  (!g. shed (step (placed_on (core a) g) f anywhere anywhere) = u) ==> ?b. plain f h i L k a b /\ calm_at b k /\ core b = u
proof
  intro; have ow "!t. owed a t <=> t = k" { assumption }; have se "!q. seen a q < k" { assumption }
  have wq "!q. asks_write f (core a) q <=> q = q0" { assumption }
  have mv "!g. memory (step (placed_on (core a) g) f anywhere anywhere) q0 = v" { assumption }
  have su "!g. shed (step (placed_on (core a) g) f anywhere anywhere) = u" { assumption }
  have sp "spans (L k) = (\x. x = q0)" { assumption }; have cv "carries (L k) q0 = v" { assumption }
  have yes "asks_write f (core a) q0" { rewrite [wq] }
  exists "Self u (\q. if q = q0 then k else seen a q) (rfloor a) (wfloor a) k k (strong a) (\t. owed a t /\ ~(?q. asks_write f (core a) q /\ k = t))"; conjs
  { unfold [plain_def]; exists "\q. 0"; exists "\q. k"; conjs
    { rewrite [core_def, su] }
    { intro; have no "~asks_write f (core a) q0" { apply step_side "f" "core a" "q"; assumption }; absurd }
    { intro; have aw "asks_write f (core a) q" { assumption }; unfold_at aw [wq]; have qq "q = q0" { assumption }; rewrite [qq, sp, cv, mv, wpast_def, seen_def]; conjs >> { simp | assumption | arith | { rewrite [ow] } | { apply se } } }
    { intro; have nq "~(q = q0)" { intro; have aw "asks_write f (core a) q" { rewrite [wq]; assumption }; absurd }; rewrite [seen_def]; simp [nq] }
    { unfold [rises_def]; rewrite [rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> arith }
    { rewrite [owed_def] } }
  { unfold [calm_at_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { arith | { intro; note s1 se "q"; by_cases "q = q0" { simp [h13]; arith } { simp [h13]; arith } } |
    { intro; have o "owed a t" { assumption }; unfold_at o [ow]; have no "~(?q. asks_write f (core a) q /\ k = t)" { assumption }; have ex "?q. asks_write f (core a) q /\ k = t" { exists "q0"; split { assumption } { arith } }; absurd } } }
  { rewrite [core_def] }
qed

theorem update_twice: !(X:num -> self) i a b. UPDATE (UPDATE X i a) i b = UPDATE X i b
proof intro; ext; unfold [UPDATE_def]; by_cases "x = i" { simp [h1] } { simp [h1] } qed

theorem way_store: !f act h c p m i q0 v u. i < c ==> act (counter (p i)) = Quiet ==> (!q. asks_write f (p i) q <=> q = q0) ==>
  (!g. memory (step (placed_on (p i) g) f anywhere anywhere) q0 = v) ==> (!g. shed (step (placed_on (p i) g) f anywhere anywhere) = u) ==>
  way f act h c (UPDATE p i u) (UPDATE m q0 v) ==> way f act h c p m
proof
  intro; unfold_at h6 [way_def]; unfold [way_def]; intro
  have gd "good X M n h c p m" { assumption }; have gd2 "good X M n h c p m" { assumption }; unfold_at gd2 [good_def]
  have r "calm_at (X i) n /\ core (X i) = p i" { have g "!i. i < c ==> calm_at (X i) n /\ core (X i) = p i" { assumption }; apply g; assumption }; cases r
  have ce "core (X i) = p i" { assumption }; have ne "newest M h n = m" { assumption }; have aq "act (counter (p i)) = Quiet" { assumption }
  have cm "calm_at (X i) n" { assumption }; unfold_at cm [calm_at_def]
  have se "!q. seen (X i) q <= n" { assumption }; have fr "!t. ~owed (X i) t" { assumption }
  have it "intends i (X i) M n (Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)) (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v)))"
  { unfold [intends_def]; exists "\x. x = q0" "\x. v"; simp [ce, core_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def, owed_def] }
  obtain "?b. plain f h i (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1) (Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)) b /\ calm_at b (n + 1) /\ core b = u"
  { apply store_some "f" "h" "i" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n + 1" "Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)" "q0" "v" "u"
    { intro; rewrite [owed_def]; split { intro; cases h19 { have no "~owed (X i) t" { apply fr }; absurd } { assumption } } { intro; right; assumption } }
    { intro; rewrite [seen_def]; note k se "q"; arith }
    { rewrite [rfloor_def]; arith } { rewrite [wfloor_def]; arith } { rewrite [rpast_def]; arith } { rewrite [wpast_def]; arith } { rewrite [strong_def]; arith }
    { rewrite [update_at, spans_def] } { rewrite [update_at, carries_def] }
    { rewrite [core_def]; assumption } { rewrite [core_def]; assumption } { rewrite [core_def]; assumption } }
  have pb "plain f h i (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1) (Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)) b" { assumption }
  have cb "calm_at b (n + 1)" { assumption }
  have mo "!o. moves o f act h i (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1) (Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)) b (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1)"
  { intro; unfold [moves_def]; rewrite [core_def, aq]; unfold [does_def]; conjs { assumption } { simp } { simp } }
  have nw "newest (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) h (n + 1) = UPDATE m q0 v" { rewrite [newest_put, ne]; ext; unfold [UPDATE_def]; simp }
  have g2 "good (UPDATE X i b) (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1) h c (UPDATE p i u) (UPDATE m q0 v)"
  { apply good_step "X" "M" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n" "n + 1" "h" "c" "p" "m" { assumption } { arith } { assumption } { assumption } { assumption } }
  have ar "arrives f act h c (UPDATE X i b) (UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))) (n + 1)" { apply h6; assumption }; unfold_at ar [arrives_def]
  unfold [arrives_def]; exists "Y"; exists "N"; exists "k"; split
  { apply late_rule3 "f" "act" "h" "c" "X" "M" "n" "i" "Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" { assumption } { assumption }
    { unfold [honest_def]; exists "b"; exists "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))"; exists "n + 1"; split
      { apply alone_rule2 "f" "act" "h" "i" "Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1)" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n + 1" "b" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n + 1" { apply mo } { apply alone_rule1 } }
      { unfold_at cb [calm_at_def]; assumption } }
    { apply late_rule2 "f" "act" "h" "c" "UPDATE X i (Self (p i) (seen (X i)) (rfloor (X i)) (wfloor (X i)) (rpast (X i)) (wpast (X i)) (strong (X i)) (\t. owed (X i) t \/ t = n + 1))" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n + 1" "i" "b" "UPDATE M (n + 1) (Note i (\x. x = q0) (\x. v))" "n + 1" { assumption }
      { rewrite [update_at]; apply mo } { apply calm_honest; assumption } { rewrite [update_twice]; assumption } } }
  { assumption }
qed
