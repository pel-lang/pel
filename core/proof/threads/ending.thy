define calm_at a n =
  ((!t. ~owed a t) /\ (!q. seen a q <= n) /\ rfloor a <= n /\ wfloor a <= n /\ rpast a <= n /\ wpast a <= n /\ strong a <= n);

define arrives f act h c X M n = ?Y N k. late f act h c X M n Y N k /\ act (counter (core (Y 0))) = Rest;

define good X M n h c (p:num -> mach) m = ((!i. i < c ==> calm_at (X i) n /\ core (X i) = p i) /\ newest M h n = m);

define way f act h c p m = !X M n. good X M n h c p m ==> arrives f act h c X M n;

theorem newest_sight: !M h n. sight M h (freshest M n) = newest M h n
proof intro; unfold [sight_def, newest_def, freshest_def]; simp qed

theorem calm_grow: !a n k. calm_at a n ==> n <= k ==> calm_at a k
proof
  intro; unfold_at h1 [calm_at_def]; unfold [calm_at_def]; conjs >> { assumption | { intro; have g "!q. seen a q <= n" { assumption }; note k g "q"; arith } | arith }
qed

theorem calm_honest: !f act h i a M n. calm_at a n ==> honest f act h i a M n
proof intro; unfold_at h1 [calm_at_def]; unfold [honest_def]; exists "a"; exists "M"; exists "n"; split { apply alone_rule1 } { assumption } qed

theorem good_step: !X M L n l h c p m i b u g. good X M n h c p m ==> n <= l ==> calm_at b l ==> core b = u ==> newest L h l = g ==>
  good (UPDATE X i b) L l h c (UPDATE p i u) g
proof
  intro; unfold_at h1 [good_def]; unfold [good_def]; split
  { intro; by_cases "i' = i" { have e "i' = i" { assumption }; rewrite [e, update_at, update_at]; split >> assumption }
    { have e1 "UPDATE X i b i' = X i'" { apply update_off; assumption }; have e2 "UPDATE p i u i' = p i'" { apply update_off; assumption }; rewrite [e1, e2]
      have r "calm_at (X i') n /\ core (X i') = p i'" { apply h1; assumption }; cases r; split { apply calm_grow "X i'" "n" >> assumption } { assumption } } }
  { assumption }
qed

theorem way_rest: !f act h c p m. 0 < c ==> act (counter (p 0)) = Rest ==> way f act h c p m
proof
  intro; unfold [way_def]; intro; unfold_at h3 [good_def]; have r "calm_at (X 0) n /\ core (X 0) = p 0" { apply h3; assumption }; cases r
  have e "core (X 0) = p 0" { assumption }
  unfold [arrives_def]; exists "X"; exists "M"; exists "n"; split { apply late_rule1 } { rewrite [e]; assumption }
qed

theorem way_move: !f act h c p m i u g. i < c ==>
  (!X M n. good X M n h c p m ==> ?b L l. moves F f act h i M n (X i) b L l /\ n <= l /\ calm_at b l /\ core b = u /\ newest L h l = g) ==>
  way f act h c (UPDATE p i u) g ==> way f act h c p m
proof
  intro; unfold_at h3 [way_def]; unfold [way_def]; intro
  have gd "good X M n h c p m" { assumption }
  obtain "?b L l. moves F f act h i M n (X i) b L l /\ n <= l /\ calm_at b l /\ core b = u /\ newest L h l = g" { apply h2; assumption }
  have g2 "good (UPDATE X i b) L l h c (UPDATE p i u) g" { apply good_step "X" "M" "L" "n" "l" "h" "c" "p" "m" >> assumption }
  have ar "arrives f act h c (UPDATE X i b) L l" { apply h3; assumption }; unfold_at ar [arrives_def]
  unfold [arrives_def]; exists "Y"; exists "N"; exists "k"; split
  { apply late_rule2 "f" "act" "h" "c" "X" "M" "n" "i" "b" "L" "l" { assumption } { assumption } { apply calm_honest; assumption } { assumption } }
  { assumption }
qed

theorem quiet_some: !f h i M n a. calm_at a n ==> (!q. ~asks_write f (core a) q) ==>
  ?b. plain f h i M n a b /\ calm_at b n /\ core b = shed (step (placed_on (core a) (newest M h n)) f anywhere anywhere)
proof
  intro; have cm "calm_at a n" { assumption }; unfold_at cm [calm_at_def]
  exists "Self (shed (step (placed_on (core a) (newest M h n)) f anywhere anywhere)) (\q. if asks_read f (core a) q then later (seen a q) (freshest M n q) else seen a q) (rfloor a) (wfloor a) n n (strong a) (owed a)"
  have fl "!q. freshest M n q <= n" { intro; note x freshest_is "M" "n" "q"; unfold_at x [last_def]; have z "freshest M n q = 0 \/ freshest M n q <= n /\ spans (M (freshest M n q)) q" { assumption }; cases z >> arith }
  have se "!q. seen a q <= n" { assumption }
  conjs
  { unfold [plain_def]; exists "freshest M n" "\q. 0"; conjs
    { rewrite [core_def, newest_sight] }
    { intro; note l later_left "seen a q" "freshest M n q"; note r later_right "seen a q" "freshest M n q"; note low fl "q"
      rewrite [seen_def, rpast_def]; simp [h10]; conjs >> { apply freshest_read | assumption | { intro; assumption } | { unfold [later_def]; by_cases "seen a q <= freshest M n q" { right; simp [h11] } { left; simp [h11] } } } }
    { intro; have no "~asks_write f (core a) q" { apply h2 }; absurd }
    { intro; rewrite [seen_def]; simp [h10] }
    { unfold [rises_def]; rewrite [rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> arith }
    { rewrite [owed_def]; ext; have f "asks_write f (core a) = (\q. F)" { ext; simp [h2] }; simp [f] } }
  { unfold [calm_at_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { assumption | arith | { intro; note s1 se "q"; note low fl "q"; by_cases "asks_read f (core a) q" { simp [h10]; apply later_most >> assumption } { simp [h10]; assumption } } } }
  { rewrite [core_def] }
qed

theorem way_quiet: !f act h c p m i u. i < c ==> act (counter (p i)) = Quiet ==> (!q. ~asks_write f (p i) q) ==>
  shed (step (placed_on (p i) m) f anywhere anywhere) = u ==> way f act h c (UPDATE p i u) m ==> way f act h c p m
proof
  intro; apply way_move "f" "act" "h" "c" "p" "m" "i" "u" "m" { assumption }
  { intro; unfold_at h6 [good_def]; have r "calm_at (X i) n /\ core (X i) = p i" { apply h6; assumption }; cases r
    have ce "core (X i) = p i" { assumption }; have ne "newest M h n = m" { assumption }; have aq "act (counter (p i)) = Quiet" { assumption }; have su "shed (step (placed_on (p i) m) f anywhere anywhere) = u" { assumption }
    obtain "?b. plain f h i M n (X i) b /\ calm_at b n /\ core b = shed (step (placed_on (core (X i)) (newest M h n)) f anywhere anywhere)" { apply quiet_some { assumption } { rewrite [ce]; assumption } }
    have cb "core b = shed (step (placed_on (core (X i)) (newest M h n)) f anywhere anywhere)" { assumption }
    exists "b"; exists "M"; exists "n"; conjs
    { unfold [moves_def]; rewrite [ce, aq]; unfold [does_def]; conjs { assumption } { simp } { simp } }
    { arith } { assumption } { rewrite [cb, ce, ne, su] } { assumption } }
  { assumption }
qed

theorem way_first: !f act h c p m i t x v. i < c ==> act (counter (p i)) = First 8 1 t x ==> cell_ok 8 (bank (p i) x) ==>
  load 8 m (bank (p i) x) = v ==> way f act h c (UPDATE p i (gain (p i) t v)) m ==> way f act h c p m
proof
  intro; apply way_move "f" "act" "h" "c" "p" "m" "i" "gain (p i) t v" "m" { assumption }
  { intro; unfold_at h6 [good_def]; have r "calm_at (X i) n /\ core (X i) = p i" { apply h6; assumption }; cases r
    have ce "core (X i) = p i" { assumption }; have ne "newest M h n = m" { assumption }; have aq "act (counter (p i)) = First 8 1 t x" { assumption }; have lv "load 8 m (bank (p i) x) = v" { assumption }
    have fl "!q. freshest M n q <= n" { intro; note z0 freshest_is "M" "n" "q"; unfold_at z0 [last_def]; have z "freshest M n q = 0 \/ freshest M n q <= n /\ spans (M (freshest M n q)) q" { assumption }; cases z >> arith }
    have top "!q t. t <= n ==> spans (M t) q ==> t <= freshest M n q" { intro; note z0 freshest_is "M" "n" "q"; unfold_at z0 [last_def]; have z "!t. freshest M n q < t /\ t <= n ==> ~spans (M t) q" { assumption }; by_cases "t' <= freshest M n q" { assumption } { have no "~spans (M t') q" { apply z >> { assumption | arith } }; absurd } }
    have cm "calm_at (X i) n" { assumption }; unfold_at cm [calm_at_def]
    have se "!q. seen (X i) q <= n" { assumption }
    exists "Self (gain (p i) t v) (\q. if cell 8 (bank (p i) x) q then later (seen (X i) q) (freshest M n q) else seen (X i) q) n n n (wpast (X i)) (strong (X i)) (owed (X i))"; exists "M"; exists "n"; conjs
    { unfold [moves_def]; rewrite [ce, aq]; unfold [does_def]; conjs
      { unfold [load_first_def]; exists "freshest M n"; rewrite [ce, core_def, rfloor_def, wfloor_def, owed_def, newest_sight, ne, lv]; conjs
        { unfold [looks_def]; conjs { assumption }
          { unfold [whole_def]; intro; apply top { apply fl } { assumption } }
          { intro; conjs { apply freshest_read } { intro; apply freshest_read } { intro; rewrite [rpast_def]; apply fl } } }
        { intro; unfold [bars_def]; rewrite [rfloor_def, wfloor_def]; intro; split { apply fl } { apply fl } }
        { intro; arith }
        { simp }
        { unfold [sees_def]; rewrite [seen_def]; intro; note l later_left "seen (X i) q" "freshest M n q"; note r later_right "seen (X i) q" "freshest M n q"; split
          { intro; simp [h17]; conjs >> { assumption | { unfold [later_def]; by_cases "seen (X i) q <= freshest M n q" { right; simp [h18] } { left; simp [h18] } } } }
          { intro; simp [h17] } }
        { unfold [rises_def]; rewrite [rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> arith }
        { simp } }
      { simp } { simp } }
    { arith }
    { unfold [calm_at_def]; rewrite [owed_def, seen_def, rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { assumption | arith | { intro; note s1 se "q"; note low fl "q"; by_cases "cell 8 (bank (p i) x) q" { simp [h17]; apply later_most >> assumption } { simp [h17]; assumption } } } }
    { rewrite [core_def] } { assumption } }
  { assumption }
qed
