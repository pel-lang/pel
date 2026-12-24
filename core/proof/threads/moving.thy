define freshest M n = \q. @p. last M n q p;

theorem freshest_is: !M n q. last M n q (freshest M n q)
proof intro; unfold [freshest_def]; note w last_some "M" "q" "n"; cases w; use select_ax "\p. last M n q p" "p"; assumption qed

theorem freshest_read: !M n floor old q. may_read M n floor old (freshest M n) q
proof
  intro; note l freshest_is "M" "n" "q"; unfold_at l [last_def]; unfold [may_read_def]; split { assumption }
  { intro; have no "~spans (M t) q" { apply h2; assumption }; absurd }
qed

theorem plain_some: !f h i M n a to.
  (!q. asks_write f (core a) q ==> owed a (to q) /\ spans (M (to q)) = (\x. x = q) /\
     carries (M (to q)) q = memory (step (placed_on (core a) (sight M h (freshest M n))) f anywhere anywhere) q /\
     wfloor a < to q /\ seen a q < to q /\ to q <= n) ==>
  ?b. plain f h i M n a b /\ core b = shed (step (placed_on (core a) (sight M h (freshest M n))) f anywhere anywhere)
proof
  intro
  exists "Self (shed (step (placed_on (core a) (sight M h (freshest M n))) f anywhere anywhere)) (\q. if asks_write f (core a) q then to q else if asks_read f (core a) q then later (seen a q) (freshest M n q) else seen a q) (rfloor a) (wfloor a) (later n (rpast a)) (later n (wpast a)) (strong a) (\t. owed a t /\ ~(?q. asks_write f (core a) q /\ to q = t))"
  split { unfold [plain_def]; exists "freshest M n" "to"; conjs
    { rewrite [core_def] }
    { intro; have no "~asks_write f (core a) q" { apply step_side "f" "core a" "q"; assumption }
      note l later_left "seen a q" "freshest M n q"; note r later_right "seen a q" "freshest M n q"
      have low "freshest M n q <= n" { note x freshest_is "M" "n" "q"; unfold_at x [last_def]; cases h3 >> arith }
      note big later_left "n" "rpast a"
      rewrite [seen_def, rpast_def]; simp [no, h2]; conjs
      { apply freshest_read } { intro; arith } { unfold [later_def]; by_cases "seen a q <= freshest M n q" { right; simp [h3] } { left; simp [h3] } } }
    { intro; note w h1 "q"; note big later_left "n" "wpast a"; rewrite [seen_def, wpast_def]; simp [h2]; cases w; conjs >> { assumption | arith } }
    { intro; rewrite [seen_def]; simp [h2, h3] }
    { unfold [rises_def]; rewrite [rfloor_def, wfloor_def, rpast_def, wpast_def, strong_def]; conjs >> { arith | { apply later_right } } }
    { rewrite [owed_def] } }
  { rewrite [core_def] }
qed

theorem promise_some: !i a M n D m. ?b. intends i a M n b (UPDATE M (n + 1) (Note i D m)) /\ owed b (n + 1)
proof
  intro; exists "Self (core a) (seen a) (rfloor a) (wfloor a) (rpast a) (wpast a) (strong a) (\t. owed a t \/ t = n + 1)"
  split { unfold [intends_def]; exists "D" "m"; simp } { simp }
qed
