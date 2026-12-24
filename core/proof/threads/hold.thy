define held (O:num -> bool) (z:num -> num) i M (n:num) h a v =
  (shed v = shed (core a) /\
   (!q. O q ==> z q <= rfloor a /\ z q <= wfloor a /\ z q <= n /\ seen a q <= n /\ memory v q = newest M h (later (z q) (seen a q)) q) /\
   (!t. owed a t ==> t <= n /\ writer (M t) = i) /\
   (!t q. O q ==> z q < t ==> t <= n ==> spans (M t) q ==> writer (M t) = i /\ (owed a t \/ t <= seen a q)));

theorem held_floor: !O z i M n h a v q. held O z i M n h a v ==> O q ==> z q <= rfloor a /\ z q <= wfloor a /\ z q <= n
proof intro; unfold_at h1 [held_def]; note w h3 "q"; cases w; conjs >> assumption qed

theorem held_seen: !O z i M n h a v q. held O z i M n h a v ==> O q ==> seen a q <= n
proof intro; unfold_at h1 [held_def]; note w h3 "q"; cases w; assumption qed

theorem held_memory: !O z i M n h a v q. held O z i M n h a v ==> O q ==> memory v q = newest M h (later (z q) (seen a q)) q
proof intro; unfold_at h1 [held_def]; note w h3 "q"; cases w; assumption qed

theorem held_owed: !O z i M n h a v t. held O z i M n h a v ==> owed a t ==> t <= n /\ writer (M t) = i
proof intro; unfold_at h1 [held_def]; apply h4; assumption qed

theorem held_notes: !O z i M n h a v t q. held O z i M n h a v ==> O q ==> z q < t ==> t <= n ==> spans (M t) q ==>
  writer (M t) = i /\ (owed a t \/ t <= seen a q)
proof intro; unfold_at h1 [held_def]; apply h8 >> assumption qed

theorem held_reads: !O z i M n h a b v at q. held O z i M n h a v ==>
  (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==>
  O q ==> at q <= seen b q ==> may_read M n (rfloor a) (seen a) at q ==>
  (owed a (at q) ==> owed b (at q)) ==> at q <= later (z q) (seen a q)
proof
  intro; by_cases "at q <= later (z q) (seen a q)" >> { assumption |
    { note l later_left "z q" "seen a q"; note r later_right "z q" "seen a q"
      unfold_at h5 [may_read_def]; cases h5
      { arith }
      { have k "writer (M (at q)) = i /\ (owed a (at q) \/ at q <= seen a q)" { apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> { assumption | arith } }
        have k2 "owed a (at q) \/ at q <= seen a q" { cases k; assumption }; cases k2
        { have o "owed b (at q)" { apply h6; assumption }; have no "seen b q < at q" { apply h2 >> assumption }; arith }
        { arith } } } }
qed

theorem held_less: !O P z i M n h a v. held O z i M n h a v ==> (!q. P q ==> O q) ==> held P z i M n h a v
proof
  intro; have t0 "held O z i M n h a v" { assumption }; unfold_at h1 [held_def]; unfold [held_def]; conjs
  { assumption } { intro; apply h3; apply h2; assumption } { assumption }
  { intro; apply h5 >> { assumption | { apply h2; assumption } } }
qed

theorem held_plain: !f R W h z i M n a b v.
  held (own R W) z i M n h a v ==> plain f h i M n a b ==>
  (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==> ~(step v f R W = v) ==>
  held (own R W) z i M n h b (step v f R W) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> W q)
proof
  intro; unfold_at h2 [plain_def]
  have shv "shed v = shed (core a)" { unfold_at h1 [held_def]; assumption }
  have e "placed_on (core a) (memory v) = v" { apply placed_same; rewrite [shv] }
  have go2 "~(step (placed_on (core a) (memory v)) f R W = placed_on (core a) (memory v))" { rewrite [e]; assumption }
  have inR "!q. asks_read f (core a) q ==> R q" { intro; apply asked_read "f" "core a" "memory v" "R" "W" >> assumption }
  have inW "!q. asks_write f (core a) q ==> W q" { intro; apply asked_write "f" "core a" "memory v" "R" "W" >> assumption }
  have same "step v f R W = step v f anywhere anywhere"
  { have c1 "covers R R" { apply covers_same }; have c2 "covers W W" { apply covers_same }
    have g "step (placed_on (core a) (memory v)) f R W = step (placed_on (core a) (memory v)) f anywhere anywhere" { apply step_grant "f" "core a" "memory v" "memory v" "R" "W" >> assumption }
    unfold_at g [e]; assumption }
  have ownR "!q. asks_read f (core a) q ==> own R W q" { intro; apply own_left; apply inR; assumption }
  have look "!q. asks_read f (core a) q ==> at q <= later (z q) (seen a q)"
  { intro; note w h5 "q"; have w1 "at q <= seen b q" { cases w; assumption }; have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }
    have o "own R W q" { apply ownR; assumption }
    have k "owed a (at q) ==> owed b (at q)" { intro; rewrite [h9]; split { assumption } { intro; have no "~asks_write f (core a) q'" { apply step_side "f" "core a" "q"; assumption }; absurd } }
    apply held_reads "own R W" "z" "i" "M" "n" "h" "a" "b" "v" >> assumption }
  have val "!q. asks_read f (core a) q ==> sight M h at q = memory v q"
  { intro; note w h5 "q"; have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }
    have o "own R W q" { apply ownR; assumption }
    have up "at q <= later (z q) (seen a q)" { apply look; assumption }
    have sn "seen a q <= n" { apply held_seen "own R W" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "own R W" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have l "last M (later (z q) (seen a q)) q (at q)" { cases fl; apply read_last "M" "n" >> assumption }
    have m "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "own R W" "z" "i" "M" "n" >> assumption }
    have nw "newest M h (later (z q) (seen a q)) q = (if at q = 0 then h q else carries (M (at q)) q)" { apply newest_is; assumption }
    rewrite [m, nw]; unfold [sight_def] }
  have bare "shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) = shed (step v f anywhere anywhere)"
  { have g "shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) = shed (step (placed_on (core a) (memory v)) f anywhere anywhere)" { apply step_local; assumption }
    unfold_at g [e]; assumption }
  have still "!q. own R W q ==> ~asks_write f (core a) q ==> later (z q) (seen b q) = later (z q) (seen a q)"
  { intro; by_cases "asks_read f (core a) q"
    { note w h5 "q"; have o "seen b q = seen a q \/ seen b q = at q" { cases w; assumption }; have up "seen a q <= seen b q" { cases w; assumption }
      have l "at q <= later (z q) (seen a q)" { apply look; assumption }
      by_cases "seen b q = seen a q" { rewrite [h13] }
      { have o2 "seen b q = at q" { cases o >> { absurd | assumption } }; apply later_same { assumption } { rewrite [o2]; assumption } } }
    { have u "seen b q = seen a q" { apply h7 >> assumption }; rewrite [u] } }
  have rise "!q. seen a q <= seen b q"
  { intro; by_cases "asks_write f (core a) q"
    { note w h6 "q"; have w4 "seen a q < to q" { cases w; assumption }; have w5 "seen b q = to q" { cases w; assumption }; arith }
    { by_cases "asks_read f (core a) q" { note w h5 "q"; cases w; assumption } { have u "seen b q = seen a q" { apply h7 >> assumption }; rewrite [u]; arith } } }
  have done "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> asks_write f (core a) q /\ to q = t"
  { intro; by_cases "?q. asks_write f (core a) q /\ to q = t"
    { cases h13; note w h6 "q'"; have w2 "spans (M (to q')) = (\x. x = q')" { cases w; assumption }; unfold_at w2 [h14]; unfold_at h12 [h15]; rewrite [h12]; split >> assumption }
    { have yes "owed b t" { rewrite [h9]; split >> assumption }; absurd } }
  have less "!t. owed b t ==> owed a t" { intro; unfold_at h10 [h9]; assumption }
  unfold_at h8 [rises_def]
  split
  { unfold [held_def]; conjs
    { rewrite [same, h2, shed_twice, bare] }
    { intro
      have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "own R W" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      have sn "seen a q <= n" { apply held_seen "own R W" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "own R W" "z" "i" "M" "n" >> assumption }
      cases fl; conjs { arith } { arith } { assumption }
      { by_cases "asks_write f (core a) q"
        { note w h6 "q"; have w5 "seen b q = to q" { cases w; assumption }; have w1 "owed a (to q)" { cases w; assumption }
          have b1 "to q <= n /\ writer (M (to q)) = i" { apply held_owed "own R W" "z" "i" "M" "n" "h" "a" "v"; assumption }; rewrite [w5]; cases b1; assumption }
        { by_cases "asks_read f (core a) q"
          { note w h5 "q"; have o "seen b q = seen a q \/ seen b q = at q" { cases w; assumption }
            have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }; unfold_at w2 [may_read_def]
            have an "at q <= n" { cases h20 >> arith }; cases o >> arith }
          { have u "seen b q = seen a q" { apply h7 >> assumption }; rewrite [u]; assumption } } }
      { rewrite [same]; by_cases "asks_write f (core a) q"
        { note w h6 "q"
          have w1 "owed a (to q)" { cases w; assumption }
          have w2 "spans (M (to q)) = (\x. x = q)" { cases w; assumption }
          have w3 "carries (M (to q)) q = memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q" { cases w; assumption }
          have w4 "wfloor a < to q" { cases w; assumption }
          have w5 "seen b q = to q" { cases w; assumption }
          have o "memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q = memory (step (placed_on (core a) (memory v)) f anywhere anywhere) q" { apply step_over; assumption }
          unfold_at o [e]
          have up "z q <= to q" { arith }
          have at_it "last M (to q) q (to q)" { unfold [last_def]; split { right; split { arith } { simp [w2] } } { intro; arith } }
          have nw "newest M h (to q) q = (if to q = 0 then h q else carries (M (to q)) q)" { apply newest_is; assumption }
          have nz "~(to q = 0)" { arith }
          have lu "later (z q) (to q) = to q" { apply later_up; assumption }
          have o3 "memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q = memory (step v f anywhere anywhere) q" { assumption }
          rewrite [w5, lu, nw]; simp [nz, w3, o3] }
        { have l "later (z q) (seen b q) = later (z q) (seen a q)" { apply still; assumption }
          have k "memory (step (placed_on (core a) (memory v)) f anywhere anywhere) q = memory v q" { apply step_quiet; assumption }
          unfold_at k [e]
          have k2 "memory (step v f anywhere anywhere) q = memory v q" { assumption }
          rewrite [l, k2, mm] } } }
    { intro; apply held_owed "own R W" "z" "i" "M" "n" "h" "a" "v" { assumption } { apply less; assumption } }
    { intro; have w "writer (M t) = i /\ (owed a t \/ t <= seen a q)" { apply held_notes "own R W" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      note r rise "q"; split { cases w; assumption }
      { by_cases "owed b t" { left; assumption }
        { right; have o "owed a t \/ t <= seen a q" { cases w; assumption }; cases o
          { note d done "t" "q"; cases d; note y h6 "q"; have x1 "seen b q = to q" { cases y; assumption }; arith }
          { arith } } } } }
  { intro; note d done "t" "q"; apply inW; cases d; assumption }
qed

theorem held_grow: !O z i M n h a v x. held O z i M n h a v ==> (!q. spans x q ==> ~O q) ==>
  held O z i (UPDATE M (n + 1) x) (n + 1) h a v
proof
  intro; have t0 "held O z i M n h a v" { assumption }
  unfold_at h1 [held_def]; unfold [held_def]; conjs
  { assumption }
  { intro; note w h3 "q"; have g "later (z q) (seen a q) <= n" { cases w; apply later_most >> assumption }
    have nw "newest (UPDATE M (n + 1) x) h (later (z q) (seen a q)) q = newest M h (later (z q) (seen a q)) q" { apply newest_grow; assumption }
    rewrite [nw]; cases w; conjs >> { assumption | arith } }
  { intro; note b h4 "t"; have off "~(t = n + 1)" { cases b; arith }
    have u "UPDATE M (n + 1) x t = M t" { apply update_off; assumption }; rewrite [u]; cases b; conjs >> { assumption | arith } }
  { intro; by_cases "t = n + 1"
    { have s "spans x q" { unfold_at h9 [h10, update_at]; assumption }; have no "~O q" { apply h2; assumption }; absurd }
    { have u "UPDATE M (n + 1) x t = M t" { apply update_off; assumption }; unfold_at h9 [u]; rewrite [u]
      have le "t <= n" { arith }; apply h5 >> assumption } }
qed

theorem held_promise: !O z i M n h a b v L. held O z i M n h a v ==> intends i a M n b L ==>
  held O z i L (n + 1) h b v
proof
  intro; have t0 "held O z i M n h a v" { assumption }
  unfold_at h2 [intends_def]
  have cc "core b = core a" { assumption }
  have ss "seen b = seen a" { assumption }
  have rr "rfloor b = rfloor a" { assumption }
  have ww "wfloor b = wfloor a" { assumption }
  have oo "owed b = (\t. owed a t \/ t = n + 1)" { assumption }
  have ll "L = UPDATE M (n + 1) (Note i D m)" { assumption }
  unfold_at h1 [held_def]; unfold [held_def]; conjs
  { rewrite [cc]; assumption }
  { intro; have fl "z q <= rfloor a /\ z q <= wfloor a /\ z q <= n" { apply held_floor "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have sn "seen a q <= n" { apply held_seen "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "O" "z" "i" "M" "n" >> assumption }
    cases fl
    have g "later (z q) (seen a q) <= n" { apply later_most >> assumption }
    have nw "newest (UPDATE M (n + 1) (Note i D m)) h (later (z q) (seen a q)) q = newest M h (later (z q) (seen a q)) q" { apply newest_grow; assumption }
    rewrite [rr, ww, ss, ll, nw]; conjs >> { assumption | arith } }
  { intro; by_cases "t = n + 1"
    { rewrite [ll]; split { arith } { rewrite [h15, update_at, writer_def] } }
    { have o "owed a t" { unfold_at h14 [oo]; cases h14 { assumption } { absurd } }
      have w "t <= n /\ writer (M t) = i" { apply held_owed "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      have e "UPDATE M (n + 1) (Note i D m) t = M t" { apply update_off; assumption }
      rewrite [ll, e]; cases w; split { arith } { assumption } } }
  { intro; by_cases "t = n + 1"
    { split { rewrite [ll, h18, update_at, writer_def] } { left; rewrite [oo]; right; assumption } }
    { have e "UPDATE M (n + 1) (Note i D m) t = M t" { apply update_off; assumption }; unfold_at h17 [ll, e]
      have le "t <= n" { arith }
      have k "writer (M t) = i /\ (owed a t \/ t <= seen a q)" { apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
      rewrite [ll, e, ss, oo]; split { cases k; assumption }
      { have k2 "owed a t \/ t <= seen a q" { cases k; assumption }; by_cases "owed a t" { left; left; assumption } { right; cases k2 >> { absurd | assumption } } } } }
qed

theorem held_moves: !O z x i M n h a v. held O z i M n h a v ==>
  (!q. O q ==> z q <= x q /\ x q <= rfloor a /\ x q <= wfloor a /\ x q <= n) ==>
  (!t q. O q ==> z q < t ==> t <= x q ==> spans (M t) q ==> t <= seen a q) ==>
  held O x i M n h a v
proof
  intro; have t0 "held O z i M n h a v" { assumption }
  unfold_at h1 [held_def]; unfold [held_def]; conjs
  { assumption }
  { intro; have w "z q <= x q /\ x q <= rfloor a /\ x q <= wfloor a /\ x q <= n" { apply h2; assumption }
    have sn "seen a q <= n" { apply held_seen "O" "z" "i" "M" "n" "h" "a" "v" >> assumption }
    have mm "memory v q = newest M h (later (z q) (seen a q)) q" { apply held_memory "O" "z" "i" "M" "n" >> assumption }
    cases w; conjs { assumption } { assumption } { assumption } { assumption }
    { have nw "newest M h (later (x q) (seen a q)) q = newest M h (later (z q) (seen a q)) q"
      { apply newest_same
        { apply later_most { note r later_left "x q" "seen a q"; arith } { apply later_right } }
        { intro; note l1 later_left "z q" "seen a q"; note l2 later_right "z q" "seen a q"
          have c "t <= x q \/ t <= seen a q" { apply later_or; assumption }
          cases c
          { have k "t <= seen a q" { apply h3 >> { assumption | arith } }; arith }
          { arith } } }
      rewrite [mm, nw] } }
  { assumption }
  { intro; have w "z q <= x q /\ x q <= rfloor a /\ x q <= wfloor a /\ x q <= n" { apply h2; assumption }
    cases w; apply held_notes "O" "z" "i" "M" "n" "h" "a" "v" >> { assumption | arith } }
qed
