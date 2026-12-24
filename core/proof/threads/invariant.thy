define tied f act R W h z i M n a v =
  (z <= rfloor a /\ z <= wfloor a /\ z <= n /\ shed v = shed (core a) /\
   (!q. own R W q ==> memory v q = newest M h (later z (seen a q)) q) /\
   (?g. reaches f R W v g /\ act (counter g) = Rest) /\
   (!t. owed a t ==> t <= n /\ writer (M t) = i) /\
   (!q. own R W q ==> seen a q <= n) /\
   (!t q. own R W q ==> z < t ==> t <= n ==> spans (M t) q ==> writer (M t) = i /\ (owed a t \/ t <= seen a q)) /\
   (!t. z < t ==> t <= n ==> writer (M t) = i ==> owed a t \/ t <= wpast a));

theorem own_left: !R W q. R q ==> own R W q
proof intro; unfold [own_def]; left; assumption qed

theorem own_right: !R W q. W q ==> own R W q
proof intro; unfold [own_def]; right; assumption qed

theorem shed_twice: !s. shed (shed s) = shed s
proof apply mach_induct; intro; simp [shed_def] qed

theorem later_same: !z x y. x <= y ==> y <= later z x ==> later z y = later z x
proof
  intro; unfold_at h2 [later_def]; unfold [later_def]; cases "z <= x"
  { simp_at h2 [h3]; have a "z <= y" { arith }; simp [h3, a]; arith }
  { simp_at h2 [h3]; by_cases "z <= y" { simp [h3, h4]; arith } { simp [h3, h4] } }
qed

theorem later_up: !z x. z <= x ==> later z x = x
proof intro; simp [later_def, h1] qed

theorem covers_same: !R. covers R R
proof intro; unfold [covers_def]; intro; assumption qed

theorem reads_here: !f act R W h z i M n a b v at q.
  tied f act R W h z i M n a v ==>
  (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==>
  own R W q ==> at q <= seen b q ==> may_read M n (rfloor a) (seen a) at q ==>
  (owed a (at q) ==> owed b (at q)) ==>
  at q <= later z (seen a q)
proof
  intro; unfold_at h1 [tied_def]
  by_cases "at q <= later z (seen a q)" >> { assumption |
    { note l later_left "z" "seen a q"; note r later_right "z" "seen a q"
      unfold_at h5 [may_read_def]; cases h5
      { arith }
      { have k "writer (M (at q)) = i /\ (owed a (at q) \/ at q <= seen a q)" { apply h15 >> { assumption | arith } }
        have k2 "owed a (at q) \/ at q <= seen a q" { cases k; assumption }; cases k2
        { have o "owed b (at q)" { apply h6; assumption }; have no "seen b q < at q" { apply h2 >> assumption }; arith }
        { arith } } } }
qed

theorem tied_plain: !f act R W h z i M n a b v.
  tied f act R W h z i M n a v ==> plain f h i M n a b ==> act (counter (core a)) = Quiet ==>
  (!t q. owed b t ==> spans (M t) q ==> seen b q < t) ==>
  tied f act R W h z i M n b (step v f R W) /\ (!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> W q)
proof
  intro; have t0 "tied f act R W h z i M n a v" { assumption }
  unfold_at h1 [tied_def]; unfold_at h2 [plain_def]
  have pc "act (counter v) = Quiet" { note c shed_counter "v" "core a"; rewrite [c]; assumption }
  have go "~(step v f R W = v) /\ reaches f R W (step v f R W) g" { apply live "f" "R" "W" "v" "g" "act" >> assumption }
  cases go
  have e "placed_on (core a) (memory v) = v" { apply placed_same; rewrite [h7] }
  have go2 "~(step (placed_on (core a) (memory v)) f R W = placed_on (core a) (memory v))" { rewrite [e]; assumption }
  have inR "!q. asks_read f (core a) q ==> R q" { intro; apply asked_read "f" "core a" "memory v" "R" "W" >> assumption }
  have inW "!q. asks_write f (core a) q ==> W q" { intro; apply asked_write "f" "core a" "memory v" "R" "W" >> assumption }
  have same "step v f R W = step v f anywhere anywhere"
  { have c1 "covers R R" { apply covers_same }; have c2 "covers W W" { apply covers_same }
    have g "step (placed_on (core a) (memory v)) f R W = step (placed_on (core a) (memory v)) f anywhere anywhere" { apply step_grant "f" "core a" "memory v" "memory v" "R" "W" >> assumption }
    unfold_at g [e]; assumption }
  have look "!q. asks_read f (core a) q ==> at q <= later z (seen a q)"
  { intro; note w h15 "q"; have w1 "at q <= seen b q" { cases w; assumption }; have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }
    have o "own R W q" { apply own_left; apply inR; assumption }
    have k "owed a (at q) ==> owed b (at q)" { intro; rewrite [h19]; split { assumption } { intro; have no "~asks_write f (core a) q'" { apply step_side "f" "core a" "q"; assumption }; absurd } }
    apply reads_here "f" "act" "R" "W" "h" "z" "i" "M" "n" "a" "b" "v" >> assumption }
  have val "!q. asks_read f (core a) q ==> sight M h at q = memory v q"
  { intro; note w h15 "q"; have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }
    have o "own R W q" { apply own_left; apply inR; assumption }
    have up "at q <= later z (seen a q)" { apply look; assumption }
    have sn "seen a q <= n" { apply h12; assumption }
    have l "last M (later z (seen a q)) q (at q)" { apply read_last "M" "n" >> assumption }
    have m "memory v q = newest M h (later z (seen a q)) q" { apply h8; assumption }
    have nw "newest M h (later z (seen a q)) q = (if at q = 0 then h q else carries (M (at q)) q)" { apply newest_is; assumption }
    rewrite [m, nw]; unfold [sight_def] }
  have bare "shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) = shed (step v f anywhere anywhere)"
  { have g "shed (step (placed_on (core a) (sight M h at)) f anywhere anywhere) = shed (step (placed_on (core a) (memory v)) f anywhere anywhere)" { apply step_local; assumption }
    unfold_at g [e]; assumption }
  have still "!q. own R W q ==> ~asks_write f (core a) q ==> later z (seen b q) = later z (seen a q)"
  { intro; by_cases "asks_read f (core a) q"
    { note w h15 "q"; have o "seen b q = seen a q \/ seen b q = at q" { cases w; assumption }; have up "seen a q <= seen b q" { cases w; assumption }
      by_cases "seen b q = seen a q" { rewrite [h25] }
      { have o2 "seen b q = at q" { cases o >> { absurd | assumption } }; have l "at q <= later z (seen a q)" { apply look; assumption }; apply later_same { assumption } { rewrite [o2]; assumption } } }
    { have u "seen b q = seen a q" { apply h17 >> assumption }; rewrite [u] } }
  have rise "!q. seen a q <= seen b q"
  { intro; by_cases "asks_write f (core a) q"
    { note w h16 "q"; have w4 "seen a q < to q" { cases w; assumption }; have w5 "seen b q = to q" { cases w; assumption }; arith }
    { by_cases "asks_read f (core a) q" { note w h15 "q"; cases w; assumption } { have u "seen b q = seen a q" { apply h17 >> assumption }; rewrite [u]; arith } } }
  have done "!t q. owed a t ==> ~owed b t ==> spans (M t) q ==> asks_write f (core a) q /\ to q = t"
  { intro; by_cases "?q. asks_write f (core a) q /\ to q = t"
    { cases h25; note w h16 "q'"; have w2 "spans (M (to q')) = (\x. x = q')" { cases w; assumption }; unfold_at w2 [h26]; unfold_at h24 [h27]; rewrite [h24]; split >> assumption }
    { have yes "owed b t" { rewrite [h19]; split >> assumption }; absurd } }
  have less "!t. owed b t ==> owed a t" { intro; unfold_at h22 [h19]; assumption }
  split
  { unfold [tied_def]; unfold_at h18 [rises_def]; conjs
    { arith }
    { arith }
    { assumption }
    { rewrite [same, h2, shed_twice, bare] }
    { intro; rewrite [same]; by_cases "asks_write f (core a) q"
      { note w h16 "q"
        have w1 "owed a (to q)" { cases w; assumption }
        have w2 "spans (M (to q)) = (\x. x = q)" { cases w; assumption }
        have w3 "carries (M (to q)) q = memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q" { cases w; assumption }
        have w4 "wfloor a < to q" { cases w; assumption }
        have w5 "seen b q = to q" { cases w; assumption }
        have o "memory (step (placed_on (core a) (sight M h at)) f anywhere anywhere) q = memory (step (placed_on (core a) (memory v)) f anywhere anywhere) q" { apply step_over; assumption }
        unfold_at o [e]
        have up "z <= to q" { arith }
        have at_it "last M (to q) q (to q)" { note b h11 "to q"; unfold [last_def]; split { right; split { arith } { simp [w2] } } { intro; arith } }
        have nw "newest M h (to q) q = (if to q = 0 then h q else carries (M (to q)) q)" { apply newest_is; assumption }
        have nz "~(to q = 0)" { arith }
        have lu "later z (to q) = to q" { apply later_up; assumption }
        rewrite [w5, lu, nw]; simp [nz, w3, h28] }
      { have l "later z (seen b q) = later z (seen a q)" { apply still; assumption }
        have k "memory (step (placed_on (core a) (memory v)) f anywhere anywhere) q = memory v q" { apply step_quiet; assumption }
        unfold_at k [e]; rewrite [l, h28]; apply h8; assumption } }
    { exists "g"; split >> assumption }
    { intro; apply h11; apply less; assumption }
    { intro; by_cases "asks_write f (core a) q"
      { note w h16 "q"; have w5 "seen b q = to q" { cases w; assumption }; have w1 "owed a (to q)" { cases w; assumption }; note b h11 "to q"; rewrite [w5]; cases b; assumption }
      { have sn "seen a q <= n" { apply h12; assumption }
        by_cases "asks_read f (core a) q"
        { note w h15 "q"; have o "seen b q = seen a q \/ seen b q = at q" { cases w; assumption }
          have w2 "may_read M n (rfloor a) (seen a) at q" { cases w; assumption }; unfold_at w2 [may_read_def]
          have an "at q <= n" { cases h29 >> arith }; cases o >> arith }
        { have u "seen b q = seen a q" { apply h17 >> assumption }; rewrite [u]; assumption } } }
    { intro; note w h13 "t" "q"; note r rise "q"; split { cases w; assumption }
      { by_cases "owed b t" { left; assumption }
        { right; have o "owed a t \/ t <= seen a q" { cases w; assumption }; cases o
          { note d done "t" "q"; cases d; note y h16 "q"; have x1 "seen b q = to q" { cases y; assumption }; arith }
          { arith } } } }
    { intro; note w h14 "t"; by_cases "owed b t" { left; assumption }
      { right; cases w
        { by_cases "?q. asks_write f (core a) q /\ to q = t"
          { cases h31; note y h16 "q"; have y1 "to q <= wpast b" { cases y; assumption }; arith }
          { have yes "owed b t" { rewrite [h19]; split >> assumption }; absurd } }
        { arith } } } }
  { intro; note d done "t" "q"; apply inW; cases d; assumption }
qed
