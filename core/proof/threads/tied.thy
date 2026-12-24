define last (M:num -> note) k q p = ((p = 0 \/ p <= k /\ spans (M p) q) /\ (!t. p < t /\ t <= k ==> ~spans (M t) q));

define newest M (h:num -> num) k = \q. if (@p. last M k q p) = 0 then h q else carries (M (@p. last M k q p)) q;

theorem last_same: !M k q p r. last M k q p ==> last M k q r ==> p = r
proof
  intro; unfold_at h1 [last_def]; unfold_at h2 [last_def]
  by_cases "p < r"
  { cases h2 { arith } { have no "~spans (M r) q" { apply h3; assumption }; absurd } }
  { by_cases "r < p"
    { cases h1 { arith } { have no "~spans (M p) q" { apply h4; assumption }; absurd } }
    { arith } }
qed

theorem last_some: !M q k. ?p. last M k q p
proof
  intro; gen "k"; apply num_induct
  { exists "0"; unfold [last_def]; split { left; simp } { intro; arith } }
  { intro; cases h1; by_cases "spans (M (SUC n)) q"
    { exists "SUC n"; unfold [last_def]; split { right; split >> { arith | assumption } } { intro; arith } }
    { exists "p"; unfold_at h1 [last_def]; unfold [last_def]; split
      { cases h1 { left; assumption } { right; split >> { arith | assumption } } }
      { intro; by_cases "t = SUC n" { unfold_at h6 [h7]; absurd } { have no "~spans (M t) q" { apply h3 >> { assumption | arith } }; absurd } } } }
qed

theorem newest_is: !M h k q p. last M k q p ==> newest M h k q = (if p = 0 then h q else carries (M p) q)
proof
  intro; unfold [newest_def]
  have some "last M k q (@p. last M k q p)" { note w last_some "M" "q" "k"; cases w; use select_ax "\p. last M k q p" "p"; assumption }
  have same "(@p. last M k q p) = p" { apply last_same "M" "k" "q" >> assumption }
  rewrite [same]
qed


define later (a:num) b = if a <= b then b else a;

theorem later_left: !a b. a <= later a b
proof intro; unfold [later_def]; cases "a <= b" >> { { simp [h1] } | { simp [h1]; arith } } qed

theorem later_right: !a b. b <= later a b
proof intro; unfold [later_def]; cases "a <= b" >> { { simp [h1] } | { simp [h1]; arith } } qed

theorem later_most: !a b c. a <= c ==> b <= c ==> later a b <= c
proof intro; unfold [later_def]; cases "a <= b" >> { simp [h3]; assumption } qed

theorem later_or: !a b c. c <= later a b ==> c <= a \/ c <= b
proof intro; unfold_at h1 [later_def]; cases "a <= b" { right; simp_at h1 [h2]; assumption } { left; simp_at h1 [h2]; assumption } qed

theorem read_last: !M n a at q z. may_read M n (rfloor a) (seen a) at q ==> z <= rfloor a ==> z <= n ==> seen a q <= n ==>
  at q <= later z (seen a q) ==> last M (later z (seen a q)) q (at q)
proof
  intro; unfold_at h1 [may_read_def]; unfold [last_def]; split
  { cases h1 { left; assumption } { right; split >> assumption } }
  { intro; have k "t <= z \/ t <= seen a q" { apply later_or; assumption }; have a1 "t <= n" { cases k >> arith }
    have a2 "t <= rfloor a \/ t <= seen a q" { cases k { left; arith } { right; assumption } }
    have no "~spans (M t) q" { apply h6 >> assumption }; absurd }
qed

theorem live_both: !f R W v t. reaches f R W v t ==> reaches f R W v t /\ (!act. act (counter t) = Rest ==> act (counter v) = Quiet ==>
  ~(step v f R W = v) /\ reaches f R W (step v f R W) t)
proof
  apply reaches_induct
  { intro; split { apply reaches_rule1 } { intro; unfold_at h1 [h2]; simp_at h1 [] } }
  { intro; cases h1; split { apply reaches_rule2; assumption }
    { intro; split { intro; have w "act (counter (step s f R W)) = Quiet" { rewrite [h5]; assumption }
      note w2 h2 "act"; have n "~(step (step s f R W) f R W = step s f R W)" { cases w2; assumption }; simp_at n [h5] } { assumption } } }
qed

theorem live: !f R W v t act. reaches f R W v t ==> act (counter t) = Rest ==> act (counter v) = Quiet ==>
  ~(step v f R W = v) /\ reaches f R W (step v f R W) t
proof intro; note w live_both "f" "R" "W" "v" "t"; cases w; apply h4 "act" >> assumption qed

theorem shed_counter: !s u. shed s = shed u ==> counter s = counter u
proof intro; use mach_cases "s"; use mach_cases "u"; unfold_at h1 [h2, h3, shed_def, mach_Mach_inj]; rewrite [h2, h3]; simp [counter_def] >> assumption qed
