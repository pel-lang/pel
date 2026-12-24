theorem idle_owes: !f act h i a M n c N k. alone f act h i a M n c N k ==>
  act (counter (core a)) = Rest ==> !t. owed a t ==> owed c t
proof
  apply alone_induct
  { intro; assumption }
  { intro; unfold_at h1 [moves_def, h3, does_def]; absurd }
  { intro; have o "owed b t" { unfold_at h1 [intends_def]; rewrite [h12]; left; assumption }
    have r "act (counter (core b)) = Rest" { unfold_at h1 [intends_def]; rewrite [h5]; assumption }
    have g "!t. owed b t ==> owed c t" { apply h2; assumption }
    apply g; assumption }
qed

theorem idle_clear: !f act h i a M n. honest f act h i a M n ==> act (counter (core a)) = Rest ==> !t. ~owed a t
proof
  intro; unfold_at h1 [honest_def]
  have g "!t. owed a t ==> owed b t" { apply idle_owes "f" "act" "h" "i" "a" "M" "n" "b" "N" "k" >> assumption }
  have o "owed b t" { apply g; assumption }
  have no "~owed b t" { apply h4 }; absurd
qed

define calm c act (X:num -> self) = !i. i < c ==> act (counter (core (X i))) = Rest ==> !t. ~owed (X i) t;

theorem calm_update: !c act X i b. calm c act X ==> (act (counter (core b)) = Rest ==> !t. ~owed b t) ==> calm c act (UPDATE X i b)
proof
  intro; unfold_at h1 [calm_def]; unfold [calm_def]; intro; by_cases "i' = i"
  { unfold_at h4 [h6, update_at]; unfold_at h5 [h6, update_at]; have all "!t. ~owed b t" { apply h2; assumption }; have no "~owed b t" { apply all }; absurd }
  { have e "UPDATE X i b i' = X i'" { apply update_off; assumption }; unfold_at h4 [e]; unfold_at h5 [e]
    have all "!t. ~owed (X (i':num)) t" { apply h1 >> assumption }; have no "~owed (X (i':num)) t" { apply all }; absurd }
qed

theorem late_calm: !f act h c X M n Y N k. late f act h c X M n Y N k ==> calm c act X ==> calm c act Y
proof
  apply late_induct
  { intro; assumption }
  { intro; apply h4; apply calm_update { assumption } { intro; note w idle_clear "f" "act" "h" "i" "b" "L" "l"; have no "~owed b t" { apply w }; absurd } }
  { intro; apply h4; apply calm_update { assumption } { intro; note w idle_clear "f" "act" "h" "i" "b" "L" "n + 1"; have no "~owed b t" { apply w }; absurd } }
qed

define starts (R:num -> num -> bool) (W:num -> num -> bool) M (n:num) z a i =
  (z <= rfloor a /\ z <= wfloor a /\ z <= n /\ (!t. ~owed a t) /\
   (!q. own (R i) (W i) q ==> seen a q <= z) /\
   (!t q. own (R i) (W i) q ==> z < t ==> t <= n ==> ~spans (M t) q) /\
   (!t. z < t ==> t <= n ==> writer (M t) = i ==> t <= wpast a));

define begins f act (R:num -> num -> bool) (W:num -> num -> bool) h M n z a i s =
  (starts R W M n z a i /\ shed s = shed (core a) /\
   (!q. own (R i) (W i) q ==> memory s q = newest M h z q) /\
   (?g. reaches f (R i) (W i) s g /\ act (counter g) = Rest));

theorem later_down: !z x. x <= z ==> later z x = z
proof intro; unfold [later_def]; by_cases "z <= x" { simp [h2]; arith } { simp [h2] } qed

theorem begins_tied: !f act R W h M n z a i s. begins f act R W h M n z a i s ==>
  tied f act (R i) (W i) h z i M n a s
proof
  intro; unfold_at h1 [begins_def, starts_def]; unfold [tied_def]; conjs
  { assumption } { assumption } { assumption } { assumption }
  { intro; have s "seen a q <= z" { apply h5; assumption }; have l "later z (seen a q) = z" { apply later_down; assumption }; rewrite [l]; apply h9; assumption }
  { exists "g"; split >> assumption }
  { intro; have no "~owed a t" { apply h4 }; absurd }
  { intro; have s "seen a q <= z" { apply h5; assumption }; arith }
  { intro; have no "~spans (M t) q" { apply h6 >> assumption }; absurd }
  { intro; right; apply h7; assumption }
qed

theorem apart_runs: !f act h c X M n Y N k R W z s. late f act h c X M n Y N k ==>
  (!p. act p = Quiet \/ act p = Rest) ==> unshared c R W ==>
  (!i. i < c ==> begins f act R W h M n (z i) (X i) i (s i)) ==>
  extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)
proof
  intro
  have all "!R W. unshared c R W ==> !z v. (!i. i < c ==> tied f act (R i) (W i) h (z i) i M n (X i) (v i)) ==> extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { apply late_tied >> assumption }
  have all2 "!z v. (!i. i < c ==> tied f act (R i) (W i) h (z i) i M n (X i) (v i)) ==> extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (v i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { apply all; assumption }
  apply all2; intro; apply begins_tied; apply h4; assumption
qed

theorem newest_same: !M h j k q. j <= k ==> (!t. j < t ==> t <= k ==> ~spans (M t) q) ==> newest M h k q = newest M h j q
proof
  intro; obtain "?p. last M j q p" { apply last_some }
  have b "newest M h j q = (if p = 0 then h q else carries (M p) q)" { apply newest_is; assumption }
  have a "last M k q p" { unfold_at h3 [last_def]; unfold [last_def]; split
    { cases h3 { left; assumption } { right; split >> { arith | assumption } } }
    { intro; by_cases "t <= j" { have no "~spans (M t) q" { apply h4; assumption }; absurd } { have no "~spans (M t) q" { apply h2 >> { assumption | arith } }; absurd } } }
  have c "newest M h k q = (if p = 0 then h q else carries (M p) q)" { apply newest_is; assumption }
  rewrite [b, c]
qed

theorem newest_before: !N M h n q. (!t. t <= n ==> N t = M t) ==> newest N h n q = newest M h n q
proof
  intro; obtain "?p. last M n q p" { apply last_some }
  have b "newest M h n q = (if p = 0 then h q else carries (M p) q)" { apply newest_is; assumption }
  have low "p <= n" { unfold_at h2 [last_def]; cases h2 >> arith }
  have e "N p = M p" { apply h1; assumption }
  have a "last N n q p" { unfold_at h2 [last_def]; unfold [last_def]; split { rewrite [e]; assumption }
    { intro; have e2 "N t = M t" { apply h1; assumption }; unfold_at h6 [e2]; have no "~spans (M t) q" { apply h3; assumption }; absurd } }
  have c "newest N h n q = (if p = 0 then h q else carries (N p) q)" { apply newest_is; assumption }
  rewrite [b, c, e]
qed

theorem joined: !f act h c X M n Y N k R W z s. late f act h c X M n Y N k ==>
  (!p. act p = Quiet \/ act p = Rest) ==> unshared c R W ==>
  (!i. i < c ==> begins f act R W h M n (z i) (X i) i (s i)) ==>
  (!i. i < c ==> act (counter (core (Y i))) = Rest) ==>
  (!q. (!i. i < c ==> ~W i q) ==> newest N h k q = newest M h n q) /\
  ?u. !i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ act (counter (u i)) = Rest /\ shed (u i) = shed (core (Y i)) /\
    (!q. own (R i) (W i) q ==> memory (u i) q = newest N h k q) /\
    (!t. z i < t ==> t <= k ==> writer (N t) = i ==> t <= wpast (Y i))
proof
  intro
  have both "extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { apply apart_runs "f" "act" "h" "c" "X" "M" "n" "Y" "N" "k" "R" "W" "z" "s" >> assumption }
  have quiet "calm c act X" { unfold [calm_def]; intro; note w h4 "i"; unfold_at w [begins_def, starts_def]; have no "~owed (X (i:num)) t" { apply h12 }; absurd }
  have rest "calm c act Y" { apply late_calm "f" "act" "h" "c" "X" "M" "n" "Y" "N" "k" >> assumption }
  cases both; split
  { intro; unfold_at h6 [extends_def]
    have a "newest N h k q = newest N h n q" { apply newest_same { assumption }
      { intro; have some "?i. i < c /\ W i q" { apply h10 "t" >> assumption }; cases some; have no "~W (i:num) q" { apply h8; assumption }; absurd } }
    have b "newest N h n q = newest M h n q" { apply newest_before; assumption }
    rewrite [a, b] }
  { exists "u"; intro; note w h7 "i"; cases w
    have done "act (counter (core (Y (i:num)))) = Rest" { apply h5; assumption }
    have free "!t. ~owed (Y (i:num)) t" { unfold_at rest [calm_def]; apply h11 >> assumption }
    unfold_at h10 [tied_def]; conjs
    { assumption }
    { have c2 "counter (u (i:num)) = counter (core (Y i))" { apply shed_counter; assumption }; rewrite [c2]; assumption }
    { assumption }
    { intro
      have sn "seen (Y (i:num)) q <= k" { apply h18; assumption }
      have low "later (z i) (seen (Y (i:num)) q) <= k" { apply later_most >> assumption }
      have same "newest N h k q = newest N h (later (z i) (seen (Y (i:num)) q)) q" { apply newest_same { assumption }
        { intro; note r later_right "z (i:num)" "seen (Y (i:num)) q"; note l later_left "z (i:num)" "seen (Y (i:num)) q"
          have k1 "writer (N t) = i /\ (owed (Y i) t \/ t <= seen (Y i) q)" { apply h19 >> { assumption | arith } }
          have k2 "owed (Y (i:num)) t \/ t <= seen (Y i) q" { cases k1; assumption }
          have no "~owed (Y (i:num)) t" { apply free }; cases k2 { absurd } { arith } } }
      rewrite [same]; apply h14; assumption }
    { intro; have k2 "owed (Y (i:num)) t \/ t <= wpast (Y i)" { apply h20 >> assumption }
      have no "~owed (Y (i:num)) t" { apply free }; cases k2 { absurd } { assumption } } }
qed

theorem settled: !M n (h:num -> num) a at q. may_read M n (rfloor a) (seen a) at q ==>
  (!t. t <= n ==> spans (M t) q ==> t <= rfloor a) ==> sight M h at q = newest M h n q
proof
  intro; unfold_at h1 [may_read_def]
  have l "last M n q (at q)" { unfold [last_def]; split { assumption }
    { intro; have low "t <= rfloor a" { apply h2 >> assumption }; have no "~spans (M t) q" { apply h3 >> { assumption | { left; assumption } } }; absurd } }
  have e "newest M h n q = (if at q = 0 then h q else carries (M (at q)) q)" { apply newest_is; assumption }
  rewrite [e]; unfold [sight_def]
qed
