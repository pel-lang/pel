define gone M a t = (t <= wfloor a \/ ?q. spans ((M:num -> note) t) q /\ t <= seen a q);

theorem gone_first: !M a t. t <= wfloor a ==> gone M a t
proof intro; unfold [gone_def]; left; assumption qed

theorem gone_seen: !M a t q. spans (M t) q ==> t <= seen a q ==> gone M a t
proof intro; unfold [gone_def]; right; exists "q"; split >> assumption qed

theorem gone_rise: !M a b t. gone M a t ==> wfloor a <= wfloor b ==> (!q. spans (M t) q ==> seen a q <= seen b q) ==> gone M b t
proof
  intro; unfold_at h1 [gone_def]; cases h1
  { apply gone_first; arith }
  { have le "seen a q <= seen b q" { apply h3; assumption }; apply gone_seen "M" "b" "t" "q" { assumption } { arith } }
qed

theorem not_gone: !M a t. wfloor a < t ==> (!q. spans (M t) q ==> seen a q < t) ==> ~gone M a t
proof
  intro; unfold_at h3 [gone_def]; cases h3 { arith } { have l "seen a q < t" { apply h2; assumption }; arith }
qed

define drops M n a b N k =
  (n <= k /\ (!t. t <= n ==> N t = (M:num -> note) t) /\
   !t. t <= n ==> owed a t ==> gone M a t ==> owed b t /\ gone N b t);

theorem drops_same: !M n a b. wfloor a <= wfloor b ==> (!q. seen a q <= seen b q) ==> (!t. owed a t ==> gone M a t ==> owed b t) ==>
  drops M n a b M n
proof
  intro; unfold [drops_def]; conjs { arith } { intro; simp }
  { intro; split { apply h3 >> assumption } { apply gone_rise "M" "a" "b" "t" { assumption } { assumption } { intro; apply h2 } } }
qed

theorem drops_plain: !f h i M n a b. plain f h i M n a b ==> drops M n a b M n
proof
  intro; have p "plain f h i M n a b" { assumption }; unfold_at h1 [plain_def, rises_def]
  have rise "!q. seen a q <= seen b q"
  { intro; by_cases "asks_write f (core a) q" { note w h3 "q"; cases w; arith }
    { by_cases "asks_read f (core a) q" { note w h2 "q"; cases w; arith } { have u "seen b q = seen a q" { apply h4 >> assumption }; rewrite [u]; arith } } }
  apply drops_same { assumption } { assumption }
  { intro; by_cases "owed b t" { assumption }
    { have some "?q. asks_write f (core a) q /\ to q = t"
      { by_cases "?q. asks_write f (core a) q /\ to q = t" { exists "q"; split >> assumption } { have yes "owed b t" { rewrite [h10]; split >> assumption }; absurd } }
      cases some; note w h3 "q"
      have w2 "spans (M (to q)) = (\x. x = q)" { cases w; assumption }
      have w3 "wfloor a < to q" { cases w; assumption }
      have w4 "seen a q < to q" { cases w; assumption }
      have no "~gone M a t"
      { apply not_gone { arith } { intro; have s "spans (M (to q)) q'" { rewrite [h15]; assumption }; unfold_at s [w2]; have e "q' = q" { assumption }; rewrite [e]; arith } }
      absurd } }
qed

theorem drops_call: !keeps back w M n a b. call keeps back w M a b ==> drops M n a b M n
proof
  intro; unfold_at h1 [call_def, rises_def]
  have rise "!q. seen a q <= seen b q" { intro; note w h4 "q"; cases w >> arith }
  apply drops_same { assumption } { assumption }
  { intro; by_cases "owed b t" { assumption }
    { have some "?q. ~(seen b q = seen a q) /\ to q = t"
      { by_cases "?q. ~(seen b q = seen a q) /\ to q = t" { exists "q"; split >> assumption } { have yes "owed b t" { rewrite [h10]; split >> assumption }; absurd } }
      cases some; note w h4 "q"; cases w { absurd }
      have w2 "spans (M (to q)) = (\x. x = q)" { assumption }
      have w3 "wfloor a < to q" { assumption }
      have w4 "seen a q < to q" { assumption }
      have tq "to q = t" { assumption }
      have no "~gone M a t"
      { apply not_gone { arith } { intro; have s "spans (M (to q)) q'" { rewrite [tq]; assumption }; unfold_at s [w2]; have e "q' = q" { assumption }; rewrite [e]; arith } }
      absurd } }
qed

theorem sees_rise: !w p a b at q. sees w p a b at ==> seen a q <= seen b q
proof
  intro; unfold_at h1 [sees_def]; note k h1 "q"; cases k; by_cases "cell w p q"
  { have e "seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { apply h2; assumption }; cases e; assumption }
  { have e "seen b q = seen a q" { apply h3; assumption }; rewrite [e]; arith }
qed

theorem sees_off: !w p a b at q. sees w p a b at ==> ~cell w p q ==> seen b q = seen a q
proof intro; unfold_at h1 [sees_def]; note k h1 "q"; cases k; apply h4; assumption qed

theorem drops_first: !w d t x h i M n a b. load_first w d t x h i M n a b ==> drops M n a b M n
proof
  intro; unfold_at h1 [load_first_def, rises_def]
  have oo "owed b = owed a" { assumption }
  apply drops_same { assumption } { intro; apply sees_rise "w" "bank (core a) x" "a" "b" "at"; assumption } { intro; rewrite [oo]; assumption }
qed

theorem drops_refused: !o w g t x h i M n a b. refused o w g t x h i M n a b ==> drops M n a b M n
proof
  intro; unfold_at h1 [refused_def, rises_def]
  have oo "owed b = owed a" { assumption }
  apply drops_same { assumption } { intro; apply sees_rise "w" "bank (core a) x" "a" "b" "at"; assumption } { intro; rewrite [oo]; assumption }
qed

theorem leaves_new: !w i p v M n a b to N k. leaves w T i p v M n a b to N k ==>
  ?m. puts w p v m /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note i (cell w p) m) /\ k = n + 1 /\ owed b = owed a
proof intro; unfold_at h1 [leaves_def]; simp_at h1 []; exists "m"; conjs >> assumption qed

theorem leaves_old: !w i p v M n a b to N k. leaves w F i p v M n a b to N k ==>
  owed a to /\ spans (M to) = cell w p /\ puts w p v (carries (M to)) /\ N = M /\ k = n /\ owed b = (\t. owed a t /\ ~(t = to))
proof intro; unfold_at h1 [leaves_def]; simp_at h1 []; conjs >> assumption qed

theorem drops_leaves: !w l p v i M n a b to N k. lands w l p a b to ==> leaves w l i p v M n a b to N k ==> rises a b ==> drops M n a b N k
proof
  intro; unfold_at h1 [lands_def]; unfold_at h3 [rises_def]
  have where "!q. seen b q = spot w p q to (seen a q)" { assumption }
  have big "!q. cell w p q ==> seen a q < to" { assumption }
  have wf "wfloor a < to" { assumption }
  have rise "!q. seen a q <= seen b q"
  { intro; rewrite [where]; unfold [spot_def]; by_cases "cell w p q" { have x "seen a q < to" { apply big; assumption }; simp [h12]; arith } { simp [h12]; arith } }
  cases "l:bool"
  { unfold_at h2 [h12]
    obtain "?m. puts w p v m /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note i (cell w p) m) /\ k = n + 1 /\ owed b = owed a" { apply leaves_new "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    have oo "owed b = owed a" { assumption }
    have nn "N = UPDATE M (n + 1) (Note i (cell w p) m)" { assumption }
    unfold [drops_def]; conjs { arith } { intro; rewrite [nn]; apply update_off; arith }
    { intro; have e "N t = M t" { rewrite [nn]; apply update_off; arith }
      split { rewrite [oo]; assumption }
      { have g "gone M b t" { apply gone_rise "M" "a" "b" "t" { assumption } { assumption } { intro; apply rise } }
        unfold_at g [gone_def]; unfold [gone_def]; rewrite [e]; assumption } } }
  { unfold_at h2 [h12]
    have all "owed a to /\ spans (M to) = cell w p /\ puts w p v (carries (M to)) /\ N = M /\ k = n /\ owed b = (\t. owed a t /\ ~(t = to))" { apply leaves_old "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    cases all
    have oo "owed b = (\t. owed a t /\ ~(t = to))" { assumption }
    have ss "spans (M to) = cell w p" { assumption }
    have nn "N = M" { assumption }
    have kk "k = n" { assumption }
    rewrite [nn, kk]; apply drops_same { assumption } { assumption }
    { intro; rewrite [oo]; split { assumption }
      { intro; have te "t = to" { assumption }
        have no "~gone M a t" { apply not_gone { rewrite [te]; assumption } { intro; rewrite [te]; apply big; have s "spans (M t) q" { assumption }; unfold_at s [te, ss]; assumption } }
        absurd } } }
qed

theorem drops_last: !w l t x i M n a b N k. store_last w l t x i M n a b N k ==> drops M n a b N k
proof intro; unfold_at h1 [store_last_def]; apply drops_leaves "w" "l" "bank (core a) x" "aget 1 (bank (core a)) t" "i" "M" "n" "a" "b" "to" >> assumption qed

theorem drops_swap: !w d g l s t x h i M n a b N k. swap w d g l s t x h i M n a b N k ==> drops M n a b N k
proof intro; unfold_at h1 [swap_def]; apply drops_leaves "w" "l" "bank (core a) x" "change d (load w (sight M h at) (bank (core a) x)) s (aget 1 (bank (core a)) s)" "i" "M" "n" "a" "b" "to" >> assumption qed

theorem drops_fence: !d M n a b. fence d a b ==> drops M n a b M n
proof
  intro; unfold_at h1 [fence_def, rises_def]
  have oo "owed b = owed a" { assumption }
  have ss "seen b = seen a" { assumption }
  apply drops_same { assumption } { intro; rewrite [ss]; arith } { intro; rewrite [oo]; assumption }
qed

theorem drops_does: !x o f h i M n a b N k. does x o f h i M n a b N k ==> drops M n a b N k
proof
  apply act_induct
  { intro; unfold_at h1 [does_def]; absurd }
  { intro; unfold_at h1 [does_def]; rewrite [h2, h3]; apply drops_plain "f" "h" "i"; assumption }
  { intro; unfold_at h1 [does_def]; rewrite [h2, h3]; apply drops_call "x0" "x1" "x2"; assumption }
  { intro; unfold_at h1 [does_def]; rewrite [h2, h3]; apply drops_first "x0" "x1" "x2" "x3" "h" "i"; assumption }
  { intro; unfold_at h1 [does_def]; apply drops_last "x0" "x1" "x2" "x3" "i"; assumption }
  { intro; unfold_at h1 [does_def]; rewrite [h2, h3]; apply drops_fence "x0"; assumption }
  { intro; unfold_at h1 [does_def]; cases h1 { apply drops_swap "x0" "x1" "x2" "x3" "x4" "x5" "x6" "h" "i"; assumption } { rewrite [h3, h4]; apply drops_refused "o" "x0" "x2" "x5" "x6" "h" "i"; assumption } }
qed

theorem gone_ever: !f act h i a M n c N k. alone f act h i a M n c N k ==> !t. t <= n ==> owed a t ==> gone M a t ==> owed c t
proof
  apply alone_induct
  { intro; assumption }
  { intro; unfold_at h1 [moves_def]; have d "drops M n a b L l" { apply drops_does "act (counter (core a))" "T" "f" "h" "i"; assumption }
    unfold_at d [drops_def]; have x "owed b t /\ gone L b t" { apply h8 >> assumption }
    cases x; apply h2 >> { assumption | arith } }
  { intro; unfold_at h1 [intends_def]
    apply h2 { arith } { rewrite [h13]; left; assumption }
    { have e "L t = M t" { rewrite [h1]; apply update_off; arith }
      unfold_at h5 [gone_def]; unfold [gone_def]; rewrite [e, h7, h9]; assumption } }
qed

theorem ahead_ever: !f act h i a M n c N k t. alone f act h i a M n c N k ==> (!t. ~owed c t) ==>
  t <= n ==> owed a t ==> wfloor a < t /\ (!q. spans (M t) q ==> seen a q < t)
proof
  intro; have no "~gone M a t"
  { intro; have o "owed c t" { have all "!t. t <= n ==> owed a t ==> gone M a t ==> owed c t" { apply gone_ever "f" "act" "h" "i" "a" "M" "n" "c" "N" "k"; assumption }; apply all >> assumption }
    have n "~owed c t" { apply h2 }; absurd }
  split { by_cases "wfloor a < t" { assumption } { have g "gone M a t" { apply gone_first; arith }; absurd } }
  { intro; by_cases "seen a q < t" { assumption } { have g "gone M a t" { apply gone_seen "M" "a" "t" "q" { assumption } { arith } }; absurd } }
qed
