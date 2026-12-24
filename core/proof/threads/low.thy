theorem sees_low: !g d w h i M n a b p at. looks w g d h i M n a b p at ==> sees w p a b at ==> (!q. seen a q <= n) ==> !q. seen b q <= n
proof
  intro; note s h3 "q"; unfold_at h2 [sees_def]
  by_cases "cell w p q"
  { have r "at q = 0 \/ at q <= n /\ spans (M (at q)) q" { apply looks_at "w" "g" "d" "h" "i" "M" "n" "a" "b" "p" "at" >> assumption }
    note k h2 "q"; cases k
    have k2 "seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { have z "cell w p q ==> seen a q <= seen b q /\ at q <= seen b q /\ (seen b q = seen a q \/ seen b q = at q)" { assumption }; apply z; assumption }
    cases k2; have o "seen b q = seen a q \/ seen b q = at q" { assumption }; have low "at q <= n" { cases r >> arith }; cases o >> arith }
  { note k h2 "q"; cases k; have z "~cell w p q ==> seen b q = seen a q" { assumption }; have e "seen b q = seen a q" { apply z; assumption }; rewrite [e]; assumption }
qed

theorem leaves_low: !w l i p v M n a b to N k. leaves w l i p v M n a b to N k ==> (!t. owed a t ==> t <= n) ==> to <= k /\ n <= k
proof
  intro; cases "l:bool"
  { unfold_at h1 [h3]; obtain "?m. puts w p v m /\ to = n + 1 /\ N = UPDATE M (n + 1) (Note i (cell w p) m) /\ k = n + 1 /\ owed b = owed a" { apply leaves_new "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    split >> arith }
  { unfold_at h1 [h3]; have all "owed a to /\ spans (M to) = cell w p /\ puts w p v (carries (M to)) /\ N = M /\ k = n /\ owed b = (\t. owed a t /\ ~(t = to))" { apply leaves_old "w" "i" "p" "v" "M" "n" "a" "b" "to" "N" "k"; assumption }
    cases all; have tn "to <= n" { apply h2; assumption }; split >> arith }
qed

theorem lands_low: !w l p a b to n k. lands w l p a b to ==> to <= k ==> n <= k ==> (!q. seen a q <= n) ==> !q. seen b q <= k
proof
  intro; unfold_at h1 [lands_def]; have g "!q. seen b q = spot w p q to (seen a q)" { assumption }
  note s h4 "q"; rewrite [g]; unfold [spot_def]; by_cases "cell w p q" { have c "cell w p q" { assumption }; simp [c]; assumption } { have c "~cell w p q" { assumption }; simp [c]; arith }
qed

theorem does_low: !x o f h i M n a b N k. does x o f h i M n a b N k ==> (!q. seen a q <= n) ==> (!t. owed a t ==> t <= n) ==> !q. seen b q <= k
proof
  apply act_induct
  { intro; unfold_at h1 [does_def]; absurd }
  { intro; unfold_at h1 [does_def]; have kn "k = n" { assumption }; rewrite [kn]; apply plain_low "f" "h" "i" "M" "n" "a" "b" >> assumption }
  { intro; unfold_at h1 [does_def, call_def]; have kn "k = n" { assumption }; rewrite [kn]
    have g "!q. seen b q = seen a q \/ below x2 (bank (core a) 31) q /\ owed a (to q) /\ spans (M (to q)) = (\x. x = q) /\ carries (M (to q)) q < 256 /\ wfloor a < to q /\ seen a q < to q /\ to q <= wpast b /\ seen b q = to q" { assumption }
    note w g "q"; cases w { have e "seen b q = seen a q" { assumption }; rewrite [e]; apply h2 } { have e "seen b q = to q" { assumption }; rewrite [e]; apply h3; assumption } }
  { intro; unfold_at h1 [does_def]; have kn "k = n" { assumption }; rewrite [kn]; apply first_low "x0" "x1" "x2" "x3" "h" "i" "M" "n" "a" "b" >> assumption }
  { intro; unfold_at h1 [does_def, store_last_def]
    have lo "to <= k /\ n <= k" { apply leaves_low "x0" "x1" "i" "bank (core a) x3" "aget 1 (bank (core a)) x2" "M" "n" "a" "b" "to" "N" "k" >> assumption }
    cases lo; apply lands_low "x0" "x1" "bank (core a) x3" "a" "b" "to" "n" "k" >> assumption }
  { intro; unfold_at h1 [does_def, fence_def]; have kn "k = n" { assumption }; have ss "seen b = seen a" { assumption }; rewrite [kn, ss]; apply h2 }
  { intro; unfold_at h1 [does_def]; cases h1
    { unfold_at h1 [swap_def]
      have lo "to <= k /\ n <= k" { apply leaves_low "x0" "x3" "i" "bank (core a) x6" "change x1 (load x0 (sight M h at) (bank (core a) x6)) x4 (aget 1 (bank (core a)) x4)" "M" "n" "a" "b" "to" "N" "k" >> assumption }
      cases lo; apply lands_low "x0" "x3" "bank (core a) x6" "a" "b" "to" "n" "k" >> assumption }
    { have kn "k = n" { assumption }; rewrite [kn]; have rf "refused o x0 x2 x5 x6 h i M n a b" { assumption }; unfold_at rf [refused_def]
      apply sees_low "x2 /\ ~(x5 = 31)" "~(x5 = 31)" "x0" "h" "i" "M" "n" "a" "b" "bank (core a) x6" "at" >> assumption } }
qed

theorem moves_low: !o f act h i M n a b N k. moves o f act h i M n a b N k ==> (!q. seen a q <= n) ==> (!t. owed a t ==> t <= n) ==> !q. seen b q <= k
proof intro; unfold_at h1 [moves_def]; apply does_low "act (counter (core a))" "o" "f" "h" "i" "M" "n" "a" "b" "N" "k" >> assumption qed
