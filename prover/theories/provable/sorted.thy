theorem earlier_right: !s p q r. earlier s p q ==> same_word s q r ==> earlier s p r
proof
  intro; unfold_at h1 [earlier_def]; unfold_at h2 [same_word_def, wide_def]
  have qn "32 < s (q + n)" { cases h3 { assumption } { arith } }
  have li "n < n'" { by_cases "n < n'" { assumption } by_cases "n' < n" { note g h1 "n'"; simp_at g [h9]; have x "32 < s (q + n')" { arith }; absurd } have e "n = n'" { arith }; simp_at qn [e]; absurd }
  have sn "s (r + n) = s (q + n)" { have g "s (q + n) = s (r + n)" { apply h7; assumption }; arith }
  unfold [earlier_def]; exists "n"; conjs
  { intro; have a "32 < s (p + i) /\ s (p + i) = s (q + i)" { apply h1; assumption }; have b "s (q + i) = s (r + i)" { apply h7; arith }; cases a; conjs { assumption } { arith } }
  { rewrite [sn]; assumption }
qed

theorem earlier_left: !s p q r. earlier s p q ==> same_word s p r ==> earlier s r q
proof
  intro; unfold_at h1 [earlier_def]; unfold_at h2 [same_word_def, wide_def]
  have li "n <= n'" { by_cases "n <= n'" { assumption } note g h1 "n'"; have gg "32 < s (p + n') /\ s (p + n') = s (q + n')" { apply h1; arith }; cases gg; absurd }
  have be "!i. i < n ==> 32 < s (r + i) /\ s (r + i) = s (q + i)" { intro; have a "32 < s (p + i) /\ s (p + i) = s (q + i)" { apply h1; assumption }; have b "s (p + i) = s (r + i)" { apply h7; arith }; cases a; conjs >> arith }
  unfold [earlier_def]; exists "n"; conjs { assumption }
  cases h3
  { left; have e "n = n'" { by_cases "n < n'" { note g h2 "n"; absurd } arith }; conjs { have x "~(32 < s (r + n'))" { assumption }; rewrite [e]; assumption } { assumption } }
  right; have lt "n < n'" { by_cases "n < n'" { assumption } have e "n = n'" { arith }; simp_at h3 [e]; absurd }
  have b "s (p + n) = s (r + n)" { apply h7; assumption }; conjs >> arith
qed

theorem earlier_same: !s p q. same_word s p q ==> ~earlier s p q
proof
  intro; have a "earlier s q q" { apply earlier_left "s" "p" >> assumption }; unfold_at a [earlier_def]; cases h4 { absurd } { have no "F" { arith }; absurd }
qed

theorem earlier_trans: !s p q r. earlier s p q ==> earlier s q r ==> earlier s p r
proof
  intro; unfold_at h1 [earlier_def]; unfold_at h2 [earlier_def]; unfold [earlier_def]
  by_cases "n < n'"
  { have e "32 < s (q + n) /\ s (q + n) = s (r + n)" { apply h2; assumption }; cases e; exists "n"; conjs
    { intro; have a "32 < s (p + i) /\ s (p + i) = s (q + i)" { apply h1; assumption }; have b "32 < s (q + i) /\ s (q + i) = s (r + i)" { apply h2; arith }; cases a; cases b; conjs >> arith }
    { cases h3 { left; conjs >> { assumption | arith } } { right; conjs >> arith } } }
  by_cases "n' < n"
  { have e "32 < s (p + n') /\ s (p + n') = s (q + n')" { apply h1; assumption }; cases e; exists "n'"; conjs
    { intro; have a "32 < s (p + i) /\ s (p + i) = s (q + i)" { apply h1; arith }; have b "32 < s (q + i) /\ s (q + i) = s (r + i)" { apply h2; assumption }; cases a; cases b; conjs >> arith }
    { cases h4 { have no "F" { arith }; absurd } { right; conjs >> arith } } }
  have e "n' = n" { arith }; simp_at h4 [e]; exists "n"; conjs
  { intro; have a "32 < s (p + i) /\ s (p + i) = s (q + i)" { apply h1; assumption }; have b "32 < s (q + i) /\ s (q + i) = s (r + i)" { apply h2; arith }; cases a; cases b; conjs >> arith }
  { cases h3 { left; conjs { assumption } { cases h4 { assumption } { arith } } } { right; conjs { assumption } { cases h4 { have no "F" { arith }; absurd } { arith } } } }
qed

theorem cons_free: !a l n. tyfree (Tcons (Tyvar a) l) n <=> a = n \/ tyfree l n
proof simp [tyfree_def] qed

define rises (s:num -> num) m v = (!p l n. v = Tcons (Tyvar (m p)) l ==> tyfree l n ==> ?q. n = m q /\ earlier s p q);

theorem ordered_rises: !s m v. ordered s m v ==> naming s m ==> rises s m v
proof
  apply ordered_induct
  { unfold [rises_def]; intro; simp_at h2 []; absurd | { probe; fail } }
  { unfold [rises_def]; intro; simp_at h2 []; have e "l = Tnil" { rewrite [h4] }; have z "~tyfree l n" { rewrite [e]; simp [tyfree_def] }; absurd }
  intro; unfold_at h2 [rises_def]; unfold [rises_def]; intro
  have ri "rises s m (Tcons (Tyvar (m q)) l)" { apply h1; assumption }; unfold_at ri [rises_def]
  simp_at h4 []; have mp "m p = m p'" { assumption }; have el "l' = Tcons (Tyvar (m q)) l" { have z "Tcons (Tyvar (m q)) l = l'" { assumption }; rewrite [z] }
  have sw "same_word s p p'" { unfold_at h3 [naming_def]; apply iff_to "m p = m p'" { apply h3 } { assumption } }
  have ea "earlier s p' q" { apply earlier_left "s" "p" >> assumption }
  have tl "m q = n \/ tyfree l n" { have tt "tyfree (Tcons (Tyvar (m q)) l) n" { have z "Tcons (Tyvar (m q)) l = l'" { rewrite [el] }; rewrite [z]; assumption }; apply iff_to "tyfree (Tcons (Tyvar (m q)) l) n" { apply cons_free } { assumption } }
  cases tl { exists "q"; conjs { arith } { assumption } }
  have ex "?r. n = m r /\ earlier s q r" { apply h6 "q" "l" >> { assumption | simp } }; cases ex; exists "r"; conjs { assumption } { apply earlier_trans "s" "p'" "q" >> assumption }
qed

theorem ordered_shape: !s m v. ordered s m v ==> v = Tnil \/ ?p l. v = Tcons (Tyvar (m p)) l /\ ordered s m l
proof
  intro; note c ordered_cases "s" "m" "v"; cases c
  { left; assumption }
  { right; exists "p" "Tnil"; conjs { rewrite [h4, h3] } { apply ordered_rule1 } }
  right; exists "p" "Tcons (Tyvar (m q)) l"; conjs >> { { rewrite [h4, h3] } | { rewrite [h2, h3]; assumption } | { probe; fail } }
qed

theorem same_self: !s m p. naming s m ==> same_word s p p
proof intro; unfold_at h1 [naming_def]; apply iff_to "m p = m p" { apply h1 } { arith } qed

theorem rises_to: !s m p l q. naming s m ==> rises s m (Tcons (Tyvar (m p)) l) ==> tyfree l (m q) ==> earlier s p q
proof
  intro; unfold_at h2 [rises_def]; have ex "?r. m q = m r /\ earlier s p r" { apply h2 "p" "l" >> { assumption | simp } }; cases ex
  have sw "same_word s r q" { unfold_at h1 [naming_def]; apply iff_to "m r = m q" { apply h1 } { arith } }
  apply earlier_right "s" "p" "r" >> assumption
qed

theorem never_twice: !s m p l. naming s m ==> rises s m (Tcons (Tyvar (m p)) l) ==> ~tyfree l (m p)
proof
  intro; have e "earlier s p p" { apply rises_to "s" "m" "p" "l" >> assumption }; have sw "same_word s p p" { apply same_self "s" "m"; assumption }
  note no earlier_same "s" "p" "p"; absurd
qed

theorem heads_same: !s m p q l k. naming s m ==> rises s m (Tcons (Tyvar (m p)) l) ==> rises s m (Tcons (Tyvar (m q)) k) ==>
  (!n. m p = n \/ tyfree l n <=> m q = n \/ tyfree k n) ==> m p = m q
proof
  intro; by_cases "m p = m q" { assumption }
  have a "tyfree l (m q)" { have x "m p = m q \/ tyfree l (m q)" { apply iff_from "m p = m q \/ tyfree l (m q)" "m q = m q \/ tyfree k (m q)" { apply h4 } { left; simp } }; cases x { absurd } assumption }
  have b "tyfree k (m p)" { have x "m q = m p \/ tyfree k (m p)" { apply iff_to "m p = m p \/ tyfree l (m p)" { apply h4 } { left; simp } }; cases x { have y "m p = m q" { arith }; absurd } assumption }
  have ea "earlier s p q" { apply rises_to "s" "m" "p" "l" >> assumption }; have eb "earlier s q p" { apply rises_to "s" "m" "q" "k" >> assumption }
  have ec "earlier s p p" { apply earlier_trans "s" "p" "q" >> assumption }; have sw "same_word s p p" { apply same_self "s" "m"; assumption }
  note no earlier_same "s" "p" "p"; absurd
qed

theorem list_step: !s m p l q k. naming s m ==> ordered s m (Tcons (Tyvar (m p)) l) ==> ordered s m (Tcons (Tyvar (m q)) k) ==> (!n. tyfree (Tcons (Tyvar (m p)) l) n <=> tyfree (Tcons (Tyvar (m q)) k) n) ==>
  m p = m q /\ !n. tyfree l n <=> tyfree k n
proof
  intro; have ra "rises s m (Tcons (Tyvar (m p)) l)" { apply ordered_rises >> assumption }; have rb "rises s m (Tcons (Tyvar (m q)) k)" { apply ordered_rises >> assumption }
  simp_at h4 [tyfree_def]; have e "m p = m q" { apply heads_same "s" "m" "p" "q" "l" "k" >> assumption }
  have na "~tyfree l (m p)" { apply never_twice "s" "m" >> assumption }; have nb "~tyfree k (m q)" { apply never_twice "s" "m" >> assumption }
  conjs { assumption }
  intro; have x "m p = n \/ tyfree l n <=> m q = n \/ tyfree k n" { apply h4 }
  by_cases "m p = n" { have nn "n = m p" { arith }; have y1 "~tyfree l n" { intro; have t "tyfree l (m p)" { rewrite [h5]; assumption }; absurd }; have y2 "~tyfree k n" { intro; have mq "m q = n" { arith }; have t "tyfree k (m q)" { rewrite [mq]; assumption }; absurd }; split { intro; absurd } { intro; absurd } }
  have z "~(m q = n)" { arith }; simp_at x [h5, z]; assumption
qed

theorem cons_parts: !a b c d. Tcons a b = Tcons c d ==> a = c /\ b = d
proof intro; simp_at h1 []; conjs >> assumption qed

theorem list_same: !l r s m v. (!v. ordered s m l ==> ordered s m v ==> (!n. tyfree l n <=> tyfree v n) ==> l = v) ==> naming s m ==>
  ordered s m (Tcons r l) ==> ordered s m v ==> (!n. tyfree (Tcons r l) n <=> tyfree v n) ==> Tcons r l = v
proof
  intro; have a "Tcons r l = Tnil \/ ?p l'. Tcons r l = Tcons (Tyvar (m p)) l' /\ ordered s m l'" { apply ordered_shape; assumption }
  have b "v = Tnil \/ ?p l. v = Tcons (Tyvar (m p)) l /\ ordered s m l" { apply ordered_shape; assumption }
  have ra "rises s m (Tcons r l)" { apply ordered_rises >> assumption }; have rb "rises s m v" { apply ordered_rises >> assumption }
  cases a { simp_at h6 []; absurd }
  have eu "Tcons r l = Tcons (Tyvar (m p)) l'" { assumption }
  have fu "tyfree (Tcons r l) (m p)" { rewrite [eu]; simp [tyfree_def] }
  have fv "tyfree v (m p)" { apply iff_to "tyfree (Tcons r l) (m p)" { apply h5 } { assumption } }
  cases b { have nv "v = Tnil" { assumption }; simp_at fv [nv, tyfree_def]; absurd }
  have ev "v = Tcons (Tyvar (m p')) l''" { assumption }
  have os "ordered s m (Tcons (Tyvar (m p)) l')" { have sy "Tcons (Tyvar (m p)) l' = Tcons r l" { rewrite [eu] }; rewrite [sy]; assumption }
  have ot "ordered s m (Tcons (Tyvar (m p')) l'')" { have sy "Tcons (Tyvar (m p')) l'' = v" { rewrite [ev] }; rewrite [sy]; assumption }
  have fr "!n. tyfree (Tcons (Tyvar (m p)) l') n <=> tyfree (Tcons (Tyvar (m p')) l'') n" { intro; have s1 "Tcons (Tyvar (m p)) l' = Tcons r l" { rewrite [eu] }; have s2 "Tcons (Tyvar (m p')) l'' = v" { rewrite [ev] }; rewrite [s1, s2]; apply h5 }
  have st "m p = m p' /\ !n. tyfree l' n <=> tyfree l'' n" { apply list_step "s" >> assumption }; cases st
  have cp "r = Tyvar (m p) /\ l = l'" { apply cons_parts; assumption }; cases cp
  have rr "r = Tyvar (m p)" { assumption }; have ll "l = l'" { assumption }
  have os2 "ordered s m l" { rewrite [ll]; assumption }
  have ih "l = l''" { apply h1 >> { assumption | { rewrite [ll]; assumption } } }
  have mm "m p = m p'" { assumption }
  rewrite [ev, rr, ih, mm]
qed

theorem empty_same: !s m v. ordered s m v ==> (!n. tyfree Tnil n <=> tyfree v n) ==> Tnil = v
proof
  intro; have b "v = Tnil \/ ?p l. v = Tcons (Tyvar (m p)) l /\ ordered s m l" { apply ordered_shape; assumption }
  cases b { rewrite [h3] }
  have fv "tyfree Tnil (m p)" { apply iff_from "tyfree Tnil (m p)" "tyfree v (m p)" { apply h2 } { rewrite [h3]; simp [tyfree_def] } }
  simp_at fv [tyfree_def]; absurd
qed

theorem ordered_same: !u s m v. naming s m ==> ordered s m u ==> ordered s m v ==> (!n. tyfree u n <=> tyfree v n) ==> u = v
proof
  apply hol_induct >> { intro; { { apply empty_same "s" "m" >> assumption } | { apply list_same "x1" "x0" "s" "m" >> { assumption | { intro; apply h2 "s" "m" >> assumption } } } |
    { have o "ordered s m (Prim x0)" { assumption }; note a ordered_shape "s" "m" "Prim x0"; simp_at a []; absurd } | { have o "ordered s m (Made x0 x1 x2)" { assumption }; note a ordered_shape "s" "m" "Made x0 x1 x2"; simp_at a []; absurd } | { have o "ordered s m (Tyvar x0)" { assumption }; note a ordered_shape "s" "m" "Tyvar x0"; simp_at a []; absurd } | { have o "ordered s m (Tyapp x0 x1)" { assumption }; note a ordered_shape "s" "m" "Tyapp x0 x1"; simp_at a []; absurd } | { have o "ordered s m (Arrow x0 x1)" { assumption }; note a ordered_shape "s" "m" "Arrow x0 x1"; simp_at a []; absurd } | { have o "ordered s m (Bound x0 x1)" { assumption }; note a ordered_shape "s" "m" "Bound x0 x1"; simp_at a []; absurd } | { have o "ordered s m (Free x0 x1)" { assumption }; note a ordered_shape "s" "m" "Free x0 x1"; simp_at a []; absurd } | { have o "ordered s m (Con x0 x1 x2)" { assumption }; note a ordered_shape "s" "m" "Con x0 x1 x2"; simp_at a []; absurd } | { have o "ordered s m (Comb x0 x1)" { assumption }; note a ordered_shape "s" "m" "Comb x0 x1"; simp_at a []; absurd } | { have o "ordered s m (Lam x0 x1)" { assumption }; note a ordered_shape "s" "m" "Lam x0 x1"; simp_at a []; absurd } | { probe; fail } } }
qed
