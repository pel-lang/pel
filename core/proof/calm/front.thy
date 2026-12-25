theorem hushed_code: !code (f:num -> instr) p. installed code f p ==> all_keep_sp code ==> installed code (hushed f) p
proof
  apply code_induct
  { intro; rewrite [installed_def] }
  { intro; unfold_at h2 [installed_def]; unfold_at h3 [all_keep_sp_def]; rewrite [installed_def]; split { apply hushed_is >> assumption } { apply h1 >> assumption } }
qed

theorem agrees_same: !lo top s t. agrees lo top s t ==> same_on (\x. ~under_sp lo top x) s t
proof
  intro; unfold_at h1 [agrees_def]; unfold [same_on_def]
  exists "r"; exists "z"; exists "c"; exists "p"; exists "h"; exists "g"; exists "nf"; exists "vf"
  split { assumption }; split { assumption }
  intro; have far "!q. ~(lo <= q /\ q < top) ==> g q = h q" { assumption }; apply far; unfold_at h4 [under_sp_def]; assumption
qed

theorem stir_same: !s t lo g. same_on (\x. ~under_sp lo (stack_top s) x) s t ==> stirred s lo g = stirred t lo g
proof
  intro; unfold_at h1 [same_on_def]
  have a "s = Mach r z c p h nf vf" { assumption }; have b "t = Mach r z c p g' nf vf" { assumption }
  have near "!q. ~under_sp lo (stack_top s) q ==> g' q = h q" { assumption }; unfold_at near [a, stack_top_def, under_sp_def]
  rewrite [a, b, stirred_def]
  have e "(\x. if lo <= x /\ x < r 31 then g x else h x) = (\x. if lo <= x /\ x < r 31 then g x else g' x)" { ext; by_cases "lo <= x /\ x < r 31" { simp } { have same "g' x = h x" { apply h4; assumption }; simp [same] } }
  rewrite [e]
qed

define begun (s:mach) (k:num -> mach) n i = if i = 0 then s else k (n + i);

theorem begun_on: !R W lo g k n s. disturbed R W lo g k ==> same_on (\x. ~under_sp lo (stack_top s) x) s (k n) ==> disturbed R W lo (\i. g (n + i)) (begun s k n)
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro
  have next "n + SUC n' = SUC (n + n')" { arith }
  have here_ "begun s k n (SUC n') = k (SUC (n + n'))" { simp [begun_def, next] }
  have on "k (SUC (n + n')) = dstep (stirred (k (n + n')) lo (g (n + n'))) R W" { apply h1 }
  rewrite [here_, on]
  by_cases "n' = 0"
  { have z "n' = 0" { assumption }; have e "n + 0 = n" { arith }; have same "stirred s lo (g n) = stirred (k n) lo (g n)" { apply stir_same; assumption }; simp [begun_def, z, e, same] }
  { have z "~(n' = 0)" { assumption }; simp [begun_def, z] }
qed

theorem covered_fronted: !n (low:(num -> num) -> (num -> num) -> num -> num) (bound:(num -> bool) -> (num -> num) -> (num -> num) -> bool) code lead k' entry effect laws room outer after laws'' rest.
  extent lead = n ==> size code = n ==> all_keep_sp code ==> (!p. aligned p ==> aligned (p + n)) ==>
  (!h p. aligned p /\ loaded lead h p ==> installed code (fetch h) p) ==>
  (!r h. low r h 30 = r 30) ==> (!r h. low r h 31 = r 31) ==>
  (!f R W r z c p h nf vf P. installed code f p ==> p + n < WORD ==> bound R r h ==>
    returns f R W (Mach (low r h) z c (p + n) h nf vf) P ==> returns f R W (Mach r z c p h nf vf) P) ==>
  covered k' entry effect laws room rest ==>
  (!R W r h. outer R W r h ==> room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room /\
    bound (off_stack R (DIFF (r 31) room) (r 31)) r h /\ entry R W (low r h) h) ==>
  (!r h t. effect (low r h) h t ==> promises k' laws (low r h) h t ==> after r h t /\ promises k' laws'' r h t) ==>
  covered k' outer after laws'' room (join lead rest)
proof
  intro; unfold [covered_def]; rewrite [grouped_size, h1]; intro
  have given "room <= r 31 /\ permits R (DIFF (r 31) room) room /\ permits W (DIFF (r 31) room) room /\ bound (off_stack R (DIFF (r 31) room) (r 31)) r h /\ entry R W (low r h) h" { apply h10; assumption }
  cases given
  have parts "loaded lead h p /\ loaded rest h (p + extent lead)" { apply grouped_load; assumption }
  unfold_at parts [h1]
  have long "extent (join lead rest) = n + extent rest" { rewrite [grouped_size, h1] }
  have lead_in "installed code (within p (p + extent (join lead rest)) (fetch h)) p" { rewrite [long]; apply installed_within { apply h5 >> assumption } { arith } { arith } }
  have start_ "calms (byte_in (DIFF (r 31) room) room) (within p (p + extent (join lead rest)) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c p h nf vf) (\t. t = Mach (low r h) z c (p + n) h nf vf)"
  { apply calms_lift; apply h8 { apply hushed_code >> assumption } { arith } { assumption } { apply leave; apply calms_leave; rewrite [reflexive] } }
  have first "comes_to (\t. t = Mach (low r h) z c (p + n) h nf vf) lo (DIFF (r 31) room) (r 31) p (p + extent (join lead rest)) W h k"
  { apply run_here "room" "join lead rest" "\t. t = Mach (low r h) z c (p + n) h nf vf" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> { assumption | { rewrite [long]; assumption } } }
  unfold_at first [comes_to_def, gets_to_def]
  obtain "?s. s = Mach (low r h) z c (p + n) h nf vf" { exists "Mach (low r h) z c (p + n) h nf vf"; rewrite [reflexive] }
  have es "s = Mach (low r h) z c (p + n) h nf vf" { assumption }
  have top_ "stack_top s = r 31" { rewrite [es, stack_top_def]; apply h7 }
  have at_ "place_of s = p + n" { rewrite [es, place_of_def] }
  have near "same_on (\x. ~under_sp lo (stack_top s) x) s (k n')"
  { have raw "same_under lo (stack_top t) t (k n')" { assumption }; have et "t = s" { rewrite [es]; assumption }; unfold_at raw [et, same_under_def]; assumption }
  have before "!m. m < n' ==> p <= place_of (k m) /\ place_of (k m) < p + extent (join lead rest)" { assumption }
  have levels "!m. m <= n' ==> DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { assumption }
  have goes "disturbed R W lo (\i. g (n' + i)) (begun s k n')" { apply begun_on >> assumption }
  have reach "!q. p + n <= q ==> q < p + n + extent rest ==> p <= q /\ q < p + (n + extent rest)" { intro; split >> arith }
  have dry "untouched W (p + n) (p + n + extent rest)" { unfold [untouched_def]; intro; have w "untouched W p (p + (n + extent rest))" { assumption }; unfold_at w [untouched_def]; have all "!q. p <= q /\ q < p + (n + extent rest) ==> ~W q" { assumption }; have no "~W q" { apply all >> arith }; absurd }
  have seen "readable_image R (p + n) rest"
  { have w "readable_image R p (join lead rest)" { assumption }; unfold_at w [readable_image_def, permits_def, long]; unfold [readable_image_def, permits_def]; intro
    have all "!i. i < n + extent rest ==> R (p + i)" { assumption }; have same "p + n + i = p + (n + i)" { arith }; rewrite [same]; apply all; arith }
  have link "low r h 30 = r 30" { apply h6 }
  have sp "low r h 31 = r 31" { apply h7 }
  have beyond "low r h 30 < p + n \/ p + n + extent rest <= low r h 30" { rewrite [link]; cases h17 { left; arith } { right; arith } }
  have second_ "?j u. (!m. m < j ==> p + n <= place_of (begun s k n' m) /\ place_of (begun s k n' m) < p + n + extent rest) /\ (!m. m <= j ==> stack_top (begun s k n' m) <= low r h 31 /\ low r h 31 <= stack_top (begun s k n' m) + room) /\ agrees lo (low r h 31) u (begun s k n' j) /\ effect (low r h) h u /\ promises k' laws (low r h) h u"
  { unfold_at h9 [covered_def]
    apply h9 "R" "W" "low r h" "z" "c" "p + n" "h" "nf" "vf" "lo" "\i. g (n' + i)" "begun s k n'"
    { apply h4; assumption } { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { rewrite [sp]; assumption } { rewrite [sp]; assumption }
    { intro; apply h21 } { have z0 "0 = 0" { arith }; simp [begun_def]; assumption } { assumption } }
  unfold_at second_ [sp]
  have after_places "!m. m < j ==> p + n <= place_of (begun s k n' m) /\ place_of (begun s k n' m) < p + n + extent rest" { assumption }
  have after_levels "!m. m <= j ==> stack_top (begun s k n' m) <= r 31 /\ r 31 <= stack_top (begun s k n' m) + room" { assumption }
  have same_at "place_of (k n') = p + n" { have e "place_of s = place_of (k n')" { apply same_place "\x. ~under_sp lo (stack_top s) x"; assumption }; arith }
  have later "!d. 0 < d ==> begun s k n' d = k (n' + d)" { intro; have z "~(d = 0)" { arith }; simp [begun_def, z] }
  have zero "begun s k n' 0 = s" { simp [begun_def] }
  exists "n' + j"; exists "u"
  split
  { intro_as "m"; take "within_"; by_cases "m < n'"
    { have two "p <= place_of (k m) /\ place_of (k m) < p + extent (join lead rest)" { apply before; assumption }; unfold_at two [long]; split >> assumption }
    { have cut_ "m = n' + DIFF m n'" { apply diff_spec; arith }; have less "DIFF m n' < j" { arith }
      by_cases "DIFF m n' = 0"
      { have e "m = n'" { arith }; have two "p + n <= place_of (begun s k n' 0) /\ place_of (begun s k n' 0) < p + n + extent rest" { apply after_places; arith }; unfold_at two [zero, at_]; rewrite [e, same_at]; split >> arith }
      { have e "begun s k n' (DIFF m n') = k (n' + DIFF m n')" { apply later; arith }; have two "p + n <= place_of (begun s k n' (DIFF m n')) /\ place_of (begun s k n' (DIFF m n')) < p + n + extent rest" { apply after_places; assumption }; have back_ "n' + DIFF m n' = m" { arith }; unfold_at two [e, back_]; split >> arith } } }
  split
  { intro_as "m"; take "within_"; by_cases "m <= n'"
    { have two "DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { apply levels; assumption }; have back_ "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }; cases two; split { assumption } { arith } }
    { have cut_ "m = n' + DIFF m n'" { apply diff_spec; arith }
      have e "begun s k n' (DIFF m n') = k (n' + DIFF m n')" { apply later; arith }; have two "stack_top (begun s k n' (DIFF m n')) <= r 31 /\ r 31 <= stack_top (begun s k n' (DIFF m n')) + room" { apply after_levels; arith }; have back_ "n' + DIFF m n' = m" { arith }; unfold_at two [e, back_]; split >> assumption } }
  split
  { by_cases "j = 0"
    { have ej "j = 0" { assumption }; have a "agrees lo (r 31) u (begun s k n' j)" { assumption }; unfold_at a [ej, zero]
      have one "same_on (\x. ~under_sp lo (r 31) x) u s" { apply agrees_same; assumption }
      unfold_at near [top_]; have two "same_on (\x. ~under_sp lo (r 31) x) s (k n')" { assumption }
      have end_ "n' + j = n'" { arith }; rewrite [end_]; apply same_alike; apply same_on_trans "\x. ~under_sp lo (r 31) x" "u" "s" >> assumption }
    { have e "begun s k n' j = k (n' + j)" { apply later; arith }; have a "agrees lo (r 31) u (begun s k n' j)" { assumption }; unfold_at a [e]; assumption } }
  apply h11 >> assumption
qed

theorem permits_above: !R lo s n. permits R s n ==> permits (off_stack R lo s) s n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { apply h1; assumption } { intro; arith }
qed

theorem covered_weaker: !k' inner given laws room image granted wanted laws''.
  covered k' inner given laws room image ==>
  (!R W r h. granted R W r h ==> inner R W r h) ==>
  (!r h t. given r h t ==> promises k' laws r h t ==> wanted r h t /\ promises k' laws'' r h t) ==>
  covered k' granted wanted laws'' room image
proof
  intro; unfold [covered_def]; intro
  have ends "?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\ agrees lo (r 31) t (k n) /\ given r h t /\ promises k' laws r h t"
  { unfold_at h1 [covered_def]; apply h1 "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> { assumption | { apply h2; assumption } } }
  cases ends
  exists "n"; exists "t"; split { assumption }; split { assumption }; split { assumption }; apply h3 >> assumption
qed
