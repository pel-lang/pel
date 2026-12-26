theorem promised_place: !k laws r h t. promises k laws r h t ==> place_of t = r 30
proof
  intro; unfold_at h1 [promises_def]
  have all "!t. observed t k r v m ==> place_of t = r 30"
  { apply mach_induct; intro; unfold_at h3 [observed_def]; rewrite [place_of_def]; assumption }
  apply all; assumption
qed

theorem agrees_place: !lo top s t. agrees lo top s t ==> place_of s = place_of t
proof intro; unfold_at h1 [agrees_def]; rewrite [h1, h2, place_of_def] qed

define halts (R:num -> bool) (W:num -> bool) lo (g:num -> num -> num) (k:num -> mach) m = (dstep (stirred (k m) lo (g m)) R W = stirred (k m) lo (g m));

theorem stir_twice: !s lo g. stirred (stirred s lo g) lo g = stirred s lo g
proof
  apply mach_induct; intro; rewrite [stirred_def]
  have e "(\x. if lo <= x /\ x < x0 31 then g x else if lo <= x /\ x < x0 31 then g x else x4 x) = (\x. if lo <= x /\ x < x0 31 then g x else x4 x)" { ext; by_cases "lo <= x /\ x < x0 31" { simp } { simp } }
  rewrite [e]
qed

theorem stir_place: !s lo g. place_of (stirred s lo g) = place_of s
proof apply mach_induct; intro; rewrite [stirred_def, place_of_def] qed

theorem dstep_more: !s R W X Y. (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> dstep s R W = s \/ dstep s X Y = dstep s R W
proof
  apply mach_induct; intro; rewrite [dstep_def]; apply go_more >> assumption
qed

theorem first_one: !(P:num -> bool) m. P m ==> ?n. P n /\ !i. i < n ==> ~P i
proof
  intro1; apply wf_induct; intro_as "m"; take "less"; intro
  by_cases "?j. j < m /\ P j"
  { apply less "j" >> assumption }
  { exists "m"; split { assumption }; intro; intro; have none "~(?j. j < m /\ P j)" { assumption }; apply none; exists "i"; split >> assumption }
qed

theorem run_lesser: !X Y R W lo g k. disturbed X Y lo g k ==> (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> (!m. ~halts R W lo g k m) ==> disturbed R W lo g k
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro
  have on "dstep (stirred (k n) lo (g n)) R W = stirred (k n) lo (g n) \/ dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { apply dstep_more >> assumption }
  have not "~halts R W lo g k n" { apply h4 }; unfold_at not [halts_def]
  have step_ "k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { apply h1 }
  cases on { absurd } { have e "dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { assumption }; rewrite [step_]; assumption }
qed

define halted (m:num) (g:num -> num -> num) i = if i <= m then g i else g m;

define halting (m:num) lo (g:num -> num -> num) (k:num -> mach) i = if i <= m then k i else stirred (k m) lo (g m);

theorem run_halted: !X Y R W lo g k m. disturbed X Y lo g k ==> (!x. R x ==> X x) ==> (!x. W x ==> Y x) ==> halts R W lo g k m ==> (!i. i < m ==> ~halts R W lo g k i) ==>
  disturbed R W lo (halted m g) (halting m lo g k)
proof
  intro; unfold_at h1 [disturbed_def]; unfold [disturbed_def]; intro; unfold_at h4 [halts_def]
  by_cases "SUC n <= m"
  { have a "n <= m" { arith }; have b "n < m" { arith }
    have on "dstep (stirred (k n) lo (g n)) R W = stirred (k n) lo (g n) \/ dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { apply dstep_more >> assumption }
    have not "~halts R W lo g k n" { apply h5; assumption }; unfold_at not [halts_def]
    have step_ "k (SUC n) = dstep (stirred (k n) lo (g n)) X Y" { apply h1 }
    simp [halting_def, halted_def, h6, a]
    cases on { absurd } { have e "dstep (stirred (k n) lo (g n)) X Y = dstep (stirred (k n) lo (g n)) R W" { assumption }; { assumption | { rewrite [step_]; assumption } } } }
  { by_cases "n <= m"
    { have e "n = m" { arith }; have f_ "~SUC m <= m" { arith }; have g_ "m <= m" { arith }; simp [halting_def, halted_def, e, f_, g_]; { assumption | { rewrite [h4] } } }
    { simp [halting_def, halted_def, h6, h7]; { assumption | { rewrite [stir_twice, h4] } } } }
qed

theorem beside_off: !s room used a bytes R W h. constant_at a bytes R W h ==> room <= s ==> used <= room ==> permits W (DIFF s room) room ==>
  constant_at a bytes (off_stack R (DIFF s room) (DIFF s used)) (off_stack W (DIFF s room) (DIFF s used)) h
proof
  intro; unfold_at h1 [constant_at_def, permits_def, untouched_def]; unfold_at h4 [permits_def]; have low "used <= s" { arith }; unfold [constant_at_def, permits_def, untouched_def, off_stack_def]
  have dry "!q. a <= q /\ q < a + extent bytes ==> ~W q" { assumption }
  have open "!i. i < extent bytes ==> R (a + i)" { assumption }
  have wet "!i. i < room ==> W (DIFF s room + i)" { assumption }
  split { assumption }; split { assumption }
  split
  { intro; split { apply open; assumption } { intro
      have at "W (DIFF s room + DIFF (a + i) (DIFF s room))" { apply wet; diffs; arith }
      have same "DIFF s room + DIFF (a + i) (DIFF s room) = a + i" { diffs; arith }
      unfold_at at [same]
      have no "~W (a + i)" { apply dry >> arith }; absurd } }
  { intro; intro; have no "~W q" { apply dry >> assumption }; absurd }
qed

theorem covered_deeper_at: !p k' accepted effect laws used image n' requested shown claim room.
  covered_at p k' accepted effect laws used image ==> used <= room ==>
  (!R W r h. requested R W r h ==> room <= r 31 /\ permits W (DIFF (r 31) room) room /\ accepted (off_stack R (DIFF (r 31) room) (DIFF (r 31) used)) (off_stack W (DIFF (r 31) room) (DIFF (r 31) used)) r h) ==>
  (!R W r h t. requested R W r h ==> effect r h t ==> promises k' laws r h t ==> shown r h t /\ promises n' claim r h t) ==>
  covered_at p n' requested shown claim room image
proof
  intro; unfold [covered_at_def]; intro
  have from "room <= r 31 /\ permits W (DIFF (r 31) room) room /\ accepted (off_stack R (DIFF (r 31) room) (DIFF (r 31) used)) (off_stack W (DIFF (r 31) room) (DIFF (r 31) used)) r h" { apply h3; assumption }
  cases from
  have high "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have near "r 31 = used + DIFF (r 31) used" { apply diff_spec; arith }
  obtain "?A:num -> bool. A = off_stack R (DIFF (r 31) room) (DIFF (r 31) used)" { exists "off_stack R (DIFF (r 31) room) (DIFF (r 31) used)"; rewrite [reflexive] }
  obtain "?B:num -> bool. B = off_stack W (DIFF (r 31) room) (DIFF (r 31) used)" { exists "off_stack W (DIFF (r 31) room) (DIFF (r 31) used)"; rewrite [reflexive] }
  have ea "A = off_stack R (DIFF (r 31) room) (DIFF (r 31) used)" { assumption }
  have eb "B = off_stack W (DIFF (r 31) room) (DIFF (r 31) used)" { assumption }
  have ok "accepted A B r h" { rewrite [ea, eb]; assumption }
  have sub_a "!x. A x ==> R x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { intro; have in "A x" { assumption }; unfold_at in [ea, off_stack_def]; split >> assumption }
  have sub_b "!x. B x ==> W x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { intro; have in "B x" { assumption }; unfold_at in [eb, off_stack_def]; split >> assumption }
  have less_a "!x. A x ==> R x" { intro; have two "R x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { apply sub_a; assumption }; cases two; assumption }
  have less_b "!x. B x ==> W x" { intro; have two "W x /\ ~(DIFF (r 31) room <= x /\ x < DIFF (r 31) used)" { apply sub_b; assumption }; cases two; assumption }
  have free "untouched B p (p + extent image)" { have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; unfold [untouched_def]; intro; intro; have dry "~W q" { have all "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; apply all >> assumption }; have wet "W q" { apply less_b; assumption }; absurd }
  have dry "!q. p <= q ==> q < p + extent image ==> ~W q" { intro; have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; have all "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; have no "~W q" { apply all >> assumption }; absurd }
  have wet "!q. DIFF (r 31) room <= q ==> q < DIFF (r 31) used ==> W q"
  { intro; have w "permits W (DIFF (r 31) room) room" { assumption }; unfold_at w [permits_def]
    have e "DIFF (r 31) room + DIFF q (DIFF (r 31) room) = q" { have d "q = DIFF (r 31) room + DIFF q (DIFF (r 31) room)" { apply diff_spec; assumption }; arith }
    have at "W (DIFF (r 31) room + DIFF q (DIFF (r 31) room))" { have all "!i. i < room ==> W (DIFF (r 31) room + i)" { assumption }; apply all; arith }
    unfold_at at [e]; assumption }
  have seen "readable_image A p image"
  { have w "readable_image R p image" { assumption }; unfold_at w [readable_image_def, permits_def]; unfold [readable_image_def, permits_def]; intro
    have mine "R (p + i)" { have all "!i. i < extent image ==> R (p + i)" { assumption }; apply all; assumption }
    rewrite [ea, off_stack_def]; split { assumption }; intro
    have on "W (p + i)" { apply wet >> assumption }; have off "~W (p + i)" { apply dry >> arith }; absurd }
  have beyond "!q. lo <= q ==> q + used < r 31 ==> ~A q /\ ~B q"
  { intro; by_cases "q + room < r 31"
    { have no "~R q /\ ~W q" { apply h13 >> assumption }; cases no; split { intro; have a "R q" { apply less_a; assumption }; absurd } { intro; have a "W q" { apply less_b; assumption }; absurd } }
    { have hole "DIFF (r 31) room <= q /\ q < DIFF (r 31) used" { split >> arith }
      split { intro; have two "R q /\ ~(DIFF (r 31) room <= q /\ q < DIFF (r 31) used)" { apply sub_a; assumption }; cases two; absurd } { intro; have two "W q /\ ~(DIFF (r 31) room <= q /\ q < DIFF (r 31) used)" { apply sub_b; assumption }; cases two; absurd } } }
  have fits "lo + used <= r 31" { arith }
  have claim "!G K. K 0 = Mach r z c p h nf vf ==> disturbed A B lo G K ==> (!n q. G n q < 256) ==> ?n t. (!m. m < n ==> p <= place_of (K m) /\ place_of (K m) < p + extent image) /\ (!m. m <= n ==> stack_top (K m) <= r 31 /\ r 31 <= stack_top (K m) + used) /\ agrees lo (r 31) t (K n) /\ effect r h t /\ promises k' laws r h t"
  { intro; unfold_at h1 [covered_at_def]; apply h1 "A" "B" "r" "z" "c" "h" "nf" "vf" "lo" "G" "K" >> assumption }
  have finish "!n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) ==> (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used) ==> agrees lo (r 31) t (k n) ==> effect r h t ==> promises k' laws r h t ==> ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\ agrees lo (r 31) t (k n) /\ shown r h t /\ promises n' claim r h t"
  { intro; exists "n"; exists "t"; split { assumption }
    split { intro; have two "stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used" { have all "!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used" { assumption }; apply all; assumption }; cases two; split { assumption } { arith } }
    split { assumption }; apply h4 "R" "W" >> assumption }
  by_cases "?m. halts A B lo g k m"
  { have least "?n. halts A B lo g k n /\ !i. i < n ==> ~halts A B lo g k i" { apply first_one "\m. halts A B lo g k m" "m"; assumption }
    cases least
    have start "halting n lo g k 0 = Mach r z c p h nf vf" { have low "0 <= n" { arith }; simp [halting_def, low]; assumption }
    have goes "disturbed A B lo (halted n g) (halting n lo g k)" { apply run_halted "R" "W" >> assumption }
    have bytes "!x q. halted n g x q < 256" { intro; unfold [halted_def]; by_cases "x <= n" { have c_ "x <= n" { assumption }; simp [c_]; apply h14 } { have c_ "~x <= n" { assumption }; simp [c_]; apply h14 } }
    have got "?j t. (!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image) /\ (!m. m <= j ==> stack_top (halting n lo g k m) <= r 31 /\ r 31 <= stack_top (halting n lo g k m) + used) /\ agrees lo (r 31) t (halting n lo g k j) /\ effect r h t /\ promises k' laws r h t" { apply claim "halted n g" "halting n lo g k" >> assumption }
    cases got
    have still_in "!x. x <= n ==> halting n lo g k x = k x" { intro; have low "x <= n" { assumption }; simp [halting_def, low] }
    by_cases "j <= n"
    { apply finish "j" "t"
      { intro_as "x"; take "within_"; have e "halting n lo g k x = k x" { apply still_in; arith }; have two "p <= place_of (halting n lo g k x) /\ place_of (halting n lo g k x) < p + extent image" { have all "!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image" { assumption }; apply all; assumption }; unfold_at two [e]; split >> assumption }
      { intro_as "x"; take "within_"; have e "halting n lo g k x = k x" { apply still_in; arith }; have two "stack_top (halting n lo g k x) <= r 31 /\ r 31 <= stack_top (halting n lo g k x) + used" { have all "!m. m <= j ==> stack_top (halting n lo g k m) <= r 31 /\ r 31 <= stack_top (halting n lo g k m) + used" { assumption }; apply all; assumption }; unfold_at two [e]; split >> assumption }
      { have e "halting n lo g k j = k j" { apply still_in; assumption }; have a "agrees lo (r 31) t (halting n lo g k j)" { assumption }; unfold_at a [e]; assumption }
      { assumption } { assumption } }
    { have e "halting n lo g k n = k n" { apply still_in; arith }
      have two "p <= place_of (halting n lo g k n) /\ place_of (halting n lo g k n) < p + extent image" { have all "!m. m < j ==> p <= place_of (halting n lo g k m) /\ place_of (halting n lo g k m) < p + extent image" { assumption }; apply all; arith }
      unfold_at two [e]
      have last "halting n lo g k j = stirred (k n) lo (g n)" { have high_ "~j <= n" { assumption }; simp [halting_def, high_] }
      have a "agrees lo (r 31) t (halting n lo g k j)" { assumption }; unfold_at a [last]
      have same_place "place_of t = place_of (stirred (k n) lo (g n))" { apply agrees_place "lo" "r 31"; assumption }
      have there "place_of (stirred (k n) lo (g n)) = place_of (k n)" { apply stir_place }
      have back "place_of t = r 30" { apply promised_place "k'" "laws" "r" "h"; assumption }
      have here_ "r 30 = place_of (k n)" { arith }
      have wrong "F" { cases h10 >> arith }; absurd } }
  { have goes "disturbed A B lo g k" { apply run_lesser "R" "W" { assumption } { assumption } { assumption } { intro; intro; have none "~(?m. halts A B lo g k m)" { assumption }; apply none; exists "m"; assumption } }
    have got "?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\ (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + used) /\ agrees lo (r 31) t (k n) /\ effect r h t /\ promises k' laws r h t" { apply claim "g" "k" >> assumption }
    cases got; apply finish "n" "t" >> assumption }
qed

theorem covered_deeper: !k' accepted effect laws used image n' requested shown claim room.
  covered k' accepted effect laws used image ==> used <= room ==>
  (!R W r h. requested R W r h ==> room <= r 31 /\ permits W (DIFF (r 31) room) room /\ accepted (off_stack R (DIFF (r 31) room) (DIFF (r 31) used)) (off_stack W (DIFF (r 31) room) (DIFF (r 31) used)) r h) ==>
  (!R W r h t. requested R W r h ==> effect r h t ==> promises k' laws r h t ==> shown r h t /\ promises n' claim r h t) ==>
  covered n' requested shown claim room image
proof
  intro; apply covered_each; intro; apply covered_deeper_at "p" "k'" "accepted" "effect" "laws" "used" { apply covered_here; assumption } { assumption } { assumption } { assumption }
qed

theorem permits_level: !R a n d. permits R a n ==> permits (off_stack R d d) a n
proof
  intro; unfold_at h1 [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { apply h1; assumption } { intro; arith }
qed

theorem permits_aside: !room s R a n used. permits R a n ==> separate a n (DIFF s room) room ==> used <= room ==> room <= s ==>
  permits (off_stack R (DIFF s room) (DIFF s used)) a n
proof
  intro; unfold_at h1 [permits_def]; unfold_at h2 [separate_def]; unfold [permits_def, off_stack_def]; intro
  have deep_ "s = room + DIFF s room" { apply diff_spec; assumption }
  have high "s = used + DIFF s used" { apply diff_spec; arith }
  split { apply h1; assumption } { intro; cases h2 >> arith }
qed

theorem permits_beneath: !room R s used. permits R (DIFF s room) room ==> used <= room ==> room <= s ==>
  permits (off_stack R (DIFF s room) (DIFF s used)) (DIFF s used) used
proof
  intro; have own "permits R (DIFF s used) used" { apply shallow_permits "room" >> assumption }
  unfold_at own [permits_def]; unfold [permits_def, off_stack_def]; intro
  split { have all "!i. i < used ==> R (DIFF s used + i)" { assumption }; apply all; assumption } { intro; arith }
qed

theorem permits_none: !R a. permits R a 0
proof intro; unfold [permits_def]; intro; arith qed

theorem stirred_quiet: !s lo. stirred s lo (memory s) = s
proof
  apply mach_induct; intro; rewrite [stirred_def, memory_def]; simp
qed

theorem covered_quiet: !regs inputs effects laws room image.
  covered regs inputs effects laws room image ==>
  !R W (r:num -> num) z c p (h:num -> num) nf vf k.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==>
    untouched W p (p + extent image) ==> readable_image R p image ==>
    (r 30 < p \/ p + extent image <= r 30) ==>
    inputs R W r h ==> room <= r 31 ==>
    (!n q. memory (k n) q < 256) ==>
    k 0 = Mach r z c p h nf vf ==> (!n. k (SUC n) = dstep (k n) R W) ==>
    ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
      (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\
      agrees (DIFF (r 31) room) (r 31) t (k n) /\ effects r h t /\ promises regs laws r h t
proof
  intro; unfold_at h1 [covered_def]
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have run "disturbed R W (DIFF (r 31) room) (\n. memory (k n)) k"
  { unfold [disturbed_def]; intro; rewrite [stirred_quiet]; apply h12 }
  apply h1 "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "DIFF (r 31) room" "\n. memory (k n)" "k"
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { arith } { intro; have no "F" { arith }; absurd } { intro; apply h10 } { assumption } { assumption }
qed
