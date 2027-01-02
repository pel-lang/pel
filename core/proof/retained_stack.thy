theorem restore_permits: !R b n s. permits R b n ==> b + n = s ==>
  with_frame (off_stack R b s) b s = R
proof
  intro; ext; rewrite [with_frame_def, off_stack_def]; split
  { take "in_"; cases in_ { assumption }
    { have at "x = b + DIFF x b" { apply diff_spec; arith }
      have ok "R (b + DIFF x b)" { apply may_access "R" "b" "n" >> { assumption | arith } }
      unfold_at ok [at]; assumption } }
  { intro; by_cases "b <= x /\ x < s" { right; split >> assumption } { left; split >> assumption } }
qed

theorem protected_lower: !n b q f R W (r:num -> num) z c p h nf vf P.
  f p = Subsp n ==> WADD p 4 = q ==> r 31 = b + n ==> r 31 < WORD ==> 0 < n ==>
  permits R b n ==> permits W b n ==> ordinary b n h ==>
  (!m. framed (byte_in b n) h m ==>
    returns (hushed f) R W (Mach (UPDATE r 31 b) z c q m nf vf)
      (\t. calms (byte_in b n) f R W t P)) ==>
  calms (byte_in b n) f (off_stack R b (r 31)) (off_stack W b (r 31)) (Mach r z c p h nf vf) P
proof
  intro
  have low "WSUB (r 31) n = b"
  { have flat "WSUB (r 31) n = DIFF (r 31) n" { apply checked_sub >> arith }
    have full "r 31 = n + DIFF (r 31) n" { apply diff_spec; arith }
    arith }
  have rw "with_frame (off_stack R b (r 31)) b (r 31) = R" { apply restore_permits "R" "b" "n" >> { assumption | arith } }
  have ww "with_frame (off_stack W b (r 31)) b (r 31) = W" { apply restore_permits "W" "b" "n" >> { assumption | arith } }
  have inside "calms (byte_in b n) f (off_stack R b (r 31)) (off_stack W b (r 31)) (Mach r z c p (veil (byte_in b n) h h) nf vf) P"
  { apply calms_sink "n" "b" "q" { assumption } { assumption } { arith } { assumption }
    { intro; unfold [byte_in_def]; conjs >> arith }
    { unfold [tame_def]; intro
      have here "byte_in b n x" { assumption }; unfold_at here [byte_in_def]
      have at "x = b + DIFF x b" { apply diff_spec; arith }
      have small "h (b + DIFF x b) < 256" { apply typed_at "b" "n" >> { assumption | arith } }
      unfold_at small [at]; assumption }
    { intro; rewrite [rw, ww]; apply calms_lift; apply h9
      unfold [framed_def]; intro; apply veil_out; assumption }
    { assumption } }
  unfold_at inside [veil_self]; assumption
qed

theorem grants_restored: !R W X Y lo a b. grants R W X Y lo a ==>
  grants (off_stack R a b) (off_stack W a b) X Y lo b
proof
  intro; unfold_at h1 [grants_def]; unfold [grants_def, off_stack_def]
  have rd "!x. R x ==> X x" { assumption }
  have wr "!x. W x ==> Y x" { assumption }
  have old "!x. R x \/ W x ==> ~under_sp lo a x" { assumption }
  split { intro; apply rd; assumption }; split { intro; apply wr; assumption }
  intro1; intro1; intro1
  have area "under_sp lo b x" { assumption }; unfold_at area [under_sp_def]
  have either "R x /\ ~(a <= x /\ x < b) \/ W x /\ ~(a <= x /\ x < b)" { assumption }
  have before "x < a"
    { by_cases "x < a" { assumption }
      { have gone "a <= x /\ x < b" { split >> arith }; cases either >> absurd } }
  have safe "~under_sp lo a x" { apply old; cases either >> { { left; assumption } | { right; assumption } } }
  apply safe; unfold [under_sp_def]; split >> assumption
qed

theorem protected_late: !n b top q f R W (r:num -> num) z c p h nf vf P.
  f p = Subsp n ==> WADD p 4 = q ==> r 31 = top ==> top = b + n ==> top < WORD ==> 0 < n ==>
  permits R b n ==> permits W b n ==> ordinary b n h ==>
  (!m. framed (byte_in b n) h m ==>
    returns (hushed f) R W (Mach (UPDATE r 31 b) z c q m nf vf)
      (\t. calms (byte_in b n) f R W t P)) ==>
  returns (hushed f) (off_stack R b top) (off_stack W b top) (Mach r z c p h nf vf)
    (\t. calms (byte_in b n) f (off_stack R b top) (off_stack W b top) t P)
proof
  intro; apply leave
  have go_ "calms (byte_in b n) f (off_stack R b (r 31)) (off_stack W b (r 31)) (Mach r z c p h nf vf) P"
    { apply protected_lower "n" "b" "q" >> { assumption | arith } }
  unfold_at go_ [h3]; assumption
qed

theorem protected_raise: !n b q f R W (r:num -> num) z c p h nf vf P.
  f p = Addsp n ==> WADD p 4 = q ==> r 31 = b ==> b + n < WORD ==> 0 < n ==>
  returns (hushed f) (off_stack R b (b + n)) (off_stack W b (b + n)) (Mach (UPDATE r 31 (b + n)) z c q h nf vf)
    (\t. calms (byte_in b n) f (off_stack R b (b + n)) (off_stack W b (b + n)) t P) ==>
  returns (hushed f) R W (Mach r z c p h nf vf) (\t. calms (byte_in b n) f R W t P)
proof
  intro; apply leave
  apply calms_climb_with "off_stack R b (b + n)" "off_stack W b (b + n)" "n" "b + n" "q" { assumption } { apply wadd_small >> arith } { arith } { assumption }
    { intro; unfold [byte_in_def]; split >> arith } { assumption }
    { intro; apply grants_restored; unfold_at h7 [h3]; assumption }
  apply calms_lift; assumption
qed

theorem run_inside: !entry room image P R W r z c p h nf vf lo g k.
  calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c entry h nf vf) P ==>
  room <= r 31 ==> permits R (DIFF (r 31) room) room ==> permits W (DIFF (r 31) room) room ==> p + extent image < WORD ==>
  untouched W p (p + extent image) ==> readable_image R p image ==> lo + room <= r 31 ==> (!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q) ==>
  (!n q. g n q < 256) ==> k 0 = Mach r z c entry h nf vf ==> disturbed R W lo g k ==>
  comes_to P lo (DIFF (r 31) room) (r 31) p (p + extent image) W h k
proof
  intro
  have ran "calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c entry h nf vf) P" { assumption }
  have free_ "!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q" { assumption }
  have start_ "k 0 = Mach r z c entry h nf vf" { assumption }
  have own_r "!i. i < room ==> R (DIFF (r 31) room + i)" { have a "permits R (DIFF (r 31) room) room" { assumption }; unfold_at a [permits_def]; assumption }
  have own_w "!i. i < room ==> W (DIFF (r 31) room + i)" { have a "permits W (DIFF (r 31) room) room" { assumption }; unfold_at a [permits_def]; assumption }
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  have zone "!x. byte_in (DIFF (r 31) room) room x <=> DIFF (r 31) room <= x /\ x < r 31" { intro; unfold [byte_in_def]; split { intro; split >> arith } { intro; split >> arith } }
  have in_own "!x. DIFF (r 31) room <= x ==> x < r 31 ==> R x /\ W x"
  { intro; have e "DIFF (r 31) room + DIFF x (DIFF (r 31) room) = x" { have d "x = DIFF (r 31) room + DIFF x (DIFF (r 31) room)" { apply diff_spec; assumption }; arith }
    have small "DIFF x (DIFF (r 31) room) < room" { arith }
    have a "R (DIFF (r 31) room + DIFF x (DIFF (r 31) room))" { apply own_r; assumption }; have c_ "W (DIFF (r 31) room + DIFF x (DIFF (r 31) room))" { apply own_w; assumption }
    unfold_at a [e]; unfold_at c_ [e]; split >> assumption }
  have sees "!q. p <= q ==> q < p + extent image ==> R q /\ ~W q"
  { intro; split
    { have rd "!i. i < extent image ==> R (p + i)" { have w "readable_image R p image" { assumption }; unfold_at w [readable_image_def, permits_def]; assumption }
      have e "p + DIFF q p = q" { have d "q = p + DIFF q p" { apply diff_spec; assumption }; arith }; have small "DIFF q p < extent image" { arith }
      have at "R (p + DIFF q p)" { apply rd; assumption }; unfold_at at [e]; assumption }
    { have w "untouched W p (p + extent image)" { assumption }; unfold_at w [untouched_def]; have go_ "!q. p <= q /\ q < p + extent image ==> ~W q" { assumption }; apply go_ >> assumption } }
  have off_all "!q. p <= q ==> q < p + extent image ==> ~W q /\ ~under_sp lo (r 31) q"
  { intro; have rw "R q /\ ~W q" { apply sees >> assumption }; cases rw; split { assumption }
    intro; have u "under_sp lo (r 31) q" { assumption }; unfold_at u [under_sp_def]
    by_cases "q + room < r 31" { have n "~R q /\ ~W q" { apply free_ >> assumption }; cases n; absurd } { have o "R q /\ W q" { apply in_own >> arith }; cases o; absurd } }
  have fixed "!q (m:num -> num). (!x. ~(W x \/ under_sp lo (r 31) x) ==> m x = h x) ==> within p (p + extent image) (fetch h) q = Undefined \/ fetch m q = within p (p + extent image) (fetch h) q"
  { intro; apply fetch_fixed "\x. W x \/ under_sp lo (r 31) x"
    { unfold [untouched_def]; intro; intro
      have both "~W q /\ ~under_sp lo (r 31) q" { apply off_all >> assumption }; cases both
      have hit "W q \/ under_sp lo (r 31) q" { assumption }
      cases hit >> absurd }
    { assumption } }
  have where_ "!q. within p (p + extent image) (fetch h) q = Undefined \/ p <= q /\ q < p + extent image"
  { intro; unfold [within_def]; by_cases "p <= q /\ q + 4 <= p + extent image" { right; split { assumption } { arith } } { left; have n "~(p <= q /\ q + 4 <= p + extent image)" { assumption }; rewrite [n, cond_false] } }
  unfold_at ran [calms_def, calm_run_def]
    apply h13 "lo" "DIFF (r 31) room" "r 31" "R" "W" "h" "p" "p + extent image" "g" "k"
    { unfold [rooms_def]; split { arith } { split { assumption } { intro1; intro1; have zz "byte_in (DIFF (r 31) room) room x" { assumption }; unfold_at zz [zone]; apply in_own >> assumption } } }
    { rewrite [stack_top_def]; arith } { rewrite [stack_top_def]; arith }
    { rewrite [stack_top_def]; unfold [grants_def]
      split { intro1; intro1; have o "off_stack R (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; assumption }
      split { intro1; intro1; have o "off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; assumption }
      { intro1; intro1; intro1; have u "under_sp lo (r 31) x" { assumption }; unfold_at u [under_sp_def]
        have can "(R x \/ W x) /\ ~(DIFF (r 31) room <= x /\ x < r 31)" { have raw "off_stack R (DIFF (r 31) room) (r 31) x \/ off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; cases raw { have o "off_stack R (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; split { left; assumption } { assumption } } { have o "off_stack W (DIFF (r 31) room) (r 31) x" { assumption }; unfold_at o [off_stack_def]; split { right; assumption } { assumption } } }
        cases can; have no "~(DIFF (r 31) room <= x /\ x < r 31)" { assumption }
        have low_ "x + room < r 31" { by_cases "DIFF (r 31) room <= x" { have b "DIFF (r 31) room <= x /\ x < r 31" { split >> assumption }; absurd } { arith } }
        have n "~R x /\ ~W x" { apply free_ >> assumption }; cases n; have rw "R x \/ W x" { assumption }; cases rw >> absurd } }
    { unfold [codes_def]; split >> assumption }
    { unfold [leaves_rest_def]; rewrite [start_, memory_def]; intro; simp }
    { assumption }
    { rewrite [start_]; unfold [same_under_def]; apply twin_mach; intro; simp }
    { assumption }
qed

theorem guarded_inside: !room image P R W r z c p entry h nf vf lo g k.
  calms (byte_in (DIFF (r 31) room) room) (within p (p + extent image) (fetch h)) (off_stack R (DIFF (r 31) room) (r 31)) (off_stack W (DIFF (r 31) room) (r 31)) (Mach r z c entry h nf vf) P ==>
  (!t. P t ==> stack_top t = r 31) ==>
  room <= r 31 ==> permits R (DIFF (r 31) room) room ==> permits W (DIFF (r 31) room) room ==> p + extent image < WORD ==>
  untouched W p (p + extent image) ==> readable_image R p image ==> lo + room <= r 31 ==> (!q. lo <= q ==> q + room < r 31 ==> ~R q /\ ~W q) ==>
  (!n q. g n q < 256) ==> k 0 = Mach r z c entry h nf vf ==> disturbed R W lo g k ==>
  ?n t. (!m. m < n ==> p <= place_of (k m) /\ place_of (k m) < p + extent image) /\
    (!m. m <= n ==> stack_top (k m) <= r 31 /\ r 31 <= stack_top (k m) + room) /\
    agrees lo (r 31) t (k n) /\ P t
proof
  intro
  have got "comes_to P lo (DIFF (r 31) room) (r 31) p (p + extent image) W h k" { apply run_inside "entry" "room" "image" "P" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "lo" "g" "k" >> assumption }
  unfold_at got [comes_to_def, gets_to_def]
  have flat "stack_top t = r 31" { apply h2; assumption }
  have near "same_under lo (stack_top t) t (k n)" { assumption }; unfold_at near [flat, same_under_def]
  have levels "!m. m <= n ==> DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { assumption }
  have back "r 31 = room + DIFF (r 31) room" { apply diff_spec; assumption }
  exists "n"; exists "t"
  split { assumption }
  split { intro; have l "DIFF (r 31) room <= stack_top (k m) /\ stack_top (k m) <= r 31" { apply levels; assumption }; cases l; split { assumption } { arith } }
  split { apply same_alike; assumption }
  assumption
qed
