define spec_first_difference_fit (g:num -> (num -> num) -> num -> num -> (num -> num) -> num -> num -> num) = (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((g a6 a0 a1 a2 a3 a4 a5) < a6) then (g a6 a0 a1 a2 a3 a4 a5) else (if ((a0 (a1 + a6)) = (a3 (a4 + a6))) then (a6 + 1) else a6)));
define spec_first_difference (a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) = (@g. spec_first_difference_fit g) a6 a0 a1 a2 a3 a4 a5;

theorem spec_first_difference_holds: spec_first_difference_fit (@g. spec_first_difference_fit g)
proof
  use num_rec "\(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). 0" "\(g:(num -> num) -> num -> num -> (num -> num) -> num -> num -> num) (a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num) . (if ((g a0 a1 a2 a3 a4 a5) < a6) then (g a0 a1 a2 a3 a4 a5) else (if ((a0 (a1 + a6)) = (a3 (a4 + a6))) then (a6 + 1) else a6))"
  have some "spec_first_difference_fit g"
  { unfold [spec_first_difference_fit_def]; split
    { intro; simp }
    { intro; have next "a6 + 1 = SUC a6" { arith }; rewrite [next, h2] } }
  use select_ax "\g. spec_first_difference_fit g" "g"
  assumption
qed
theorem spec_first_difference_open: !g. spec_first_difference_fit g ==> (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). g (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((g a6 a0 a1 a2 a3 a4 a5) < a6) then (g a6 a0 a1 a2 a3 a4 a5) else (if ((a0 (a1 + a6)) = (a3 (a4 + a6))) then (a6 + 1) else a6)))
proof intro; unfold_at h1 [spec_first_difference_fit_def]; conjs >> assumption qed
theorem spec_first_difference_unfold: (!(a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_first_difference 0 a0 a1 a2 a3 a4 a5 = 0) /\ (!(a6:num) (a0:num -> num) (a1:num) (a2:num) (a3:num -> num) (a4:num) (a5:num). spec_first_difference (a6 + 1) a0 a1 a2 a3 a4 a5 = (if ((spec_first_difference a6 a0 a1 a2 a3 a4 a5) < a6) then (spec_first_difference a6 a0 a1 a2 a3 a4 a5) else (if ((a0 (a1 + a6)) = (a3 (a4 + a6))) then (a6 + 1) else a6)))
proof unfold [spec_first_difference_def]; apply spec_first_difference_open "@g. spec_first_difference_fit g"; apply spec_first_difference_holds qed
theorem spec_first_difference_zero_0: !a0 a1 a2 a3 a4 a5. (spec_first_difference 0 a0 a1 a2 a3 a4 a5) = 0
proof intro; rewrite [spec_first_difference_unfold] qed
theorem spec_first_difference_next_0: !a6 a0 a1 a2 a3 a4 a5. ((spec_first_difference a6 a0 a1 a2 a3 a4 a5) < a6) ==> (spec_first_difference (a6 + 1) a0 a1 a2 a3 a4 a5) = (spec_first_difference a6 a0 a1 a2 a3 a4 a5)
proof intro; rewrite [spec_first_difference_unfold]; apply take_yes { assumption }; rewrite [reflexive] qed
theorem spec_first_difference_next_1: !a6 a0 a1 a2 a3 a4 a5. ~(((spec_first_difference a6 a0 a1 a2 a3 a4 a5) < a6)) ==> ((a0 (a1 + a6)) = (a3 (a4 + a6))) ==> (spec_first_difference (a6 + 1) a0 a1 a2 a3 a4 a5) = (a6 + 1)
proof intro; rewrite [spec_first_difference_unfold]; apply take_no { assumption }; apply take_yes { assumption }; rewrite [reflexive] qed
theorem spec_first_difference_next_2: !a6 a0 a1 a2 a3 a4 a5. ~(((spec_first_difference a6 a0 a1 a2 a3 a4 a5) < a6)) ==> ~(((a0 (a1 + a6)) = (a3 (a4 + a6)))) ==> (spec_first_difference (a6 + 1) a0 a1 a2 a3 a4 a5) = a6
proof intro; rewrite [spec_first_difference_unfold]; apply take_no { assumption }; apply take_no { assumption }; rewrite [reflexive] qed

theorem spec_first_difference_full: !(a0:num -> num) a1 a2 (a3:num -> num) a4 a5 n.
  spec_first_difference n a0 a1 a2 a3 a4 a5 <= n /\ (!k. k < spec_first_difference n a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)) /\ (spec_first_difference n a0 a1 a2 a3 a4 a5 < n ==> ~(a0 (a1 + (spec_first_difference n a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference n a0 a1 a2 a3 a4 a5))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have first "spec_first_difference 0 a0 a1 a2 a3 a4 a5 <= 0 /\ (!k. k < spec_first_difference 0 a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)) /\ (spec_first_difference 0 a0 a1 a2 a3 a4 a5 < 0 ==> ~(a0 (a1 + (spec_first_difference 0 a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference 0 a0 a1 a2 a3 a4 a5))))"
  { have none "spec_first_difference 0 a0 a1 a2 a3 a4 a5 = 0" { apply spec_first_difference_zero_0 }
    rewrite [none]; split { arith } { split { intro; arith } { intro; { arith | absurd } } } }
  have step "!n. (spec_first_difference n a0 a1 a2 a3 a4 a5 <= n /\ (!k. k < spec_first_difference n a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)) /\ (spec_first_difference n a0 a1 a2 a3 a4 a5 < n ==> ~(a0 (a1 + (spec_first_difference n a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference n a0 a1 a2 a3 a4 a5))))) ==> spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 <= (n + 1) /\ (!k. k < spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)) /\ (spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 < (n + 1) ==> ~(a0 (a1 + (spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5))))"
  { intro1; intro1; cases h1
    have low "spec_first_difference n a0 a1 a2 a3 a4 a5 <= n" { assumption }
    have same "!k. k < spec_first_difference n a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)" { assumption }
    have other "spec_first_difference n a0 a1 a2 a3 a4 a5 < n ==> ~(a0 (a1 + (spec_first_difference n a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference n a0 a1 a2 a3 a4 a5)))" { assumption }
    cases "spec_first_difference n a0 a1 a2 a3 a4 a5 < n"
    { have next "spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 = spec_first_difference n a0 a1 a2 a3 a4 a5" { apply spec_first_difference_next_0; assumption }
      rewrite [next]; split { arith } { split { assumption } { intro1; apply other; assumption } } }
    { have ends "spec_first_difference n a0 a1 a2 a3 a4 a5 = n" { arith }
      cases "a0 (a1 + n) = a3 (a4 + n)"
      { have next "spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 = n + 1" { apply spec_first_difference_next_1 >> assumption }
        rewrite [next]; split { arith } { split
          { intro; cases "k = n" { have here "a0 (a1 + k) = a3 (a4 + k)" { simp }; assumption } { have less "k < spec_first_difference n a0 a1 a2 a3 a4 a5" { arith }; apply same; assumption } }
          { intro; { arith | absurd } } } }
      { have next "spec_first_difference (n + 1) a0 a1 a2 a3 a4 a5 = n" { apply spec_first_difference_next_2 >> assumption }
        rewrite [next]; split { arith } { split
          { intro; have less "k < spec_first_difference n a0 a1 a2 a3 a4 a5" { arith }; apply same; assumption }
          { intro1; assumption } } } } }
  cases first; apply count_up >> assumption
qed

theorem same_bytes_place: !a0 a1 a2 a3 a4 a5.
  same_bytes a0 a1 a2 a3 a4 a5 = (if a2 = a5 then (if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) else 0)
proof
  intro; cases "a2 = a5"
  { note whole spec_first_difference_full "a0" "a1" "a2" "a3" "a4" "a5" "a2"; cases whole
    have low "spec_first_difference a2 a0 a1 a2 a3 a4 a5 <= a2" { assumption }
    have same "!k. k < spec_first_difference a2 a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)" { assumption }
    have other "spec_first_difference a2 a0 a1 a2 a3 a4 a5 < a2 ==> ~(a0 (a1 + (spec_first_difference a2 a0 a1 a2 a3 a4 a5)) = a3 (a4 + (spec_first_difference a2 a0 a1 a2 a3 a4 a5)))" { assumption }
    cases "spec_first_difference a2 a0 a1 a2 a3 a4 a5 = a2"
    { have left "same_bytes a0 a1 a2 a3 a4 a5 = 1"
      { apply equal_contents { assumption } { intro; have less "k < spec_first_difference a2 a0 a1 a2 a3 a4 a5" { arith }; apply same; assumption } }
      have inner "(if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) = 1" { apply take_yes { assumption } { rewrite [reflexive] } }
      have outer "(if a2 = a5 then (if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) else 0) = 1" { apply take_yes { assumption } { assumption } }
      rewrite [left, outer, reflexive] }
    { have less "spec_first_difference a2 a0 a1 a2 a3 a4 a5 < a2" { arith }
      have left "same_bytes a0 a1 a2 a3 a4 a5 = 0"
      { apply different_contents "spec_first_difference a2 a0 a1 a2 a3 a4 a5" { assumption } { arith } { apply other; assumption } }
      have inner "(if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) = 0" { apply take_no { assumption } { rewrite [reflexive] } }
      have outer "(if a2 = a5 then (if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) else 0) = 0" { apply take_yes { assumption } { assumption } }
      rewrite [left, outer, reflexive] } }
  { have left "same_bytes a0 a1 a2 a3 a4 a5 = 0" { apply different_size; assumption }
    have outer "(if a2 = a5 then (if (spec_first_difference a2 a0 a1 a2 a3 a4 a5) = a2 then 1 else 0) else 0) = 0" { apply take_no { assumption } { rewrite [reflexive] } }
    rewrite [left, outer, reflexive] }
qed

theorem lemma_first_difference_place_0: !(h:num -> num) a0 a1 a2 a3 a4 a5 a6. ((spec_first_difference a6 a0 a1 a2 a3 a4 a5) <= a6)
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; note whole spec_first_difference_full "a0" "a1" "a2" "a3" "a4" "a5" "a6"; cases whole
  assumption
qed

theorem lemma_first_difference_place_1: !(h:num -> num) a0 a1 a2 a3 a4 a5 a6. (((spec_first_difference a6 a0 a1 a2 a3 a4 a5) < a6) ==> ~((a0 (a1 + (spec_first_difference a6 a0 a1 a2 a3 a4 a5))) = (a3 (a4 + (spec_first_difference a6 a0 a1 a2 a3 a4 a5)))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; note whole spec_first_difference_full "a0" "a1" "a2" "a3" "a4" "a5" "a6"; cases whole
  assumption
qed

theorem lemma_first_difference_place_2: !(h:num -> num) a0 a1 a2 a3 a4 a5 a6. (!v0. 0 <= v0 ==> v0 < a6 ==> (v0 < (spec_first_difference a6 a0 a1 a2 a3 a4 a5)) ==> ((a0 (a1 + v0)) = (a3 (a4 + v0))))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; note whole spec_first_difference_full "a0" "a1" "a2" "a3" "a4" "a5" "a6"; cases whole
  intro; have same "!k. k < spec_first_difference a6 a0 a1 a2 a3 a4 a5 ==> a0 (a1 + k) = a3 (a4 + k)" { assumption }; apply same; assumption
qed
