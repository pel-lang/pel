theorem folded_path: !seed edge inv accumulate h p start bad slot.
  (!i a m. seed i a m ==> i = 0 /\ a slot = start) ==>
  (!i a m k b n. entails (edge i a m k b n)
    (k = i + 1 /\ accumulate (a slot) (h (p + i)) (b slot) /\ ~(b slot = bad))) ==>
  !i a m. tracked seed edge inv i a m ==>
    folded accumulate h p start i (a slot) /\ ((i = 0 /\ a slot = start) \/ (0 < i /\ ~(a slot = bad)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  apply visit_rule "seed" "edge" "inv" "\i a m. folded accumulate h p start i (a slot) /\ ((i = 0 /\ a slot = start) \/ (0 < i /\ ~(a slot = bad)))"
  { intro
    have first "i = 0 /\ a slot = start" { apply h1 "i" "a" "m"; assumption }
    cases first
    split { rewrite [h4, h5]; apply folded_rule1 } { left; split >> assumption } }
  { intro
    have next "k = i + 1 /\ accumulate (a slot) (h (p + i)) (b slot) /\ ~(b slot = bad)"
    { unfold_at h2 [entails_def]; apply h2 "i" "a" "m" "k" "b" "n"; assumption }
    cases next
    split
    { rewrite [h6]; apply folded_rule2 "accumulate" "h" "p" "start" "i" "a slot" >> assumption }
    { right; split >> { assumption | arith } } }
qed
