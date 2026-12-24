theorem typing_holds: typing
proof
  unfold [typing_def]; intro
  have t "sorted (tree (nodes m b n) i) 2 /\ typeof (tree (nodes m b n) i) = tree (nodes m b n) (nodes m b n i 3) /\ below (tree (nodes m b n) i) (nodes m b n i 5)"
    { apply term_typed "m" "b" "n" "c" >> { assumption | split >> assumption } }
  cases t; conjs >> assumption
qed
