theorem inject: !m b n c. sane m b n c ==>
  !i j. i < c /\ j < c /\ real (nodes m b n) i /\ real (nodes m b n) j /\ tree (nodes m b n) i = tree (nodes m b n) j ==> i = j
proof
  intro
  have all "!w i j. i < w /\ i < c /\ j < c /\ real (nodes m b n) i /\ real (nodes m b n) j /\ tree (nodes m b n) i = tree (nodes m b n) j ==> i = j"
    { apply num_induct { intro; arith }
      { intro
        have ti "tag (tree (nodes m b n) i') = nodes m b n i' 0" { apply tag_tree "m" "b" "n" "c" >> assumption }
        have tj "tag (tree (nodes m b n) j') = nodes m b n j' 0" { apply tag_tree "m" "b" "n" "c" >> assumption }
        have kind "nodes m b n i' 0 = nodes m b n j' 0" { have a "nodes m b n i' 0 = tag (tree (nodes m b n) i')" { by [ti] }; rewrite [a, h13, tj] }
        have fi "spec_fine m b n i' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        have fj "spec_fine m b n j' = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
        have ih "!x y. x < i' /\ y < c /\ real (nodes m b n) x /\ real (nodes m b n) y /\ tree (nodes m b n) x = tree (nodes m b n) y ==> x = y" { intro; apply h7 >> { assumption | arith } }
        clear h7
        cases "nodes m b n i' 0 = 0" { have kj "nodes m b n j' 0 = 0" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_tyvar "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 2" { have kj "nodes m b n j' 0 = 2" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_arrow "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 3" { have kj "nodes m b n j' 0 = 3" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_free "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 5" { have kj "nodes m b n j' 0 = 5" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_bound "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 6" { have kj "nodes m b n j' 0 = 6" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_comb "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 7" { have kj "nodes m b n j' 0 = 7" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_lam "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 17" { have kj "nodes m b n j' 0 = 17" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_tcons "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 1" { have kj "nodes m b n j' 0 = 1" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_tyapp "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 4" { have kj "nodes m b n j' 0 = 4" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_con "m" "b" "n" "c" >> assumption } {
        cases "nodes m b n i' 0 = 18" { have kj "nodes m b n j' 0 = 18" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; assumption }; apply inject_made "m" "b" "n" "c" >> assumption } {
        have ei "nodes m b n i' 0 = 8 /\ nodes m b n i' 1 = 0" { unfold_at h11 [real_def]; cases h11 >> { arith | absurd | { conjs >> assumption } } }
        have ej "nodes m b n j' 0 = 8 /\ nodes m b n j' 1 = 0" 
          { have k8 "nodes m b n j' 0 = 8" { have back "nodes m b n j' 0 = nodes m b n i' 0" { by [kind] }; rewrite [back]; cases ei; assumption }
            unfold_at h12 [real_def]; cases h12 >> { arith | { conjs >> assumption } } }
        apply nil_same "m" "b" "n" "c" >> { assumption | meson } } } } } } } } } } } } }
  apply all "i + 1" >> { assumption | arith }
qed
