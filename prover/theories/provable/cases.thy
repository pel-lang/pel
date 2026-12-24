define poised m b n i =
  (i < 4294967295 /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ (!j. j < i /\ nodes m b n j 0 = 10 ==> stated (nodes m b n) j));

define claim_case k =
  !m b n i. poised m b n i /\ nodes m b n i 5 = k /\
    spec_rule m b n i (nodes m b n i 1) (nodes m b n i 2) k (nodes m b n i 6) (nodes m b n i 7) = 1 ==> stated (nodes m b n) i;

theorem rule_known: !m b n i h c u v w. spec_rule m b n i h c u v w = 1 ==> u < 18
proof
  intro; by_cases "u < 18" { assumption }
  { have no "!k. k < 18 ==> ~(u = k)" { intro; arith }
    have n0 "~(u = 0)" { arith }; have n1 "~(u = 1)" { arith }; have n2 "~(u = 2)" { arith }; have n3 "~(u = 3)" { arith }
    have n4 "~(u = 4)" { arith }; have n5 "~(u = 5)" { arith }; have n6 "~(u = 6)" { arith }; have n7 "~(u = 7)" { arith }
    have n8 "~(u = 8)" { arith }; have n9 "~(u = 9)" { arith }; have n10 "~(u = 10)" { arith }; have n11 "~(u = 11)" { arith }
    have n12 "~(u = 12)" { arith }; have n13 "~(u = 13)" { arith }; have n14 "~(u = 14)" { arith }; have n15 "~(u = 15)" { arith }
    have n16 "~(u = 16)" { arith }; have n17 "~(u = 17)" { arith }
    simp_at h1 [spec_rule_def, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17] }
qed

theorem fine_thm: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 10 ==>
  spec_link m b n i (nodes m b n i 1) = 1 /\ nodes m b n i 2 < i /\ spec_term m b n (nodes m b n i 2) = 1 /\ nodes m b n (nodes m b n i 2) 5 = 0 /\
  spec_isbool m b n (nodes m b n (nodes m b n i 2) 3) = 1 /\
  spec_rule m b n i (nodes m b n i 1) (nodes m b n i 2) (nodes m b n i 5) (nodes m b n i 6) (nodes m b n i 7) = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_proves_def]; unfold [nodes_def]; conjs >> assumption
qed

theorem rules_from_cases: (!k. k < 17 ==> claim_case k) ==> claim_rules
proof
  unfold [claim_rules_def]; intro
  have f "spec_fine m b n i = 1" { apply sane_at "m" "b" "n" "i + 1" >> { assumption | arith } }
  note a fine_thm "m" "b" "n" "i"
  have r "spec_rule m b n i (nodes m b n i 1) (nodes m b n i 2) (nodes m b n i 5) (nodes m b n i 6) (nodes m b n i 7) = 1" { meson }
  have low "nodes m b n i 5 < 18" { apply rule_known "m" "b" "n" "i" "nodes m b n i 1" "nodes m b n i 2" "nodes m b n i 5" "nodes m b n i 6" "nodes m b n i 7"; assumption }
  have not17 "~(nodes m b n i 5 = 17)"
    { intro; have z "spec_field m b n i 5 = 17" { have y "nodes m b n i 5 = 17" { assumption }; unfold_at y [nodes_def]; assumption }
      have k "spec_field m b n i 0 = 10" { have y "nodes m b n i 0 = 10" { assumption }; unfold_at y [nodes_def]; assumption }
      simp_at h6 [spec_recalled_def, z, k] }
  note c h1 "nodes m b n i 5"
  have case "claim_case (nodes m b n i 5)" { apply h1; arith }
  unfold_at case [claim_case_def]; apply h8 { unfold [poised_def]; conjs >> assumption } { rewrite [reflexive] } { assumption }
qed
