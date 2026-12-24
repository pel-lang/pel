theorem parts_env: !m b n i. spec_fine m b n i = 1 ==> nodes m b n i 0 = 16 ==>
  nodes m b n i 2 < i /\ nodes m b n i 3 < i /\ spec_maps m b n (nodes m b n i 1) (nodes m b n i 2) = 1
proof
  intro; unfold_at h1 [spec_fine_def, spec_shape_def]; unfold_at h2 [nodes_def]
  simp_at h1 [h2, yes, spec_hook_def, spec_chained_def]; unfold [nodes_def]; conjs >> assumption
qed

define good m b n c x r = (r < c /\ (nodes m b n x 0 = 3 ==> 3 <= nodes m b n r 0 /\ nodes m b n r 0 <= 7 /\ nodes m b n r 5 = 0 /\ nodes m b n r 3 = nodes m b n x 3) /\ (nodes m b n x 0 = 0 ==> nodes m b n r 0 <= 2));

theorem good_self: !m b n c x. sane m b n c /\ x < c ==> good m b n c x x
proof
  intro; unfold [good_def]
  have fx "spec_fine m b n x = 1" { apply sane_at "m" "b" "n" "c" >> assumption }
  conjs { assumption } { intro; note q parts_free "m" "b" "n" "x"; cases q; conjs >> { assumption | arith | rewrite [reflexive] } } { intro; arith }
qed

theorem good_maps: !m b n c x y. y < c /\ spec_maps m b n x y = 1 ==> good m b n c x y
proof
  intro; unfold_at h2 [spec_maps_def, spec_term_def, spec_sort_def]; simp_at h2 [yes]; unfold [good_def, nodes_def]
  cases h2 >> { conjs >> { assumption | { intro; conjs >> { assumption | arith } } | { intro; arith } } }
qed

theorem image_good: !m b n c x k e. sane m b n c /\ x < c /\ e < c ==> good m b n c x (spec_image k m b n e x)
proof
  intro
  have all "!k e. e < c ==> good m b n c x (spec_image k m b n e x)"
    { apply num_induct
      { intro; note u spec_image_unfold; cases u; have z "spec_image 0 m b n e' x = x" { apply h5 }; rewrite [z]; apply good_self >> assumption }
      { intro; have next "SUC n' = n' + 1" { arith }; note u spec_image_unfold; cases u
        have z "spec_image (SUC n') m b n e' x = (if ~(nodes m b n e' 0 = 16) then x else if nodes m b n e' 1 = x then nodes m b n e' 2 else spec_image n' m b n (nodes m b n e' 3) x)" { unfold [nodes_def]; rewrite [next, h7] }
        rewrite [z]
        cases "nodes m b n e' 0 = 16"
        { have k "nodes m b n e' 0 = 16" { assumption }; have fe "spec_fine m b n (e') = 1" { apply sane_at "m" "b" "n" "c" >> { assumption | arith } }; note q parts_env "m" "b" "n" "e'"; cases q
          cases "nodes m b n e' 1 = x"
          { have g "nodes m b n e' 1 = x" { assumption }; simp [k, g]
            have mp "spec_maps m b n (nodes m b n e' 1) (nodes m b n e' 2) = 1" { assumption }; unfold_at mp [g]
            apply good_maps >> { assumption | arith } }
          { have g "~(nodes m b n e' 1 = x)" { assumption }; simp [k, g]; apply h4; arith } }
        { have k "~(nodes m b n e' 0 = 16)" { assumption }; simp [k]; apply good_self >> assumption } } }
  apply all "k" "e"; assumption
qed

define stands m b n c h x = (x < c /\ (nodes m b n x 0 = 0 \/ nodes m b n x 0 = 3) /\ tree (nodes m b n) (x) = h);

define shift m b n c e = \h. if (?x. stands m b n c h x) then tree (nodes m b n) (spec_image (e + 1) m b n e (@x. stands m b n c h x)) else h;

theorem stands_once: !m b n c h x y. sane m b n c /\ stands m b n c h x /\ stands m b n c h y ==> y = x
proof
  intro; unfold_at h2 [stands_def]; unfold_at h3 [stands_def]
  have e "tree (nodes m b n) (y) = tree (nodes m b n) (x)" { meson }
  have lx "nodes m b n x 0 <= 7" { cases h4 >> arith }
  have ly "nodes m b n y 0 <= 7" { cases h6 >> arith }
  apply inject "m" "b" "n" "c" >> { assumption | { unfold [real_def]; left; assumption } }
qed

theorem stands_picked: !m b n c h x. sane m b n c /\ stands m b n c h x ==> (@y. stands m b n c h y) = x
proof
  intro; use select_ax "\y. stands m b n c h y" "x"
  have p "stands m b n c h (@y. stands m b n c h y)" { apply h3; assumption }
  apply stands_once "m" "b" "n" "c" "h" >> assumption
qed

theorem shift_at: !m b n c e x. sane m b n c /\ x < c /\ (nodes m b n x 0 = 0 \/ nodes m b n x 0 = 3) ==> shift m b n c e (tree (nodes m b n) (x)) = tree (nodes m b n) (spec_image (e + 1) m b n e x)
proof
  intro
  have st "stands m b n c (tree (nodes m b n) (x)) x" { unfold [stands_def]; conjs >> { assumption | rewrite [reflexive] } }
  have some "?y. stands m b n c (tree (nodes m b n) (x)) y" { exists "x"; assumption }
  have e "(@y. stands m b n c (tree (nodes m b n) (x)) y) = x" { apply stands_picked >> assumption }
  simp [shift_def, some, e]
qed
