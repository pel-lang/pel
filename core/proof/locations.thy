define suffix_at k part image =
  k + extent part = extent image /\
  (!h p. loaded image h p ==> loaded part h (p + k));

theorem whole_suffix: !image. suffix_at 0 image image
proof
  intro; unfold [suffix_at_def]; split
  { arith }
  { intro; have same "p + 0 = p" { arith }; rewrite [same]; assumption }
qed

theorem next_suffix: !k piece n tail image.
  suffix_at k (join piece tail) image ==>
  k + extent piece = n ==> suffix_at n tail image
proof
  intro; unfold_at h1 [suffix_at_def, grouped_size]; unfold [suffix_at_def]
  split { arith }
  intro; have next "p + n = p + k + extent piece" { arith }
  use h3 "h" "p"; use grouped_load "piece" "tail" "h" "p + k"; rewrite [next]; assumption
qed

theorem suffix_site: !tail piece test k image.
  suffix_at k (join piece tail) image ==> test piece ==> site_at k test image
proof
  intro; unfold_at h1 [suffix_at_def, grouped_size]; unfold [site_at_def]; exists "piece"
  conjs { assumption } { arith }
  intro; use h3 "h" "p"; use grouped_load "piece" "tail" "h" "p + k"; assumption
qed

theorem suffix_end: !k image. suffix_at k End image ==> extent image = k
proof
  intro; unfold_at h1 [suffix_at_def]; simp_at h1 [extent_def]; arith
qed
