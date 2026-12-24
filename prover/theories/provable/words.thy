theorem wide_one: !s p n k. wide s p n /\ wide s p k ==> n = k
proof
  intro; unfold_at h1 [wide_def]; unfold_at h2 [wide_def]
  by_cases "n < k" { note g h2 "n"; absurd }
  by_cases "k < n" { note g h1 "k"; absurd }
  arith
qed

theorem place_zero: !s x p. place 0 s x p <=> p = x
proof
  simp [place_def]
qed

theorem place_next: !k s x p. place (SUC k) s x p <=> ?q n. place k s x q /\ wide s q n /\ s (q + n) = 32 /\ p = q + n + 1 /\ 32 < s p
proof
  intro; unfold [place_def]; simp
qed

theorem place_after: !k s x p. place (k + 1) s x p <=> ?q n. place k s x q /\ wide s q n /\ s (q + n) = 32 /\ p = q + n + 1 /\ 32 < s p
proof
  intro; have e "k + 1 = SUC k" { arith }; rewrite [e, place_next]
qed

theorem place_one: !s x p. place 1 s x p <=> ?n. wide s x n /\ s (x + n) = 32 /\ p = x + n + 1 /\ 32 < s p
proof
  intro; note g place_next "0" "s" "x" "p"; simp_at g [place_zero]; assumption
qed

theorem place_unique: !k s x p q. place k s x p /\ place k s x q ==> p = q
proof
  apply num_induct
  { intro; simp_at h1 [place_zero]; simp_at h2 [place_zero]; arith }
  intro; unfold_at h3 [place_next]; unfold_at h2 [place_next]
  have e "q'' = q'" { apply h1 "s" "x" >> assumption }
  simp_at h8 [e]; have f "n'' = n'" { apply wide_one "s" "q'" >> assumption }
  arith
qed

theorem stuck: !k s x n p. wide s x n /\ s (x + n) = 32 /\ ~(32 < s (x + n + 1)) ==> ~place (SUC k) s x p
proof
  apply num_induct
  { intro; unfold_at h4 [place_one]; have e "x' = n" { apply wide_one "s" "x" >> assumption }
    simp_at h6 [e]; simp_at h7 [h6]; absurd }
  intro; note e place_next "SUC n" "s" "x" "p"; simp_at h5 [e]; note g h1 "s" "x" "n'" "q"; absurd
qed

theorem ends_stuck: !k s x n. wide s x n /\ s (x + n) = 32 /\ ~(32 < s (x + n + 1)) ==> ~closes_at s x k
proof
  intro; note z num_cases "k"; unfold_at h4 [closes_at_def]; cases z
  { simp_at h4 [h7, place_zero]; simp_at h5 [h4]; simp_at h6 [h4]; have e "n' = n" { apply wide_one "s" "x" >> assumption }; simp_at h6 [e, h2]; absurd }
  simp_at h4 [h7]; note g stuck "m" "s" "x" "n" "p"; absurd
qed
