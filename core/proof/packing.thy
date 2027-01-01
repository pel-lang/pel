define pack_rank (f:num -> num) (keep:num -> bool) n =
  f 0 = 0 /\ (!j. j < n ==> f (j + 1) = f j + (if keep j then 1 else 0));

define pack_plain (x:num) = x;

define pack_state (edit:num -> num) (h:num -> num) p n (keep:num -> bool) (f:num -> num) (m:num -> num) i k =
  i <= n /\ k = f i /\
  (!j. j < i ==> keep j ==> m (p + f j) = edit (h (p + j))) /\
  (!j. j < n ==> i <= j \/ f n <= j ==> m (p + j) = h (p + j));

theorem pack_next: !f keep n i. pack_rank f keep n ==> i < n ==>
  f (i + 1) = f i + (if keep i then 1 else 0)
proof intro; unfold_at h1 [pack_rank_def]; apply h3; assumption qed

theorem pack_bounds: !j f keep len i.
  pack_rank f keep len ==> i <= j ==> j <= len ==>
  f i <= f j /\ f j + i <= f i + j
proof
  apply num_induct
  { intro; have zero "i = 0" { arith }; rewrite [zero]; split >> arith }
  { intro; cases "i <= n"
    { have prev "f i <= f n /\ f n + i <= f i + n"
      { apply h1 "f" "keep" "len" "i" { assumption } { assumption } { arith } }
      have step "f (n + 1) = f n + (if keep n then 1 else 0)"
      { apply pack_next "f" "keep" "len" { assumption } { arith } }
      have inc "SUC n = n + 1" { arith }; cases prev; rewrite [inc, step]; cases "keep n" >> { simp >> arith } }
    { have same "i = SUC n" { arith }; rewrite [same]; split >> arith } }
qed

theorem pack_limit: !f keep n i. pack_rank f keep n ==> i <= n ==> f i <= i
proof
  intro
  have span "f 0 <= f i /\ f i + 0 <= f 0 + i" { apply pack_bounds "i" "f" "keep" "n" "0" { assumption } { arith } { assumption } }
  unfold_at h1 [pack_rank_def]; cases span; arith
qed

theorem pack_strict: !f keep n i j.
  pack_rank f keep n ==> i < j ==> j <= n ==> keep i ==> f i < f j
proof
  intro
  have step "f (i + 1) = f i + (if keep i then 1 else 0)" { apply pack_next "f" "keep" "n" { assumption } { arith } }
  have past "f (i + 1) <= f j /\ f j + (i + 1) <= f (i + 1) + j"
  { apply pack_bounds "j" "f" "keep" "n" { assumption } { arith } { assumption } }
  cases past; simp_at step [h4]; arith
qed

theorem pack_cover: !i f keep len.
  pack_rank f keep len ==> i <= len ==> !r. r < f i ==> ?j. j < i /\ keep j /\ f j = r
proof
  apply num_induct
  { intro; unfold_at h1 [pack_rank_def]; arith }
  { intro
    have step "f (n + 1) = f n + (if keep n then 1 else 0)"
    { apply pack_next "f" "keep" "len" { assumption } { arith } }
    cases "r < f n"
    { have before "?j. j < n /\ keep j /\ f j = r"
      { apply h1 "f" "keep" "len" { assumption } { arith } { assumption } }
      cases before; exists "j"; conjs >> { assumption | arith } }
    { have inc "SUC n = n + 1" { arith }; unfold_at h4 [inc, step]
      cases "keep n"
      { simp_at h4 [h6]; exists "n"; conjs >> { assumption | arith } }
      { simp_at h4 [h6]; arith } } }
qed

theorem pack_init: !edit h p n keep f. pack_rank f keep n ==> pack_state edit h p n keep f h 0 0
proof
  intro; unfold_at h1 [pack_rank_def]; unfold [pack_state_def]
  conjs { arith } { arith } { intro; arith } { intro; arith }
qed

theorem pack_tile: !edit h p n keep f m i k t w u.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + t <= n ==> f (i + t) <= k + w ==> k + w <= i + t ==> k + w <= f n ==>
  (!j. i <= j ==> j < i + t ==> keep j ==> u (p + f j) = edit (m (p + j))) ==>
  (!q. q < p + k \/ p + k + w <= q ==> u q = m q) ==>
  pack_state edit h p n keep f u (i + t) (f (i + t))
proof
  intro; unfold_at h2 [pack_state_def]; unfold [pack_state_def]
  conjs { assumption } { arith }
  { intro; cases "j < i"
    { have past "f j < f i" { apply pack_strict "f" "keep" "n" >> assumption }
      have same "u (p + f j) = m (p + f j)" { apply h8; left; arith }
      rewrite [same]; apply h10 >> assumption }
    { have copied "u (p + f j) = edit (m (p + j))" { apply h7 >> { assumption | arith } }
      have before "m (p + j) = h (p + j)" { apply h11 { arith } { left; arith } }
      rewrite [copied, before] } }
  { intro
    have same "u (p + j) = m (p + j)" { apply h8; right; cases h13 >> arith }
    rewrite [same]; apply h11 { assumption } { cases h13 { left; arith } { right; assumption } } }
qed

theorem pack_reserve: !f keep n i k t b.
  pack_rank f keep n ==> k = f i ==> i + t <= b ==> b <= n ==> f b + t <= f n ==>
  f (i + t) <= k + t /\ k + t <= i + t /\ k + t <= f n
proof
  intro
  have room "f i <= i" { apply pack_limit "f" "keep" "n" { assumption } { arith } }
  have span "f i <= f (i + t) /\ f (i + t) + i <= f i + (i + t)"
  { apply pack_bounds "i + t" "f" "keep" "n" { assumption } { arith } { arith } }
  have tail "f i <= f b /\ f b + i <= f i + b"
  { apply pack_bounds "b" "f" "keep" "n" { assumption } { arith } { assumption } }
  cases span; cases tail; conjs >> arith
qed

theorem pack_rounded: !edit h p n keep f m i k t b u.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==>
  i + t <= b ==> b <= n ==> f b + t <= f n ==>
  (!j. i <= j ==> j < i + t ==> keep j ==> u (p + f j) = edit (m (p + j))) ==>
  (!q. q < p + k \/ p + k + t <= q ==> u q = m q) ==>
  pack_state edit h p n keep f u (i + t) (f (i + t))
proof
  intro
  have room "f (i + t) <= k + t /\ k + t <= i + t /\ k + t <= f n"
  { apply pack_reserve "f" "keep" "n" "i" "k" "t" "b" { assumption }
    { unfold_at h2 [pack_state_def]; assumption } { assumption } { assumption } { assumption } }
  cases room; apply pack_tile "edit" "h" "p" "n" "keep" "f" "m" "i" "k" "t" "t" >> { assumption | arith }
qed

theorem pack_scalar: !edit h p n keep f m i k.
  pack_rank f keep n ==> pack_state edit h p n keep f m i k ==> i < n ==>
  pack_state edit h p n keep f (if keep i then UPDATE m (p + k) (edit (m (p + i))) else m) (i + 1) (f (i + 1))
proof
  intro
  have rank "k = f i" { unfold_at h2 [pack_state_def]; assumption }
  have next "f (i + 1) = f i + (if keep i then 1 else 0)" { apply pack_next "f" "keep" "n" >> assumption }
  have past "f (i + 1) <= f n /\ f n + (i + 1) <= f (i + 1) + n"
  { apply pack_bounds "n" "f" "keep" "n" { assumption } { arith } { arith } }
  have bound "f (i + 1) <= i + 1" { apply pack_limit "f" "keep" "n" { assumption } { arith } }
  cases past
  apply pack_tile "edit" "h" "p" "n" "keep" "f" "m" "i" "k" "1" "if keep i then 1 else 0"
  { assumption } { assumption } { arith } { arith } { arith } { arith }
  { intro; have at "j = i" { arith }; have yes "keep i" { unfold_at h8 [at]; assumption }
    have place "f i = k" { arith }; rewrite [at, place]; simp [yes, UPDATE_def] }
  { intro; cases "keep i"
    { have diff "~(q = p + f i)" { intro; simp_at h6 [h7]; cases h6 >> arith }
      simp [h7, UPDATE_def, diff] }
    { simp [h7] } }
qed

theorem pack_finish: !edit h p n keep f m k.
  pack_rank f keep n ==> pack_state edit h p n keep f m n k ==>
  k = f n /\ k <= n /\
  (!j. j < n ==> keep j ==> f j < k /\ m (p + f j) = edit (h (p + j))) /\
  (!r. r < k ==> ?j. j < n /\ keep j /\ f j = r /\ m (p + r) = edit (h (p + j))) /\
  (!j. k <= j ==> j < n ==> m (p + j) = h (p + j))
proof
  intro; unfold_at h2 [pack_state_def]
  conjs { assumption } { rewrite [h3]; apply pack_limit "f" "keep" "n" >> assumption }
  { intro; split
    { rewrite [h3]; apply pack_strict "f" "keep" "n" >> assumption }
    { apply h4 >> assumption } }
  { intro
    have source "?j. j < n /\ keep j /\ f j = r"
    { apply pack_cover "n" "f" "keep" "n" { assumption } { assumption } { arith } }
    cases source; exists "j"; conjs { assumption } { assumption } { assumption }
    have kept "m (p + f j) = edit (h (p + j))" { apply h4 >> assumption }
    have at "f j = r" { assumption }; unfold_at kept [at]; assumption }
  { intro; apply h5 { assumption } { right; arith } }
qed
