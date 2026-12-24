define node_step (g:num -> hol) (s:num -> num -> num) i =
  if s i 0 = 0 then Tyvar (s i 1) else
  if s i 0 = 1 then Tyapp (if s i 3 = 0 then Prim (s i 1) else g (s i 1)) (g (s i 2)) else
  if s i 0 = 2 then Arrow (g (s i 1)) (g (s i 2)) else
  if s i 0 = 3 then Free (s i 1) (g (s i 3)) else
  if s i 0 = 4 then Con (s i 2) (if s i 2 = 0 then Prim (s i 1) else g (s i 1)) (g (s i 3)) else
  if s i 0 = 5 then Bound (s i 1) (g (s i 3)) else
  if s i 0 = 6 then Comb (g (s i 1)) (g (s i 2)) else
  if s i 0 = 7 then Lam (g (s i 1)) (g (s i 2)) else
  if s i 0 = 10 then g (s i 2) else
  if s i 0 = 17 then Tcons (g (s i 1)) (g (s i 2)) else
  if s i 0 = 18 then Made (s i 3) (g (s i 1)) (g (s i 2)) else Tnil;

theorem deep_exists: ?f. (!(s:num -> num -> num) (i:num). f 0 s i = Tnil) /\ (!k s i. f (SUC k) s i = node_step (f k s) s i)
proof
  use num_rec "\(s:num -> num -> num) (i:num). Tnil" "\(g:(num -> num -> num) -> num -> hol) (k:num) (s:num -> num -> num) i. node_step (g s) s i"
  exists "g"; simp
qed

specify deep_def deep deep_exists;

define tree s i = deep (SUC i) s i;

theorem member_exists: ?f. (!(s:num -> num -> num) (l:num) (p:hol). f 0 s l p = F) /\
  (!k s l p. f (SUC k) s l p = (s l 0 = 9 /\ (tree s (s l 1) = p \/ f k s (s l 2) p)))
proof
  use num_rec "\(s:num -> num -> num) (l:num) (p:hol). F" "\(g:(num -> num -> num) -> num -> hol -> bool) (k:num) (s:num -> num -> num) l p. s l 0 = 9 /\ (tree s (s l 1) = p \/ g s (s l 2) p)"
  exists "g"; simp
qed

specify member_def member member_exists;

define hyps s l = member (SUC l) s l;

define nodes m b n = \i f. spec_field m b n i f;

define sane m b n k = (!j. j < k ==> spec_fine m b n j = 1 /\ spec_new j m b n j = 1);

define matched s u k = (!j f. j < k /\ f < 8 ==> s j f = u j f);

define stated s i = provable (hyps s (s i 1)) (tree s (s i 2));

define granted m b n i =
  ((i + 1) * 8 <= n /\ ?u v w. matched (nodes u v w) (nodes m b n) (i + 1) /\ sane u v w (i + 1) /\ nodes u v w i 0 = 10 /\ stated (nodes u v w) i);

define claim_rules =
  !m b n i. i < 4294967295 /\ (i + 1) * 8 <= n /\ sane m b n (i + 1) /\ nodes m b n i 0 = 10 /\ spec_recalled m b n i = 0 /\
    (!j. j < i /\ nodes m b n j 0 = 10 ==> stated (nodes m b n) j) ==> stated (nodes m b n) i;

define claim_same =
  !u v w m b n i. sane u v w (i + 1) /\ matched (nodes u v w) (nodes m b n) (i + 1) /\ nodes u v w i 0 = 10 ==>
    (stated (nodes u v w) i <=> stated (nodes m b n) i);

define claim_copy =
  !(o:num -> num) p q (m:num -> num) b n (t:num -> num) c k i.
    i < k /\ (i + 1) * 8 <= q /\ ~(load 4 t (c + i * 4) = 0) /\ granted o p q i /\
    (!e. e < i + 1 ==> ~(load 4 t (c + e * 4) = 0) ==> spec_copied o p q m b n t c k e (DIFF (load 4 t (c + e * 4)) 1) = 1) /\
    sane m b n (load 4 t (c + i * 4)) ==>
    nodes m b n (DIFF (load 4 t (c + i * 4)) 1) 0 = 10 /\ stated (nodes m b n) (DIFF (load 4 t (c + i * 4)) 1);

theorem nodes_at: !m b n i f. nodes m b n i f = spec_field m b n i f
proof intro; simp [nodes_def] qed

theorem matched_refl: !s k. matched s s k
proof intro; unfold [matched_def]; intro; simp qed

theorem truth: !p. (if p then 1 else 0) = 1 <=> p
proof intro; cases "p:bool" >> simp qed

theorem granted_rule: claim_rules /\ claim_same ==> rule_by_rule (\m b n i. if granted m b n i then 1 else 0)
proof
  intro; unfold [rule_by_rule_def, truth]; intro
  have clean "sane a0 a1 a2 (a3 + 1)" { unfold [sane_def]; intro; split { apply h6 >> arith } { apply h7 >> arith } }
  have kind "nodes a0 a1 a2 a3 0 = 10" { rewrite [nodes_at]; assumption }
  unfold [granted_def]; split { assumption }
  exists "a0" "a1" "a2"; conjs
  { apply matched_refl } { assumption } { assumption }
  { unfold_at h1 [claim_rules_def]; apply h1 "a0" "a1" "a2" "a3"
    { assumption } { assumption } { assumption } { assumption } { assumption }
    { intro
      have kindj "nodes a0 a1 a2 j 0 = 10" { assumption }
      unfold_at kindj [nodes_at]
      have old "granted a0 a1 a2 j" { apply h10 >> arith | assumption }
      unfold_at old [granted_def]
      unfold_at h2 [claim_same_def]
      have same "stated (nodes u v w) j <=> stated (nodes a0 a1 a2) j" { apply h2 >> assumption }
      by [same, h18] } }
qed

theorem matched_trans: !s u v k. matched s u k /\ matched u v k ==> matched s v k
proof
  intro; unfold_at h1 [matched_def]; unfold_at h2 [matched_def]; unfold [matched_def]; intro
  have one "s j f = u j f" { apply h1 >> assumption }
  rewrite [one]; apply h2 >> assumption
qed

theorem granted_moves: !m b n o p q i. granted m b n i /\ matched (nodes m b n) (nodes o p q) (i + 1) /\ (i + 1) * 8 <= q ==> granted o p q i
proof
  intro; unfold_at h1 [granted_def]
  unfold [granted_def]; split { assumption }
  exists "u" "v" "w"; conjs { apply matched_trans "nodes u v w" "nodes m b n" >> assumption } { assumption } { assumption } { assumption }
qed

theorem granted_cells: rule_by_cells (\m b n i. if granted m b n i then 1 else 0)
proof
  unfold [rule_by_cells_def, truth]; intro
  apply granted_moves "a0" "a1" "a2" { assumption }
  { unfold [matched_def]; intro; simp [nodes_at, spec_field_def]
    have here "load 4 a3 (a4 + (j * 8 + f) * 4) = load 4 a0 (a1 + (j * 8 + f) * 4)" { apply h3 >> arith }
    rewrite [here] } { assumption }
qed

theorem load_moved: !n g h a b. (!k. k < n ==> g (a + k) = h (b + k)) ==> load n g a = load n h b
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have first "g a = (h:num -> num) b" { note z h2 "0"; simp_at z; apply h3; arith }
    have rest "load n g (a + 1) = load n h (b + 1)"
      { apply h1; intro
        have e1 "a + 1 + k = a + (k + 1)" { arith }; have e2 "b + 1 + k = b + (k + 1)" { arith }
        rewrite [e1, e2]; apply h2; arith }
    rewrite [first, rest] }
qed

theorem granted_contents: contents_derived (\m b n i. if granted m b n i then 1 else 0)
proof
  unfold [contents_derived_def, truth]; intro
  have room "(a3 + 1) * 8 <= a2" { unfold_at h2 [granted_def]; assumption }
  apply granted_moves "a0" "a1" "a2" { assumption }
  { unfold [matched_def]; intro; simp [nodes_at, spec_field_def]
    apply load_moved; intro
    have here "a0 (a1 + ((j * 8 + f) * 4 + k)) = b0 (b1 + ((j * 8 + f) * 4 + k))" { apply h1; arith }
    simp [add_assoc]; assumption } { assumption }
qed

theorem granted_copy: claim_copy ==> rule_by_copy (\m b n i. if granted m b n i then 1 else 0)
proof
  unfold [rule_by_copy_def, truth]; intro
  have next "DIFF (load 4 a6 (a7 + a9 * 4)) 1 + 1 = load 4 a6 (a7 + a9 * 4)" { diffs; arith }
  have clean "sane a3 a4 a5 (load 4 a6 (a7 + a9 * 4))" { unfold [sane_def]; intro; split { apply h8 >> arith } { apply h9 >> arith } }
  have both "nodes a3 a4 a5 (DIFF (load 4 a6 (a7 + a9 * 4)) 1) 0 = 10 /\ stated (nodes a3 a4 a5) (DIFF (load 4 a6 (a7 + a9 * 4)) 1)"
    { unfold_at h1 [claim_copy_def]; apply h1 "a0" "a1" "a2" "a3" "a4" "a5" "a6" "a7" "a8" "a9"
      { assumption } { assumption } { assumption } { assumption } { intro; apply h6 >> { arith | assumption } } { assumption } }
  cases both
  unfold [granted_def]; rewrite [next]; split { apply h5 >> { arith | assumption } }
  exists "a3" "a4" "a5"; conjs { apply matched_refl } { assumption } { assumption } { assumption }
qed

theorem derived_granted: claim_rules /\ claim_same /\ claim_copy ==> !m b n i. spec_derived m b n i = 1 ==> granted m b n i
proof
  intro; unfold_at h4 [spec_derived_def, truth]
  have rules "rules_derived (\m b n i. if granted m b n i then 1 else 0)"
    { unfold [rules_derived_def]; conjs { apply granted_rule >> assumption } { apply granted_copy; assumption }
      { apply granted_cells } { apply granted_contents } }
  note whole h4 "\(m:num -> num) (b:num) (n:num) (i:num). if granted m b n i then 1 else 0"
  simp_at whole [truth]; assumption
qed

define claims = (claim_rules /\ claim_same /\ claim_copy);

theorem hyps_none: !s l. s l 0 = 8 ==> hyps s l = (\h. F)
proof intro; ext; simp [hyps_def, member_def, h1] qed

theorem derived_provable: claims ==> !m b n i. spec_derived m b n i = 1 /\ nodes m b n (nodes m b n i 1) 0 = 8 ==>
  provable (\h. F) (tree (nodes m b n) (nodes m b n i 2))
proof
  intro; unfold_at h1 [claims_def]
  have g "granted m b n i" { apply derived_granted >> assumption }
  unfold_at g [granted_def]
  have same "stated (nodes u v w) i <=> stated (nodes m b n) i" { unfold_at h4 [claim_same_def]; apply h4 >> assumption }
  have here "stated (nodes m b n) i" { by [same, h10] }
  unfold_at here [stated_def]
  have none "hyps (nodes m b n) (nodes m b n i 1) = (\h. F)" { apply hyps_none; assumption }
  by [h11, none]
qed
