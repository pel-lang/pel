datatype 'a spec_Option = spec_Option_None | spec_Option_Some 'a;

primrec spec_Option_case:
  (!(on_None:'r) (on_Some:'a -> 'r). spec_Option_case spec_Option_None on_None on_Some = on_None) /\
  (!a0 (on_None:'r) (on_Some:'a -> 'r). spec_Option_case (spec_Option_Some a0) on_None on_Some = on_Some a0);

theorem spec_cond_split: !c (x:'a) y. c /\ (if c then x else y) = x \/ ~c /\ (if c then x else y) = y
proof intro; cases "c:bool" >> simp qed

define set_empty = \(x:'a). F;

define set_in (x:'a) (s:'a -> bool) = s x;

define set_of (p:'a -> bool) = p;

define set_insert (s:'a -> bool) (x:'a) = \y. y = x \/ s y;

define set_remove (s:'a -> bool) (x:'a) = \y. ~(y = x) /\ s y;

define set_union (s:'a -> bool) (t:'a -> bool) = \y. s y \/ t y;

define set_inter (s:'a -> bool) (t:'a -> bool) = \y. s y /\ t y;

define set_diff (s:'a -> bool) (t:'a -> bool) = \y. s y /\ ~t y;

define set_subset (s:'a -> bool) (t:'a -> bool) = !y. s y ==> t y;

theorem set_in_empty [simp]: !(x:'a). set_in x set_empty <=> F
proof intro; simp [set_in_def, set_empty_def] qed

theorem set_in_of [simp]: !(x:'a) p. set_in x (set_of p) <=> p x
proof intro; simp [set_in_def, set_of_def] qed

theorem set_in_insert [simp]: !(x:'a) s y. set_in x (set_insert s y) <=> x = y \/ set_in x s
proof intro; simp [set_in_def, set_insert_def] qed

theorem set_in_remove [simp]: !(x:'a) s y. set_in x (set_remove s y) <=> ~(x = y) /\ set_in x s
proof intro; simp [set_in_def, set_remove_def] qed

theorem set_in_union [simp]: !(x:'a) s t. set_in x (set_union s t) <=> set_in x s \/ set_in x t
proof intro; simp [set_in_def, set_union_def] qed

theorem set_in_inter [simp]: !(x:'a) s t. set_in x (set_inter s t) <=> set_in x s /\ set_in x t
proof intro; simp [set_in_def, set_inter_def] qed

theorem set_in_diff [simp]: !(x:'a) s t. set_in x (set_diff s t) <=> set_in x s /\ ~set_in x t
proof intro; simp [set_in_def, set_diff_def] qed

theorem set_subset_in [simp]: !(s:'a -> bool) t. set_subset s t <=> (!x. set_in x s ==> set_in x t)
proof intro; simp [set_in_def, set_subset_def] qed

theorem set_ext: !(s:'a -> bool) t. (!x. set_in x s <=> set_in x t) ==> s = t
proof intro; ext; use h1 "x"; unfold_at h2 [set_in_def]; assumption qed

theorem set_eq: !(s:'a -> bool) t. s = t <=> (!x. set_in x s <=> set_in x t)
proof intro; split { intro; rewrite [h1] } { intro; apply set_ext; assumption } qed

define map_empty = \(k:'a). (spec_Option_None:'b spec_Option);

define map_get (m:'a -> 'b spec_Option) (k:'a) = m k;

define map_set (m:'a -> 'b spec_Option) (k:'a) (v:'b) = \j. if j = k then spec_Option_Some v else m j;

define map_remove (m:'a -> 'b spec_Option) (k:'a) = \j. if j = k then spec_Option_None else m j;

define map_dom (m:'a -> 'b spec_Option) = \k. ~(m k = spec_Option_None);

theorem map_get_empty [simp]: !(k:'a). map_get map_empty k = (spec_Option_None:'b spec_Option)
proof intro; simp [map_get_def, map_empty_def] qed

theorem map_get_set [simp]: !(m:'a -> 'b spec_Option) k v j. map_get (map_set m k v) j = (if j = k then spec_Option_Some v else map_get m j)
proof intro; simp [map_get_def, map_set_def] qed

theorem map_get_remove [simp]: !(m:'a -> 'b spec_Option) k j. map_get (map_remove m k) j = (if j = k then spec_Option_None else map_get m j)
proof intro; simp [map_get_def, map_remove_def] qed

theorem map_in_dom [simp]: !(m:'a -> 'b spec_Option) k. set_in k (map_dom m) <=> ~(map_get m k = spec_Option_None)
proof intro; simp [set_in_def, map_dom_def, map_get_def] qed

theorem map_ext: !(m:'a -> 'b spec_Option) n. (!k. map_get m k = map_get n k) ==> m = n
proof intro; ext; use h1 "x"; unfold_at h2 [map_get_def]; assumption qed

theorem map_eq: !(m:'a -> 'b spec_Option) n. m = n <=> (!k. map_get m k = map_get n k)
proof intro; split { intro; rewrite [h1] } { intro; apply map_ext; assumption } qed

datatype 'a gseq = GNil | GCons 'a gseq;

define gs_none = @(x:'a). T;

primrec gs_len: gs_len GNil = 0 /\ (!(x:'a) s. gs_len (GCons x s) = gs_len s + 1);

primrec gs_at:
  (!(i:num). gs_at GNil i = (gs_none:'a)) /\
  (!(x:'a) s i. gs_at (GCons x s) i = (if i = 0 then x else gs_at s (DIFF i 1)));

theorem gs_of_exists: ?g. (!(f:num -> 'a). g 0 f = GNil) /\
  (!n f. g (SUC n) f = GCons (f 0) (g n (\i. f (i + 1))))
proof
  use num_rec "\(f:num -> 'a). GNil" "\(g:(num -> 'a) -> 'a gseq) (n:num) (f:num -> 'a). GCons (f 0) (g (\i. f (i + 1)))"
  exists "g"; split >> intro >> simp
qed

specify gs_of_raw gs_of gs_of_exists;

theorem gs_of_zero: !(f:num -> 'a). gs_of 0 f = GNil
proof intro; simp [gs_of_raw] qed

theorem gs_of_suc: !n (f:num -> 'a). gs_of (SUC n) f = GCons (f 0) (gs_of n (\i. f (i + 1)))
proof intro; simp [gs_of_raw] qed

theorem gs_len_of [simp]: !n (f:num -> 'a). gs_len (gs_of n f) = n
proof
  apply num_induct
  { intro; simp [gs_of_zero, gs_len_def] }
  { intro; simp [gs_of_suc, gs_len_def, h1, plus_one_suc] }
qed

theorem gs_at_of: !n (f:num -> 'a) i. i < n ==> gs_at (gs_of n f) i = f i
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [gs_of_suc, gs_at_def]
    cases "i = 0"
    { simp [h3] }
    { have h4 "i < n + 1" { rewrite [plus_one_suc]; assumption }
      have b "DIFF i 1 < n" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
      have e "gs_at (gs_of n (\i. f (i + 1))) (DIFF i 1) = (f:num -> 'a) (DIFF i 1 + 1)" { note t h1 "\i. (f:num -> 'a) (i + 1)" "DIFF i 1"; apply t; assumption }
      have d "DIFF i 1 + 1 = i" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
      simp [h3, e, d] } }
qed

theorem gs_at_out: !(s:'a gseq) i. gs_len s <= i ==> gs_at s i = gs_none
proof
  apply gseq_induct
  { intro; simp [gs_at_def] }
  { intro; unfold_at h2 [gs_len_def]; rewrite [gs_at_def]
    have n "~(i = 0)" { arith }
    have b "gs_len x1 <= DIFF i 1" { have ds "i = 1 + DIFF i 1" { apply diff_spec; arith }; arith }
    have e "gs_at x1 (DIFF i 1) = gs_none" { apply h1; assumption }
    simp [n, e] }
qed

theorem gs_at_of_out: !n (f:num -> 'a) i. n <= i ==> gs_at (gs_of n f) i = gs_none
proof intro; apply gs_at_out; rewrite [gs_len_of]; assumption qed

theorem gs_of_cong: !n (f:num -> 'a) g. (!i. i < n ==> f i = g i) ==> gs_of n f = gs_of n g
proof
  apply num_induct
  { intro; simp [gs_of_zero] }
  { intro; rewrite [gs_of_suc]
    unfold_at h2 [sq_suc_plus]
    have a "(f:num -> 'a) 0 = g 0" { apply h2; arith }
    have b "gs_of n (\i. (f:num -> 'a) (i + 1)) = gs_of n (\i. g (i + 1))" { apply h1; intro; apply h2; arith }
    rewrite [a, b] }
qed

theorem gs_of_at: !(s:'a gseq). gs_of (gs_len s) (gs_at s) = s
proof
  apply gseq_induct
  { simp [gs_len_def, gs_of_zero] }
  { intro; have e "gs_len x1 + 1 = SUC (gs_len x1)" { apply plus_one_suc }
    rewrite [gs_len_def, e, gs_of_suc]
    have a "gs_at (GCons x0 x1) 0 = x0" { simp [gs_at_def] }
    have b "gs_of (gs_len x1) (\i. gs_at (GCons x0 x1) (i + 1)) = gs_of (gs_len x1) (gs_at x1)"
      { apply gs_of_cong; intro; simp [gs_at_def]
        have z "~(i + 1 = 0)" { arith }
        have d "DIFF (i + 1) 1 = i" { apply arith_diff; arith }
        simp [z, d] }
    rewrite [a, b, h1] }
qed

theorem gs_ext: !(a:'a gseq) b. gs_len a = gs_len b /\ (!i. i < gs_len a ==> gs_at a i = gs_at b i) ==> a = b
proof
  intro
  have c "gs_of (gs_len a) (gs_at a) = gs_of (gs_len a) (gs_at b)" { apply gs_of_cong; assumption }
  have ea "gs_of (gs_len a) (gs_at a) = a" { apply gs_of_at }
  have eb "gs_of (gs_len b) (gs_at b) = b" { apply gs_of_at }
  have l "gs_len a = gs_len b" { assumption }
  have t "gs_of (gs_len a) (gs_at b) = b" { rewrite [l]; assumption }
  unfold_at c [ea, t]; assumption
qed

theorem gs_eq: !(a:'a gseq) b. a = b <=> gs_len a = gs_len b /\ (!i. i < gs_len a ==> gs_at a i = gs_at b i)
proof intro; split { intro; rewrite [h1]; split { simp } { intro; simp } } { intro; apply gs_ext; assumption } qed

theorem gs_at_of_if [simp]: !n (f:num -> 'a) i. gs_at (gs_of n f) i = (if i < n then f i else gs_none)
proof
  intro; cases "i < n"
  { have e "gs_at (gs_of n f) i = (f:num -> 'a) i" { apply gs_at_of; assumption }; simp [e, h1] }
  { have e "gs_at (gs_of n (f:num -> 'a)) i = gs_none" { apply gs_at_of_out; arith }; simp [e, h1] }
qed

theorem gs_len_nil [simp]: gs_len (GNil:'a gseq) = 0
proof simp [gs_len_def] qed

theorem gs_at_nil [simp]: !i. gs_at (GNil:'a gseq) i = gs_none
proof intro; simp [gs_at_def] qed

define gs_push (s:'a gseq) x = gs_of (gs_len s + 1) (\i. if i < gs_len s then gs_at s i else x);

define gs_cat (a:'a gseq) b = gs_of (gs_len a + gs_len b) (\i. if i < gs_len a then gs_at a i else gs_at b (DIFF i (gs_len a)));

define gs_sub (s:'a gseq) a b = gs_of (DIFF b a) (\i. gs_at s (a + i));

theorem gs_len_push [simp]: !(s:'a gseq) x. gs_len (gs_push s x) = gs_len s + 1
proof intro; simp [gs_push_def] qed

theorem gs_at_push [simp]: !(s:'a gseq) x i. gs_at (gs_push s x) i = (if i < gs_len s then gs_at s i else if i = gs_len s then x else gs_none)
proof
  intro; simp [gs_push_def]
  cases "i < gs_len s"
  { have a "i < gs_len s + 1" { arith }; simp [h1, a] }
  { cases "i = gs_len s"
    { have a "gs_len s < gs_len s + 1" { arith }; have n "~(gs_len s < gs_len s)" { arith }; simp [h2, a, n] }
    { have a "~(i < gs_len s + 1)" { arith }; simp [h1, h2, a] } }
qed

theorem gs_len_cat [simp]: !(a:'a gseq) b. gs_len (gs_cat a b) = gs_len a + gs_len b
proof intro; simp [gs_cat_def] qed

theorem gs_at_cat [simp]: !(a:'a gseq) b i. gs_at (gs_cat a b) i = (if i < gs_len a then gs_at a i else gs_at b (DIFF i (gs_len a)))
proof
  intro; simp [gs_cat_def]
  cases "i < gs_len a"
  { have c "i < gs_len a + gs_len b" { arith }; simp [h1, c] }
  { cases "i < gs_len a + gs_len b"
    { simp [h1, h2] }
    { have d "i = gs_len a + DIFF i (gs_len a)" { apply diff_spec; arith }
      have o "gs_at b (DIFF i (gs_len a)) = gs_none" { apply gs_at_out; arith }
      simp [h1, h2, o] } }
qed

theorem gs_len_sub [simp]: !(s:'a gseq) a b. gs_len (gs_sub s a b) = DIFF b a
proof intro; simp [gs_sub_def] qed

theorem gs_at_sub [simp]: !(s:'a gseq) a b i. gs_at (gs_sub s a b) i = (if i < DIFF b a then gs_at s (a + i) else gs_none)
proof intro; simp [gs_sub_def] qed

define sq_gseq s = gs_of (sq_len s) (sq_at s);

theorem gs_len_sq [simp]: !s. gs_len (sq_gseq s) = sq_len s
proof intro; simp [sq_gseq_def] qed

theorem gs_at_sq [simp]: !s i. gs_at (sq_gseq s) i = (if i < sq_len s then sq_at s i else gs_none)
proof intro; simp [sq_gseq_def] qed

theorem gs_at_sq_lt: !s i. i < sq_len s ==> gs_at (sq_gseq s) i = sq_at s i
proof intro; simp [h1] qed

theorem sq_gseq_inj [simp]: !a b. sq_gseq a = sq_gseq b <=> a = b
proof
  intro; split
  { intro
    have l "sq_len a = sq_len b" { have e "gs_len (sq_gseq a) = gs_len (sq_gseq b)" { rewrite [h1] }; unfold_at e [gs_len_sq]; assumption }
    apply sq_ext
    { assumption }
    { intro
      have e "gs_at (sq_gseq a) i = gs_at (sq_gseq b) i" { rewrite [h1] }
      have i2 "i < sq_len b" { arith }
      note ea gs_at_sq_lt "a" "i"
      note eb gs_at_sq_lt "b" "i"
      have fa "gs_at (sq_gseq a) i = sq_at a i" { apply ea; assumption }
      have fb "gs_at (sq_gseq b) i = sq_at b i" { apply eb; assumption }
      by [fa, fb, e] } }
  { intro; rewrite [h1] }
qed
