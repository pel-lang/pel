theorem bridge_is_pair: IS_PAIR = (\(x:'a -> 'b -> bool). ?a b. x = MK_PAIR a b)
proof ext; rewrite [IS_PAIR_def] qed

theorem bridge_ind_suc_iff: !(f:ind -> ind). ONE_ONE f /\ ~ONTO f <=> (?z. (!x1 x2. f x1 = f x2 <=> x1 = x2) /\ (!x. ~(f x = z)))
proof
  intro; unfold [ONE_ONE_def, ONTO_def]
  split
  { intro
    have i "!x1 x2. f x1 = f x2 <=> x1 = x2" { intro; split { apply h1 } { intro; simp } }
    obtain "?z. !x. ~(f x = z)" { meson }
    exists "z"; split { assumption } { assumption } }
  { intro; split { intro; meson } { meson } }
qed

theorem bridge_ind_suc: !c. c = (@f:ind -> ind. ONE_ONE f /\ ~ONTO f) ==> c = (@f. ?z. (!x1 x2. f x1 = f x2 <=> x1 = x2) /\ (!x. ~(f x = z)))
proof intro; rewrite [h1, bridge_ind_suc_iff] qed

theorem bridge_ind_0: !c. c = (@z. !x. ~(IND_SUC x = z)) ==> c = (@z. (!x1 x2. IND_SUC x1 = IND_SUC x2 <=> x1 = x2) /\ (!x. ~(IND_SUC x = z)))
proof
  intro
  have i "!x1 x2. IND_SUC x1 = IND_SUC x2 <=> x1 = x2" { use ind_suc; unfold_at h2 [ONE_ONE_def]; intro; split { intro; apply h2; assumption } { intro; simp } }
  rewrite [h1, i]; simp
qed

theorem bridge_num_rep: NUM_REP = (\a. !R. (!b. b = IND_0 \/ (?i. b = IND_SUC i /\ R i) ==> R b) ==> R a)
proof
  ext; rewrite [NUM_REP_def]
  have e "!(R:ind -> bool). (R IND_0 /\ (!i. R i ==> R (IND_SUC i))) <=> (!b. b = IND_0 \/ (?i. b = IND_SUC i /\ R i) ==> R b)" {
    intro; split
    { intro; intro; cases h3 { meson } { meson } }
    { intro; split
      { apply h1; left; simp }
      { intro; apply h1; right; exists "i"; split { simp } { assumption } } } }
  rewrite [e]
qed

theorem hl_select_unique: !(P:'a -> bool) c. P c /\ (!x y. P x /\ P y ==> x = y) ==> c = (@x. P x)
proof
  intro
  use select_ax "\(x:'a). P x" "c"
  apply h2 { assumption } { apply h3; assumption }
qed

theorem hl_select_code: !(P:'a -> bool) c (k:'b). P c /\ (!x y. P x /\ P y ==> x = y) ==> c = (@f. !d. P (f d)) k
proof
  intro
  use select_ax "\(f:'b -> 'a). !d. P (f d)" "\(d:'b). c"
  have s "!d. P ((@f. !(d:'b). P (f d)) d)" { apply h3; intro; assumption }
  apply h2 { assumption } { use s "k"; assumption }
qed

theorem hl_add_unique: !(f:num -> num -> num) g. ((!n. f 0 n = n) /\ (!m n. f (SUC m) n = SUC (f m n))) /\ (!n. g 0 n = n) /\ (!m n. g (SUC m) n = SUC (g m n)) ==> f = g
proof
  intro
  have e "!m n. f m n = g m n" { apply num_induct { simp [h1, h3] } { intro; simp [h2, h4, h5] } }
  ext; ext; apply e
qed

theorem bridge_add: (+) = (@f. !(d:num). (!n. f d 0 n = n) /\ (!m n. f d (SUC m) n = SUC (f d m n))) 43
proof
  use hl_select_code "\(g:num -> num -> num). (!n. g 0 n = n) /\ (!m n. g (SUC m) n = SUC (g m n))" "(+)" "43"
  use add_simps; use hl_add_unique; apply h1 >> assumption
qed

theorem hl_mult_unique: !(f:num -> num -> num) g. ((!n. f 0 n = 0) /\ (!m n. f (SUC m) n = f m n + n)) /\ (!n. g 0 n = 0) /\ (!m n. g (SUC m) n = g m n + n) ==> f = g
proof
  intro
  have e "!m n. f m n = g m n" { apply num_induct { simp [h1, h3] } { intro; simp [h2, h4, h5] } }
  ext; ext; apply e
qed

theorem hl_mult_simps: (!n. 0 * n = 0) /\ (!m n. SUC m * n = m * n + n)
proof split { intro; simp [mult_def] } { intro; simp [mult_def]; rewrite [add_comm] } qed

theorem bridge_mult_def: (*) = (@f. !(d:num). (!n. f d 0 n = 0) /\ (!m n. f d (SUC m) n = f d m n + n)) 42
proof
  use hl_select_code "\(g:num -> num -> num). (!n. g 0 n = 0) /\ (!m n. g (SUC m) n = g m n + n)" "(*)" "42"
  use hl_mult_simps; use hl_mult_unique; apply h1 >> assumption
qed

theorem hl_le_simps: (!m. m <= 0 <=> m = 0) /\ (!m n. m <= SUC n <=> m = SUC n \/ m <= n)
proof
  split
  { intro; split { intro; arith } { intro; arith } }
  { intro; split
    { intro; note o arith_lt_total "n" "m"; cases o { left; arith } { right; assumption } }
    { intro; cases h1 { arith } { arith } } }
qed

theorem hl_le_unique: !(f:num -> num -> bool) g. ((!m. f m 0 <=> m = 0) /\ (!m n. f m (SUC n) <=> m = SUC n \/ f m n)) /\ (!m. g m 0 <=> m = 0) /\ (!m n. g m (SUC n) <=> m = SUC n \/ g m n) ==> f = g
proof
  intro
  have e "!n m. f m n = g m n" { apply num_induct { simp [h1, h3] } { intro; simp [h2, h4, h5] } }
  ext; ext; apply e
qed

theorem bridge_le_def: (<=) = (@f. !(d:num # num). (!m. f d m 0 <=> m = 0) /\ (!m n. f d m (SUC n) <=> m = SUC n \/ f d m n)) (60, 61)
proof
  use hl_select_code "\(g:num -> num -> bool). (!m. g m 0 <=> m = 0) /\ (!m n. g m (SUC n) <=> m = SUC n \/ g m n)" "(<=)" "(60, 61)"
  use hl_le_simps; use hl_le_unique; apply h1 >> assumption
qed

theorem hl_lt_simps: (!m. m < 0 <=> F) /\ (!m n. m < SUC n <=> m = n \/ m < n)
proof split { intro; simp } { intro; rewrite [lt_suc]; split
    { intro; cases h1 { right; assumption } { left; assumption } }
    { intro; cases h1 { right; assumption } { left; assumption } } } qed

theorem hl_lt_unique: !(f:num -> num -> bool) g. ((!m. f m 0 <=> F) /\ (!m n. f m (SUC n) <=> m = n \/ f m n)) /\ (!m. g m 0 <=> F) /\ (!m n. g m (SUC n) <=> m = n \/ g m n) ==> f = g
proof
  intro
  have e "!n m. f m n = g m n" { apply num_induct { simp [h1, h3] } { intro; simp [h2, h4, h5] } }
  ext; ext; apply e
qed

theorem bridge_lt_def: (<) = (@f. !(d:num). (!m. f d m 0 <=> F) /\ (!m n. f d m (SUC n) <=> m = n \/ f d m n)) 60
proof
  use hl_select_code "\(g:num -> num -> bool). (!m. g m 0 <=> F) /\ (!m n. g m (SUC n) <=> m = n \/ g m n)" "(<)" "60"
  use hl_lt_simps; use hl_lt_unique; apply h1 >> assumption
qed

theorem hl_bit0_unique: !(f:num -> num) g. (f 0 = 0 /\ (!n. f (SUC n) = SUC (SUC (f n)))) /\ g 0 = 0 /\ (!n. g (SUC n) = SUC (SUC (g n))) ==> f = g
proof
  intro
  have e "!n. f n = g n" { apply num_induct { simp [h1, h3] } { intro; simp [h2, h4, h5] } }
  ext; apply e
qed

theorem bridge_bit0_def: BIT0 = (@f. f 0 = 0 /\ (!n. f (SUC n) = SUC (SUC (f n))))
proof
  use hl_select_unique "\(g:num -> num). g 0 = 0 /\ (!n. g (SUC n) = SUC (SUC (g n)))" "BIT0"
  use hl_bit0_unique; apply h1 >> { assumption | simp [BIT0_def] | intro; simp [BIT0_def] }
qed

theorem bridge_bit1_def: BIT1 = (\n. SUC (BIT0 n))
proof ext; simp [BIT0_def, BIT1_def] qed

define hl_gspec (p:'a -> bool) = p;

define hl_setspec v (p:bool) (t:'a) = p /\ v = t;

theorem hl_setspec_ex: !(P:'a -> bool) y. (?x. hl_setspec y (P x) x) <=> P y
proof intro; unfold [hl_setspec_def]; split { intro; rewrite [h2]; assumption } { intro; exists "y"; simp; assumption } qed

theorem bridge_union: set_union = (\(s:'a -> bool) t. hl_gspec (\v. ?x. hl_setspec v (set_in x s \/ set_in x t) x))
proof ext; ext; ext; rewrite [hl_gspec_def, hl_setspec_ex, set_union_def, set_in_def] qed

theorem bridge_inter: set_inter = (\(s:'a -> bool) t. hl_gspec (\v. ?x. hl_setspec v (set_in x s /\ set_in x t) x))
proof ext; ext; ext; rewrite [hl_gspec_def, hl_setspec_ex, set_inter_def, set_in_def] qed

theorem bridge_diff: set_diff = (\(s:'a -> bool) t. hl_gspec (\v. ?x. hl_setspec v (set_in x s /\ ~set_in x t) x))
proof ext; ext; ext; rewrite [hl_gspec_def, hl_setspec_ex, set_diff_def, set_in_def] qed

theorem bridge_delete: set_remove = (\(s:'a -> bool) y. hl_gspec (\v. ?x. hl_setspec v (set_in x s /\ ~(x = y)) x))
proof ext; ext; ext; rewrite [hl_gspec_def, hl_setspec_ex, set_remove_def, set_in_def]; split { intro; simp } { intro; simp } qed

theorem bridge_subset: set_subset = (\(s:'a -> bool) t. !x. set_in x s ==> set_in x t)
proof ext; ext; rewrite [set_subset_def, set_in_def] qed
