theorem splice_empty: !f e g. splice f e 0 g = f
proof intro; apply ext_eq; intro; apply splice_out; intro; arith qed

theorem splice_more: !f e n g. splice f e (SUC n) g = UPDATE (splice f e n g) (e + n) (g n)
proof
  intro; apply ext_eq; intro
  cases "x = e + n"
  { have eq "x = e + n" { assumption }
    rewrite [eq, update_at]; apply splice_at; arith }
  { have ne "~(x = e + n)" { assumption }
    have iff "(e <= x /\ x < e + SUC n) <=> (e <= x /\ x < e + n)" { split >> intro >> split >> arith }
    note up update_same "splice f e n g" "e + n" "g n" "x"
    rewrite [up]; rewrite [splice_def, iff] }
qed

define sq_splice s i w g = sq_of (sq_len s) (splice (sq_at s) i w g);

theorem sq_splice_len [simp]: !s i w g. sq_len (sq_splice s i w g) = sq_len s
proof intro; simp [sq_splice_def] qed

theorem sq_splice_empty: !s i g. sq_splice s i 0 g = s
proof intro; rewrite [sq_splice_def, splice_empty, sq_of_at] qed

theorem sq_splice_more: !s i w g.
  sq_splice s i (SUC w) g = sq_put (sq_splice s i w g) (i + w) (g w)
proof
  intro; rewrite [sq_splice_def, sq_put_def, sq_len_of, splice_more]
  apply sq_of_cong; intro; simp [arith_update, sq_at_of]
qed

theorem stars_splice: !w xs k a n s i g U V D E h.
  stars xs U V D E h ==> pnth xs k = Mu a n s ==> i + w <= n ==>
  stars (pset xs k (Mu a n (sq_splice s i w g))) U V D E (splice h (a + i) w g)
proof
  apply num_induct
  { intro
    have pk "pnth xs k = Mu a n s" { assumption }
    have e "pset xs k (Mu a n s) = xs"
      { have q "pset xs k (pnth xs k) = xs" { apply pset_back }; unfold_at q [pk]; assumption }
    rewrite [sq_splice_empty, splice_empty, e]; assumption }
  { intro
    rewrite [sq_splice_more, splice_more]
    apply stars_wr_next "xs" "k" "a" "n'" "s" "sq_splice s i n g" "i + n" "a + i + n" "g n" "U" "V" "D" "E" "splice h (a + i) n g" >>
      { assumption | arith | { apply h1 >> { assumption | arith } } } }
qed

theorem block_permitted: !xs k a n s i w U V D E h.
  stars xs U V D E h ==> pnth xs k = Mu a n s ==> i + w <= n ==>
  !q. a + i <= q /\ q < a + i + w ==> D q
proof
  intro
  have e "q = a + DIFF q a" { apply diff_spec; arith }
  have eq "a + DIFF q a = q" { arith }
  have wr "D (a + DIFF q a)" { apply stars_wr_all "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> { assumption | arith } }
  unfold_at wr [eq]; assumption
qed
