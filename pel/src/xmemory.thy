theorem xstore_loaded: !x h p a v.
  loaded x h p /\ ~(p <= a /\ a < p + blen x) ==> loaded x (UPDATE h a v) p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  { intro
    have ld "loaded (Byte x0 x1) h p" { assumption }
    unfold_at ld [loaded_def]
    have far "~(p <= a /\ a < p + blen (Byte x0 x1))" { assumption }
    unfold_at far [blen_def]
    unfold [loaded_def]; split
    { have e "UPDATE h a v p = h p" { apply update_same; intro; have bad "p <= a /\ a < p + (blen x1 + 1)" { split >> arith }; absurd }; rewrite [e]; assumption }
    { apply h1 { assumption } { intro; have bad "p <= a /\ a < p + (blen x1 + 1)" { split >> arith }; absurd } } }
qed

theorem xstore_view: !r h b n i v.
  sq_of n (view r (UPDATE h (r b + i) v) b) = sq_put (sq_of n (view r h b)) i v
proof
  intro; apply sq_ext
  { simp }
  { simp [sq_put_def, view_def, UPDATE_def]; intro; ifs; arith }
qed

theorem xstore_frame: !h g b n i v.
  (!j. ~(b <= j /\ j < b + n) ==> g j = (h:num -> num) j) /\ i < n ==>
  !j. ~(b <= j /\ j < b + n) ==> UPDATE g (b + i) v j = h j
proof
  intro; have same "UPDATE g (b + i) v j = g j" { apply update_same; intro; have bad "b <= j /\ j < b + n" { split >> arith }; absurd }
  rewrite [same]; apply h1; assumption
qed

theorem xstore_update: !bytes p h g r b n i v.
  loaded bytes g p /\ ~(p <= r b + i /\ r b + i < p + blen bytes) /\
  ~(r 4 <= r b + i /\ r b + i < r 4 + 8) /\ load 8 g (r 4) = load 8 h (r 4) /\
  (!j. ~(r b <= j /\ j < r b + n) ==> g j = h j) /\ i < n ==>
  ?m. UPDATE g (r b + i) v = m /\ loaded bytes m p /\
      load 8 m (r 4) = load 8 h (r 4) /\
      (!j. ~(r b <= j /\ j < r b + n) ==> m j = h j) /\
      sq_of n (view r m b) = sq_put (sq_of n (view r g b)) i v
proof
  intro
  exists "UPDATE g (r b + i) v"
  conjs
  { simp }
  { apply xstore_loaded >> assumption }
  { have eq "load 8 (UPDATE g (r b + i) v) (r 4) = load 8 g (r 4)" { apply loadq_skip; assumption }
    rewrite [eq]; assumption }
  { apply xstore_frame >> assumption }
  { apply xstore_view }
qed

theorem xstore_mask: !h. (!j. h j < 256) ==> !i. MOD (h i) 256 = h i
proof intro; use h1 "i"; arith qed

theorem xstore_read: !g a v m. UPDATE g a v = m ==> !j. m j = (if j = a then v else (g:num -> num) j)
proof
  intro; have change "UPDATE g a v = m" { assumption }
  have same "m = UPDATE g a v" { rewrite [change]; simp }
  rewrite [same, UPDATE_def]; simp
qed

theorem xstore_byte: !v. MOD (MOD v 256) 256 = MOD v 256
proof intro; arith qed
