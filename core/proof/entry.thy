theorem entry_follow: !a b R W s u. confined a b R W s u ==> !t. runs R W u t ==> runs R W s t
proof
  apply confined_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h3; assumption }
qed

theorem entry_start: !start stop lo n R W r z c h nf vf post.
  setup_path start stop lo n R W r z c start h h nf vf post ==>
  ?u m. confined start stop R W (Mach r z c start h nf vf) (Mach u z c stop m nf vf) /\
        framed (byte_in lo n) h m /\ post u m
proof
  intro; unfold_at h1 [setup_path_def]
  have same "framed (byte_in lo n) h h" { simp [framed_def] }
  use h1
  exists "u" "t"; conjs >> assumption
qed

theorem entry_visible: !lo n q k h m.
  separate lo n q k ==> framed (byte_in lo n) h m ==> ordinary q k h ==> ordinary q k m
proof
  intro; unfold [ordinary_def]; split
  { apply span_end "q" "k" "h"; assumption }
  intro
  have same "m (q + i) = h (q + i)" { apply setup_slice "lo" "n" "q" "k" >> assumption }
  rewrite [same]; apply typed_at "q" "k" >> assumption
qed

theorem entry_load: !lo n q k h m a w.
  separate lo n q k ==> framed (byte_in lo n) h m ==>
  q <= a ==> a + w <= q + k ==> load w m a = load w h a
proof
  intro; apply load_same; intro
  apply frame_at "byte_in lo n" { assumption }
  unfold [byte_in_def]; intro; unfold_at h1 [separate_def]; cases h1 >> arith
qed

theorem entry_example: !image n.
  extent image <= 16384 ==> n <= 4096 ==>
  ?m. aligned 4096 /\ loaded image m 4096 /\ 4096 + extent image < WORD /\
    untouched (byte_in 65536 n) 4096 (4096 + extent image) /\
    permits (byte_in 65536 n) 65536 n /\ (!i. 131072 <= i ==> m i = 0)
proof
  intro; use setup_place "image" "4096" "\i. 0"
  exists "m"; conjs
  { unfold [aligned_def]; exists "1024"; arith }
  { assumption }
  { unfold [WORD_def]; arith }
  { unfold [untouched_def, byte_in_def]; intro; intro; arith }
  { unfold [permits_def, byte_in_def]; intro; split >> arith }
  { intro; apply frame_at "byte_in 4096 (extent image)" "\i. 0" "m" "i" { assumption }
    unfold [byte_in_def]; intro; arith }
qed

theorem entry_blank: !m q k.
  (!i. 131072 <= i ==> m i = 0) ==> 131072 <= q ==> q + k < WORD ==> ordinary q k m
proof
  intro; unfold [ordinary_def]; split { assumption }
  intro; have equal "m (q + i) = 0" { apply h1; arith }
  rewrite [equal]; arith
qed

theorem entry_blank_load: !k m q.
  (!i. 131072 <= i ==> m i = 0) ==> 131072 <= q ==> load k m q = 0
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have head "m q = 0" { apply h2; assumption }
    have tail "load n m (q + 1) = 0" { apply h1 { assumption } { arith } }
    simp [head, tail] }
qed

theorem entry_extend: !p q R W s u. confined p q R W s u ==>
  !b t. q <= b ==> confined p b R W u t ==> confined p b R W s t
proof
  apply confined_induct
  { intro; assumption }
  { intro; apply confined_rule2 { assumption } { arith }; apply h3 >> assumption }
qed

theorem entry_equal: !p q b R W (u:num -> num) z c m nf vf n k jump.
  p <= q ==> q + 8 <= b ==> b < WORD ==> k < 4096 ==> u n = k ==>
  fetch m q = Ext (AddI 1 1 1 31 n k) ==>
  ((fetch m (q + 4) = Bne jump /\ q + 8 = b) \/
   (fetch m (q + 4) = Ext (Bcond 0 jump) /\ q + 4 + jump = b)) ==>
  ?a l d e. confined p b R W (Mach u z c q m nf vf) (Mach u a l b m d e)
proof
  intro
  have high "k < WORD" { unfold [WORD_def]; arith }
  use compare_word "k" "k"
  have same "(MOD (asum 1 1 (MOD k (alim 1)) k T) (alim 1) = 0) = (k = k)" { assumption }
  have more "(alim 1 <= asum 1 1 (MOD k (alim 1)) k T) = (k <= k)" { assumption }
  have next "WADD q 4 = q + 4" { apply wadd_small >> arith }
  exists "T" "k <= k" "aneg 1 (MOD (asum 1 1 (MOD k (alim 1)) k T) (alim 1))" "aov 1 1 (MOD k (alim 1)) k T"
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  rewrite [dstep_def, h6, go_def, ago_def, aadd_def, aput_def, agetsp_def, h5, same, more, next]
  simp
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  cases h7
  { have exit_ "WADD (q + 4) 4 = b" { apply wadd_small >> arith }
    have branch_ "fetch m (q + 4) = Bne jump" { assumption }
    rewrite [dstep_def, branch_, go_def, exit_]; simp; apply confined_rule1 }
  { have exit_ "WADD (q + 4) jump = b" { apply wadd_small >> arith }
    have branch_ "fetch m (q + 4) = Ext (Bcond 0 jump)" { assumption }
    rewrite [dstep_def, branch_, go_def, ago_def, aholds_def, exit_]; simp; apply confined_rule1 }
qed

theorem entry_checked_index: !p q a b R W (u:num -> num) z c m nf vf index length dest jump value.
  p <= q ==> q + 8 <= a ==> a + 4 = b ==> b < WORD ==>
  u index < u length ==> fetch m q = Cmp index length ==>
  ((fetch m (q + 4) = Bhs jump /\ q + 8 = a) \/
   (fetch m (q + 4) = Blo jump /\ q + 4 + jump = a)) ==>
  (!v d e. dstep (Mach u v F a m d e) R W =
     Mach (UPDATE u dest value) v F b m d e) ==>
  ?v l d e. confined p b R W (Mach u z c q m nf vf)
    (Mach (UPDATE u dest value) v l b m d e)
proof
  intro
  have in_range "~(u length <= u index)" { arith }
  have first "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have advance "!v d e. dstep (Mach u v F (q + 4) m d e) R W = Mach u v F a m d e"
  { intro; cases h7
    { have here "fetch m (q + 4) = Bhs jump" { assumption }
      have next "WADD (q + 4) 4 = a" { apply wadd_small >> arith }
      rewrite [dstep_def, here, go_def, next]; simp }
    { have here "fetch m (q + 4) = Blo jump" { assumption }
      have next "WADD (q + 4) jump = a" { apply wadd_small >> arith }
      rewrite [dstep_def, here, go_def, next]; simp } }
  exists "u index = u length" "F" "aneg 1 (MOD (asum 1 1 (u index) (u length) T) (alim 1))" "aov 1 1 (u index) (u length) T"
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  rewrite [dstep_def, h6, go_def, first, in_range]
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  rewrite [advance]
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  rewrite [h8]; apply confined_rule1
qed

theorem entry_checked_byte: !p q a b R W (u:num -> num) z c m nf vf index length dest base jump.
  p <= q ==> q + 8 <= a ==> a + 4 = b ==> b < WORD ==>
  u index < u length ==> ordinary (u base) (u length) m ==> permits R (u base) (u length) ==>
  fetch m q = Cmp index length ==>
  ((fetch m (q + 4) = Bhs jump /\ q + 8 = a) \/
   (fetch m (q + 4) = Blo jump /\ q + 4 + jump = a)) ==>
  fetch m a = Ldrb dest base index ==>
  ?v l d e. confined p b R W (Mach u z c q m nf vf)
    (Mach (UPDATE u dest (m (u base + u index))) v l b m d e)
proof
  intro
  have high "u base + u length < WORD" { apply span_end "u base" "u length" "m"; assumption }
  have addr "WADD (u base) (u index) = u base + u index" { apply wadd_small >> arith }
  have allowed "R (u base + u index)" { unfold_at h7 [permits_def]; apply h7; assumption }
  have last "WADD a 4 = b" { apply wadd_small >> arith }
  apply entry_checked_index "p" "q" "a" "b" "R" "W" "u" "z" "c" "m" "nf" "vf" "index" "length" "dest" "jump"
    >> { assumption | { intro; rewrite [dstep_def, h10, go_def, addr, allowed, last]; simp } }
qed

theorem entry_checked_scaled: !p q a b R W (u:num -> num) z c m nf vf index length dest base jump sz k.
  pow2 sz = k ==> octet_limit k <= WORD ==>
  ~(base = 31) ==> ~(index = 31) ==> ~(dest = 31) ==>
  u index <= u index * k ==> u index * k + k <= u length * k ==>
  p <= q ==> q + 8 <= a ==> a + 4 = b ==> b < WORD ==>
  u index < u length ==> ordinary (u base) (u length * k) m ==> permits R (u base) (u length * k) ==>
  fetch m q = Cmp index length ==>
  ((fetch m (q + 4) = Bhs jump /\ q + 8 = a) \/
   (fetch m (q + 4) = Blo jump /\ q + 4 + jump = a)) ==>
  fetch m a = Ext (Ldsr sz 1 dest base index 3 1) ==>
  ?v l d e. confined p b R W (Mach u z c q m nf vf)
    (Mach (UPDATE u dest (load k m (u base + u index * k))) v l b m d e)
proof
  intro
  have high "u base + u length * k < WORD" { apply span_end "u base" "u length * k" "m"; assumption }
  have offset "MOD (u index * k) WORD = u index * k" { apply within_word; arith }
  have ix "MOD (u index) WORD = u index" { apply within_word; arith }
  have addr "WADD (u base) (u index * k) = u base + u index * k" { apply wadd_small >> arith }
  have good "permits R (u base + u index * k) k"
  { apply permits_view "u base" "u length * k" >> assumption }
  have allowed "aok R u base (u base + u index * k) k = T"
  { unfold_at good [permits_def]; simp [aok_def, h3]; conjs >> { assumption | arith } }
  have limit "load k m (u base + u index * k) < octet_limit k"
  { have part "ordinary (u base + u index * k) k m"
    { apply ordinary_view "u base" "u length * k" >> assumption }
    unfold_at part [ordinary_def]; apply packed_bound; assumption }
  have fits "MOD (load k m (u base + u index * k)) WORD = load k m (u base + u index * k)"
  { apply within_word; arith }
  have last "WADD a 4 = b" { apply wadd_small >> arith }
  apply entry_checked_index "p" "q" "a" "b" "R" "W" "u" "z" "c" "m" "nf" "vf" "index" "length" "dest" "jump"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  rewrite [dstep_def, h17, go_def, scaled_access, h1, h4]; simp [ix, offset, addr, amem_def, allowed, aput_def, h5, aldv_def, alim_def, fits, last]
qed

theorem entry_checked_quad: !p q a b R W (u:num -> num) z c m nf vf index length dest base jump.
  p <= q ==> q + 8 <= a ==> a + 4 = b ==> b < WORD ==>
  u index < u length ==> ordinary (u base) (u length * 8) m ==> permits R (u base) (u length * 8) ==>
  fetch m q = Cmp index length ==>
  ((fetch m (q + 4) = Bhs jump /\ q + 8 = a) \/
   (fetch m (q + 4) = Blo jump /\ q + 4 + jump = a)) ==>
  fetch m a = Ldrq dest base index ==>
  ?v l d e. confined p b R W (Mach u z c q m nf vf)
    (Mach (UPDATE u dest (load 8 m (u base + u index * 8))) v l b m d e)
proof
  intro
  have high "u base + u length * 8 < WORD" { apply span_end "u base" "u length * 8" "m"; assumption }
  have scaled "8 * u index = u index * 8" { arith }
  have good "permits R (u base + u index * 8) 8"
  { apply permits_view "u base" "u length * 8" { assumption } { arith } }
  have allowed "u base + u index * 8 + 8 < WORD /\ (!j. j < 8 ==> R (u base + u index * 8 + j))"
  { unfold_at good [permits_def]; split { arith } { assumption } }
  have last "WADD a 4 = b" { apply wadd_small >> arith }
  apply entry_checked_index "p" "q" "a" "b" "R" "W" "u" "z" "c" "m" "nf" "vf" "index" "length" "dest" "jump"
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  rewrite [dstep_def, h10, go_def, scaled, allowed, last]; simp
qed

theorem entry_outside: !p q a b R W (u:num -> num) z c m nf vf index length jump.
  p <= q ==> q + 8 = b ==> b <= a ==> a < WORD ==>
  u length <= u index ==> fetch m q = Cmp index length ==>
  ((fetch m (q + 4) = Bhs jump /\ q + 4 + jump = a) \/
   (fetch m (q + 4) = Blo jump /\ q + 8 = a)) ==>
  ?v l d e. confined p b R W (Mach u z c q m nf vf) (Mach u v l a m d e)
proof
  intro
  have first "WADD q 4 = q + 4" { apply wadd_small >> arith }
  exists "u index = u length" "T" "aneg 1 (MOD (asum 1 1 (u index) (u length) T) (alim 1))" "aov 1 1 (u index) (u length) T"
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  rewrite [dstep_def, h6, go_def, first, h5]
  apply confined_rule2 { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }
  cases h7
  { have here "fetch m (q + 4) = Bhs jump" { assumption }
    have next "WADD (q + 4) jump = a" { apply wadd_small >> arith }
    rewrite [dstep_def, here, go_def, next]; simp; apply confined_rule1 }
  { have here "fetch m (q + 4) = Blo jump" { assumption }
    have next "WADD (q + 4) 4 = a" { apply wadd_small >> arith }
    rewrite [dstep_def, here, go_def, next]; simp; apply confined_rule1 }
qed
