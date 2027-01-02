theorem route_subtract: !d n m x y q f R W (r:num -> num) z c p h nf vf P.
  f p = Sub d n m ==> r n = x ==> r m = y ==> WADD p 4 = q ==> y <= x ==> x < WORD ==>
  returns f R W (Mach (UPDATE r d (DIFF x y)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have small "WSUB x y = DIFF x y"
  { have dx "x = y + DIFF x y" { apply diff_spec; assumption }
    have dy "WORD = y + DIFF WORD y" { apply diff_spec; arith }
    unfold [WSUB_def]; apply arith_mod "x + DIFF WORD y" "WORD" "1" "DIFF x y" >> arith }
  apply enter "Sub d n m" { assumption }
  rewrite [go_def, h2, h3, h4, small]; assumption
qed

theorem route_divide: !d n m x y q f R W (r:num -> num) z c p h nf vf P.
  f p = Udiv d n m ==> r n = x ==> r m = y ==> WADD p 4 = q ==> 0 < y ==>
  returns f R W (Mach (UPDATE r d (DIV x y)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pos "WDIV x y = DIV x y" { apply wdiv_pos; assumption }
  apply enter "Udiv d n m" { assumption }
  rewrite [go_def, h2, h3, h4, pos]; assumption
qed

theorem after_frame: !a n b room h m i.
  separate a n b room ==> framed (byte_in b room) h m ==>
  i < n ==> m (a + i) = h (a + i)
proof
  intro; unfold_at h2 [framed_def]
  apply h2; apply apart_from "a" "n" "b" "room" >> { assumption | { unfold [byte_in_def]; split >> arith } }
qed

theorem narrow_read: !R a n i k.
  permits R a n ==> i + k <= n ==> permits R (a + i) k
proof
  intro; unfold [permits_def]; intro
  rewrite [add_assoc]; apply may_access "R" "a" "n" >> { assumption | arith }
qed

theorem read_register: !n (r:num -> num) x.
  ~(n = 31) ==> r n = x ==> x < WORD ==> aget 1 r n = x
proof intro; simp [aget_def, alim_def]; apply within_word; assumption qed

theorem plain_shift: !x. x < WORD ==> ashift 1 0 x 0 = x
proof intro; simp [ashift_def, alim_def, pow2_num]; apply arith_mod "x * 1" "WORD" "0" "x" >> arith qed

theorem compare_if_enough: !d k x next f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (Ccmp 1 1 1 d k 2 0) ==> c ==> ~(d = 31) ==> r d = x ==>
  x < WORD ==> k < 4096 ==> WADD p 4 = next ==>
  (!a b e. returns f R W (Mach r e (k <= x) next h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum 1 1 (MOD x (alim 1)) k T) (alim 1) = 0 <=> x = k) /\ (alim 1 <= asum 1 1 (MOD x (alim 1)) k T <=> k <= x)" { apply compare_word >> assumption }
  cases both
  have more "(alim 1 <= asum 1 1 (MOD x (alim 1)) k T) = (k <= x)" { assumption }
  have keep "(d = 31) = F" { simp }
  have word "aget 1 r d = MOD x (alim 1)" { rewrite [aget_def, keep, h4, select_no] }
  have good "aholds 2 z c nf vf = T" { simp [aholds_def] }
  have yes "(1 = 1) = T" { simp }
  apply enter "Ext (Ccmp 1 1 1 d k 2 0)" { assumption }
  rewrite [go_def, ago_def, word, good, yes, select_yes, more, h7]; apply h8
qed

theorem checked_length: !d n m x y k off p1 p2 p3 f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (AddR 1 1 1 0 d n m 0) ==> f p1 = Ext (Ccmp 1 1 1 d k 2 0) ==>
  f p2 = Blo off ==> WADD p 4 = p1 ==> WADD p1 4 = p2 ==> WADD p2 4 = p3 ==>
  ~(n = 31) ==> ~(m = 31) ==> ~(d = 31) ==> r n = x ==> r m = y ==> x < WORD ==>
  y + k <= x ==> k < 4096 ==>
  (!a b e. returns f R W (Mach (UPDATE r d (DIFF x y)) e (k <= DIFF x y) p3 h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have one "alim 1 = WORD" { simp [alim_def] }
  have part "x = y + DIFF x y" { apply diff_spec; arith }
  have safe "(k <= DIFF x y) = T" { have enough "k <= DIFF x y" { arith }; simp }
  apply step_minus "1" "0" "n" "m" "0" "x" "y" "y" "d" "DIFF x y" "p1"
    { assumption } { apply read_register >> assumption } { apply read_register >> { assumption | arith } }
    { apply plain_shift; arith } { rewrite [one]; arith } { rewrite [one]; arith } { assumption }
    { apply minus_fits >> { arith | { rewrite [one]; arith } } } { assumption }
  intro
  apply compare_if_enough "d" "k" "DIFF x y" "p2"
    { assumption } { arith } { assumption } { simp [put_apply] } { arith } { assumption } { assumption }
  intro; apply enter "Blo off" { assumption }
  have step "(if k <= DIFF x y then WADD p2 4 else WADD p2 off) = p3" { rewrite [safe, select_yes, h6] }
  rewrite [go_def, step]; apply h15
qed

theorem copy_word: !d n v next f R W (r:num -> num) z c p h nf vf P.
  f p = Mov d n ==> r n = v ==> WADD p 4 = next ==>
  returns f R W (Mach (UPDATE r d v) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof intro; apply enter "Mov d n" { assumption }; rewrite [go_def, h2, h3]; assumption qed

theorem octet_shift: !digit scale.
  digit * scale < WORD ==> MOD (digit * scale) 18446744073709551616 = digit * scale
proof
  intro; unfold_at h1 [WORD_def]
  apply arith_mod "digit * scale" "18446744073709551616" "0" "digit * scale" >> arith
qed

theorem packed_join: !bits scale high u low.
  bits <= 64 ==> pow2 bits = scale ==> u = high * scale ==> u < WORD ==> low < scale ==>
  BOR u low = u + low
proof
  intro
  have same "u = high * pow2 bits" { rewrite [h2]; assumption }
  have small "low < pow2 bits" { rewrite [h2]; assumption }
  have room "high * pow2 bits < pow2 64" { rewrite [pow2_64, h2]; unfold_at h4 [WORD_def]; arith }
  rewrite [same]; apply bor_disjoint; conjs >> assumption
qed

theorem narrow_word: !d n top cap x next f R W (r:num -> num) z c p h nf vf P.
  f p = Ext (Bfm 1 2 d n 0 top) ==> ~(d = 31) ==> ~(n = 31) ==>
  r n = x ==> x < WORD ==> x < cap ==> pow2 (top + 1) = cap ==> WADD p 4 = next ==>
  returns f R W (Mach (UPDATE r d x) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have small "MOD x cap = x" { apply arith_mod "x" "cap" "0" "x" >> arith }
  have unit "DIV x 1 = x" { arith }
  have low "0 <= top" { arith }
  have width "DIFF (top + 1) 0 = top + 1" { arith }
  have same "abfm 1 2 0 top (aget 1 r d) x = x"
  { simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, pow2_num, low, width, h7, unit, small]; arith }
  apply code_part "1" "2" "n" "0" "top" "x" "aget 1 r d" "d" "x" "next"
    { assumption } { assumption } { apply read_register >> assumption } { simp }
    { rewrite [same]; simp [alim_def]; apply within_word; assumption }
    { assumption } { assumption }
qed

theorem field_permits: !a n b k top R.
  permits R a n ==> separate a n b k ==> top = b + k ==>
  permits (off_stack R b top) a n
proof
  intro; unfold [permits_def, off_stack_def]; intro
  split { apply may_access "R" "a" "n" >> assumption }
  unfold_at h2 [separate_def]; intro
  cases h2 >> arith
qed

theorem field_word: !a n b k h m i w.
  ordinary a n h ==> separate a n b k ==> framed (byte_in b k) h m ==>
  i + w <= n ==> octet_limit w <= WORD ==>
  load w m (a + i) = load w h (a + i) /\ load w h (a + i) < WORD
proof
  intro
  split
  { apply load_same; intro
    unfold_at h3 [framed_def]; apply h3
    unfold_at h2 [separate_def]; unfold [byte_in_def]
    cases h2 >> { intro; arith } }
  have bound "load w h (a + i) < octet_limit w"
    { apply packed_bound; intro; rewrite [add_assoc]; apply typed_at "a" "n" >> { assumption | arith } }
  arith
qed
