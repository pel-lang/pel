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
