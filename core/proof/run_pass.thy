define chain_pass (f:num -> instr) p base size skip =
  f p = Cmp 0 size /\ f (p + 4) = Ext (Bcond 8 skip) /\
  f (p + 8) = Mov 1 0 /\ f (p + 12) = Mov 0 base;

define chain_select (f:num -> instr) p base size skip tmp err =
  f p = Cmp 0 size /\ f (p + 4) = Movz tmp err /\
  f (p + 8) = Ext (Csel 1 0 0 1 tmp 31 8) /\ f (p + 12) = Ext (Bcond 8 skip) /\
  f (p + 16) = Mov 1 0 /\ f (p + 20) = Mov 0 base;

theorem run_pass_step: !lo hi R W s post.
  lo <= place_of s ==> place_of s + 4 <= hi ==>
  to_next lo hi R W (dstep s R W) post ==> to_next lo hi R W s post
proof
  intro; unfold_at h3 [to_next_def]
  unfold [to_next_def]; exists "u" "z" "c" "m" "nf" "vf"
  split { apply confined_rule2 >> assumption } { assumption }
qed

theorem run_pass_keep: !r u d x.
  call_kept r u ==> d < 16 ==> call_kept r (UPDATE u d x)
proof
  intro; unfold_at h1 [call_kept_def]; unfold [call_kept_def]; intro
  have other "~(i = d)" { arith }
  simp [UPDATE_def, other]; apply h1 >> assumption
qed

theorem run_pass_bound: !x y nf vf.
  x <= y ==> aholds 8 (x = y) (y <= x) nf vf = F
proof intro; simp [aholds_def]; intro; arith qed

theorem run_pass_tail: !base skip a b q r lo R W u z c p h nf vf post.
  fetch h p = Ext (Bcond 8 skip) ==> fetch h a = Mov 1 0 ==> fetch h b = Mov 0 base ==>
  WADD p 4 = a ==> WADD a 4 = b ==> WADD b 4 = q ==> aholds 8 z c nf vf = F ==>
  16 <= base ==> u base = r base ==> u 0 = r 0 ==> call_kept r u ==>
  (!v z1 c1 nf1 vf1. v 0 = r base ==> v 1 = r 0 ==> call_kept r v ==>
    to_next lo q R W (Mach v z1 c1 q h nf1 vf1) post) ==>
  lo <= p ==> p + 4 <= q ==> lo <= a ==> a + 4 <= q ==> lo <= b ==> b + 4 <= q ==>
  to_next lo q R W (Mach u z c p h nf vf) post
proof
  intro
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h1, go_def, ago_def, h7, cond_false, h4]
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h2, go_def, h5, h10]
  have address "UPDATE u 1 (r 0) base = r base"
  { have other "~(base = 1)" { arith }; simp [UPDATE_def, other] }
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h3, go_def, h6, address]
  apply h12 { simp [UPDATE_def] } { simp [UPDATE_def] }
  apply run_pass_keep { apply run_pass_keep { assumption } { arith } } { arith }
qed

theorem run_pass: !p base size skip R W r z c h nf vf post.
  chain_pass (fetch h) p base size skip ==>
  p + 16 < WORD ==> 16 <= base ==> base < 30 ==> 16 <= size ==> size < 30 ==>
  r 0 <= r size ==> r size < WORD ==>
  (!v z1 c1 nf1 vf1. v 0 = r base ==> v 1 = r 0 ==> call_kept r v ==>
    to_next p (p + 16) R W (Mach v z1 c1 (p + 16) h nf1 vf1) post) ==>
  to_next p (p + 16) R W (Mach r z c p h nf vf) post
proof
  intro; unfold_at h1 [chain_pass_def]
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h1, go_def, next]
  apply run_pass_tail "base" "skip" "p + 8" "p + 12" "p + 16" "r"
  { assumption } { assumption } { assumption }
  { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { apply run_pass_bound; assumption }
  { assumption } { simp } { simp } { unfold [call_kept_def]; simp } { assumption }
  { arith } { arith } { arith } { arith } { arith } { arith }
qed

theorem run_select: !p base size skip tmp err R W r z c h nf vf post.
  chain_select (fetch h) p base size skip tmp err ==>
  p + 24 < WORD ==> 16 <= base ==> base < 30 ==> 16 <= size ==> size < 30 ==>
  2 <= tmp ==> tmp < 16 ==> err < 65536 ==>
  r 0 <= r size ==> r size < WORD ==>
  (!v z1 c1 nf1 vf1. v 0 = r base ==> v 1 = r 0 ==> call_kept r v ==>
    to_next p (p + 24) R W (Mach v z1 c1 (p + 24) h nf1 vf1) post) ==>
  to_next p (p + 24) R W (Mach r z c p h nf vf) post
proof
  intro; unfold_at h1 [chain_select_def]
  have compare "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have setup "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have select "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have put "!u x. aput 1 u 1 x = UPDATE u 1 (MOD x (alim 1))" { intro; simp [aput_def] }
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h1, go_def, compare]
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h13, go_def, setup]
  apply run_pass_step { unfold [place_of_def]; arith } { unfold [place_of_def]; arith }; rewrite [dstep_def, h14, go_def, ago_def, put, select]
  apply run_pass_tail "base" "skip" "p + 16" "p + 20" "p + 24" "r"
  { assumption } { assumption } { assumption }
  { apply wadd_small >> arith } { apply wadd_small >> arith } { apply wadd_small >> arith }
  { apply run_pass_bound; assumption }
  { assumption }
  { have high "~(base = tmp)" { arith }; have other "~(base = 1)" { arith }; simp [UPDATE_def, high, other] }
  { have low "~(0 = tmp)" { arith }; simp [UPDATE_def, low] }
  { apply run_pass_keep { apply run_pass_keep { unfold [call_kept_def]; simp } { assumption } } { arith } }
  { assumption }
  { arith } { arith } { arith } { arith } { arith } { arith }
qed
