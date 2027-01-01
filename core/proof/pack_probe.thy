define pack_probe_test op (test:num -> num -> bool) =
  !a b f R W v z c p h nf vf q post.
    f p = op ==> WADD p 4 = q ==> vget v 0 = vall a ==> vget v 27 = vall b ==>
    (!w. (!i. i < 16 ==> lane_at 0 w i 0 = (if test (lane_at 0 a i 0) (lane_at 0 b i 0) then 255 else 0)) ==>
      returns f R W (Mach (setv v 1 (vall w)) z c q h nf vf) post) ==>
    returns f R W (Mach v z c p h nf vf) post;

theorem pack_probe_ceq: pack_probe_test (Vector (Vceq 1 0 27)) (\x y. x = y)
proof
  unfold [pack_probe_test_def]; intro
  apply step_ceq "1" "0" "27" "a" "b" "q" { assumption } { assumption } { assumption } { assumption }
  apply h5; intro
  have top "DIFF 256 1 = 255" { simp }
  have same "lane_at 0 (lane_equal 0 a b 0) i 0 = (if lane_at 0 a i 0 = lane_at 0 b i 0 then DIFF 256 1 else 0)"
  { apply at_equal "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [same, top]
qed

theorem pack_probe_hs_step: !d n m a b q f R W r z c p h nf vf post.
  f p = Wide (Wthree 1 7 0 d n m) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_least 0 a b 0))) z c q h nf vf) post ==>
  returns f R W (Mach r z c p h nf vf) post
proof
  intro
  apply step_three "1" "7" "0" "d" "n" "m" "1" "16" "\x y. if y <= x then 255 else 0" "a" "b" "lane_least 0 a b 0" "q"
    { assumption } { assumption } { simp [pow2_num] } { arith } { arith }
    { intro; simp [wthree_def, wless_def, wmask_def, pow2_num]
      cases "x < y"
      { have no "~(y <= x)" { arith }; simp [no] }
      { have yes "y <= x" { arith }; simp [yes] } }
    { assumption } { assumption } { unfold [lane_least_def]; simp [pow2_num] } { assumption }
qed

theorem pack_probe_hi: pack_probe_test (Vector (Vhi 1 0 27)) (\x y. y < x)
proof
  unfold [pack_probe_test_def]; intro
  apply step_hi "1" "0" "27" "a" "b" "q" { assumption } { assumption } { assumption } { assumption }
  apply h5; intro
  have top "DIFF 256 1 = 255" { simp }
  have same "lane_at 0 (lane_above 0 a b 0) i 0 = (if lane_at 0 b i 0 < lane_at 0 a i 0 then DIFF 256 1 else 0)"
  { apply at_above "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [same, top]
qed

theorem pack_probe_lo: pack_probe_test (Vector (Vhi 1 27 0)) (\x y. x < y)
proof
  unfold [pack_probe_test_def]; intro
  apply step_hi "1" "27" "0" "b" "a" "q" { assumption } { assumption } { assumption } { assumption }
  apply h5; intro
  have top "DIFF 256 1 = 255" { simp }
  have same "lane_at 0 (lane_above 0 b a 0) i 0 = (if lane_at 0 a i 0 < lane_at 0 b i 0 then DIFF 256 1 else 0)"
  { apply at_above "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [same, top]
qed

theorem pack_probe_hs: pack_probe_test (Wide (Wthree 1 7 0 1 0 27)) (\x y. y <= x)
proof
  unfold [pack_probe_test_def]; intro
  apply pack_probe_hs_step "1" "0" "27" "a" "b" "q" { assumption } { assumption } { assumption } { assumption }
  apply h5; intro
  have top "DIFF 256 1 = 255" { simp }
  have same "lane_at 0 (lane_least 0 a b 0) i 0 = (if lane_at 0 b i 0 <= lane_at 0 a i 0 then DIFF 256 1 else 0)"
  { apply at_least "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [same, top]
qed

theorem pack_probe_ls: pack_probe_test (Wide (Wthree 1 7 0 1 27 0)) (\x y. x <= y)
proof
  unfold [pack_probe_test_def]; intro
  apply pack_probe_hs_step "1" "27" "0" "b" "a" "q" { assumption } { assumption } { assumption } { assumption }
  apply h5; intro
  have top "DIFF 256 1 = 255" { simp }
  have same "lane_at 0 (lane_least 0 b a 0) i 0 = (if lane_at 0 a i 0 <= lane_at 0 b i 0 then DIFF 256 1 else 0)"
  { apply at_least "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [same, top]
qed

theorem pack_probe_flip: !a i P. i < 16 ==> lane_at 0 a i 0 = (if P then 255 else 0) ==>
  lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) a 0) i 0 = (if ~P then 255 else 0)
proof
  intro
  have mask "lane_at 0 (lane_spread 0 255 0 0) i 0 = MOD 255 256"
  { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have sub "lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) a 0) i 0 = MOD (lane_at 0 (lane_spread 0 255 0 0) i 0 + DIFF 256 (lane_at 0 a i 0)) 256"
  { apply at_sub "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  rewrite [sub, mask, h2]; cases "P:bool" >> simp
qed

theorem pack_probe_sum: !w keep j.
  (!i. i < 16 ==> lane_at 0 w i 0 = (if keep (j + i) then 255 else 0)) ==>
  lane_sum 0 w 0 0 = wall 1 (+) (\i. if keep (j + i) then 255 else 0)
proof
  intro; unfold_at h1 [lane_at_def, pow2_zero]; unfold [lane_sum_def]; rewrite [pow2_zero]
  apply wall_same { left; simp } { intro; apply h1; arith }
qed

theorem pack_probe_value: !v u x. pack_fixed (UPDATE v 8 x) u ==> u 8 = x
proof
  intro; unfold_at h1 [pack_fixed_def]
  have out "u 8 = UPDATE v 8 x 8" { apply h1; arith }
  simp [out, UPDATE_def]
qed

theorem pack_probe_count: !keep j a v r f R W z c p q t h nf vf post.
  f p = Wide (Wadds 0 1 1) ==> WADD p 4 = q ==>
  f q = Wide (Wfmovw 8 1) ==> WADD q 4 = t ==>
  pack_fixed v r ==> vget r 1 = vall a ==>
  (!i. i < 16 ==> lane_at 0 a i 0 = (if keep (j + i) then 255 else 0)) ==>
  (!u. pack_fixed (UPDATE v 8 (MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256)) u ==>
    returns f R W (Mach u z c t h nf vf) post) ==>
  returns f R W (Mach r z c p h nf vf) post
proof
  intro
  have low "!x. lane_at 2 (lane_join 3 (MOD x 256) 0 0) 0 0 = MOD x 256"
  { intro; apply join_first "2" "4" "4294967296" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  have total "lane_sum 0 a 0 0 = wall 1 (+) (\i. if keep (j + i) then 255 else 0)"
  { apply pack_probe_sum "a" "keep" "j"; assumption }
  apply step_add_across "0" "1" "256" "1" "1" "a" "q"
    { assumption } { assumption } { simp [pow2_num] } { simp [pow2_num] } { left; simp } { assumption }
  apply step_out_word "8" "1" "lane_join 3 (MOD (lane_sum 0 a 0 0) 256) 0 0" "t"
    { assumption } { assumption } { apply vget_own } { arith }
  rewrite [low, total]
  apply h8; apply pack_update { apply pack_vec { assumption } { left; arith } { arith } } { arith }
qed

theorem pack_probe_load: !base n j key v f R W z c p q h nf vf post.
  f p = Vector (Vldr 16 0 0 1) ==> WADD p 4 = q ==>
  ordinary base n h ==> permits R base n ==> j + 16 <= n ==>
  v 0 = base ==> v 1 = j ==> vget v 27 = vall (lane_spread 0 key 0 0) ==>
  (!r. pack_fixed v r ==> vget r 0 = vall (load 16 h (base + j)) ==>
    vget r 27 = vall (lane_spread 0 key 0 0) ==>
    returns f R W (Mach r z c q h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro; unfold_at h3 [ordinary_def]; unfold_at h4 [permits_def]
  have room "!i. i < 16 ==> R (base + j + i)"
  { intro; have at "base + j + i = base + (j + i)" { arith }; rewrite [at]; apply h4; arith }
  have bytes "!i. i < 16 ==> h (base + j + i) < 256"
  { intro; have at "base + j + i = base + (j + i)" { arith }; rewrite [at]; apply h10; arith }
  apply step_mem_in "Vector (Vldr 16 0 0 1)" "16" "0" "0" "base + j" "load 16 h (base + j)" "q"
    { assumption } { assumption }
    { apply word_vldr "16" "0" "0" "1" "j" "base"
      { assumption } { assumption } { apply wadd_small >> arith } { arith } { arith } { assumption } }
    { arith } { arith } { assumption }
    { apply whole_vload { assumption } { simp } }
  apply h9 { apply pack_vec { apply pack_same } { left; arith } { arith } } { apply vget_own }
  have other "vget (setv v 0 (vall (load 16 h (base + j)))) 27 = vget v 27" { apply vget_above; arith }
  rewrite [other]; assumption
qed

theorem pack_probe_compare: !op test base n j key v f R W z c p h nf vf post.
  pack_probe_test op test ==> f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = op ==> p + 8 < WORD ==>
  ordinary base n h ==> permits R base n ==> j + 16 <= n ==> key < 256 ==>
  v 0 = base ==> v 1 = j ==> vget v 27 = vall (lane_spread 0 key 0 0) ==>
  (!r w. pack_fixed v r ==> vget r 1 = vall w ==>
    (!i. i < 16 ==> lane_at 0 w i 0 = (if test (h (base + (j + i))) key then 255 else 0)) ==>
    returns f R W (Mach r z c (p + 8) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  have bytes "!i. i < 16 ==> h (base + j + i) < 256"
  { unfold_at h5 [ordinary_def]; intro; have at "base + j + i = base + (j + i)" { arith }; rewrite [at]; apply h13; arith }
  apply pack_probe_load "base" "n" "j" "key" "v" "f" "R" "W" "z" "c" "p" "p + 4"
    { assumption } { apply wadd_small >> arith } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption }
  intro; unfold_at h1 [pack_probe_test_def]
  apply h1 "load 16 h (base + j)" "lane_spread 0 key 0 0" "f" "R" "W" "r" "z" "c" "p + 4" "h" "nf" "vf" "p + 8"
    { assumption } { apply wadd_small >> arith } { assumption } { assumption }
  intro
  apply h12 "setv r 1 (vall w)" "w"
    { apply pack_vec { assumption } { left; arith } { arith } } { apply vget_own }
  intro
  have first "lane_at 0 (load 16 h (base + j)) i 0 = h (base + j + i)"
  { rewrite [look_byte]; unfold [vbyte_def]; apply load_digit >> assumption }
  have second "lane_at 0 (lane_spread 0 key 0 0) i 0 = key"
  { have value "lane_at 0 (lane_spread 0 key 0 0) i 0 = MOD key 256"
    { apply at_spread "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    arith }
  have at "base + j + i = base + (j + i)" { arith }
  note same h16 "i"; use same; rewrite [same, first, second, at]
qed

theorem pack_probe_invert: !op test base n j key keep v f R W z c p h nf vf post.
  pack_probe_test op test ==> f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = op ==>
  f (p + 8) = Wide (Wnot 1 1) ==> f (p + 12) = Wide (Wadds 0 1 1) ==>
  f (p + 16) = Wide (Wfmovw 8 1) ==> p + 20 < WORD ==>
  ordinary base n h ==> permits R base n ==> j + 16 <= n ==> key < 256 ==>
  (!i. i < n ==> keep i = ~(test (h (base + i)) key)) ==>
  v 0 = base ==> v 1 = j ==> vget v 27 = vall (lane_spread 0 key 0 0) ==>
  (!u. pack_fixed (UPDATE v 8 (MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256)) u ==>
    returns f R W (Mach u z c (p + 20) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  apply pack_probe_compare "op" "test" "base" "n" "j" "key"
    { assumption } { assumption } { assumption } { arith } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  apply step_not "1" "1" "w" "p + 12"
    { assumption } { apply wadd_small >> arith } { assumption }
  apply pack_probe_count "keep" "j" "lane_sub 0 (lane_spread 0 255 0 0) w 0" "v" "setv r 1 (vall (lane_sub 0 (lane_spread 0 255 0 0) w 0))" "f" "R" "W" "z" "c" "p + 12" "p + 16" "p + 20"
    { assumption } { apply wadd_small >> arith } { assumption } { apply wadd_small >> arith }
    { apply pack_vec { assumption } { left; arith } { arith } } { apply vget_own }
    { intro
      have chosen "keep (j + i) = ~(test (h (base + (j + i))) key)" { apply h12; arith }
      rewrite [chosen]; apply pack_probe_flip { assumption } { apply h19; assumption } }
    { assumption }
qed

theorem pack_probe: !base n j key keep v f R W z c p h nf vf post.
  f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = Vector (Vceq 1 0 27) ==>
  f (p + 8) = Wide (Wnot 1 1) ==> f (p + 12) = Wide (Wadds 0 1 1) ==>
  f (p + 16) = Wide (Wfmovw 8 1) ==> p + 20 < WORD ==>
  ordinary base n h ==> permits R base n ==> j + 16 <= n ==> key < 256 ==>
  (!i. i < n ==> keep i = ~(h (base + i) = key)) ==>
  v 0 = base ==> v 1 = j ==> vget v 27 = vall (lane_spread 0 key 0 0) ==>
  (!u. pack_fixed (UPDATE v 8 (MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256)) u ==>
    returns f R W (Mach u z c (p + 20) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  apply pack_probe_invert "Vector (Vceq 1 0 27)" "\x y. x = y" "base" "n" "j" "key" "keep"
    >> { assumption | apply pack_probe_ceq }
qed

theorem pack_probe_equal: !base n j key keep v f R W z c p h nf vf post.
  f p = Vector (Vldr 16 0 0 1) ==> f (p + 4) = Vector (Vceq 1 0 27) ==>
  f (p + 8) = Wide (Wadds 0 1 1) ==> f (p + 12) = Wide (Wfmovw 8 1) ==> p + 16 < WORD ==>
  ordinary base n h ==> permits R base n ==> j + 16 <= n ==> key < 256 ==>
  (!i. i < n ==> keep i = (h (base + i) = key)) ==>
  v 0 = base ==> v 1 = j ==> vget v 27 = vall (lane_spread 0 key 0 0) ==>
  (!u. pack_fixed (UPDATE v 8 (MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256)) u ==>
    returns f R W (Mach u z c (p + 16) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  apply pack_probe_compare "Vector (Vceq 1 0 27)" "\x y. x = y" "base" "n" "j" "key"
    { apply pack_probe_ceq } { assumption } { assumption } { arith } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  apply pack_probe_count "keep" "j" "w" "v" "r" "f" "R" "W" "z" "c" "p + 8" "p + 12" "p + 16"
    { assumption } { apply wadd_small >> arith } { assumption } { apply wadd_small >> arith }
    { assumption } { assumption }
    { intro
      have chosen "keep (j + i) = (h (base + (j + i)) = key)" { apply h10; arith }
      rewrite [chosen]; apply h17; assumption }
    { assumption }
qed
