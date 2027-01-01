define pack_unzip_code f p =
  f p = Wide (Wlogic 0 2 4 4 30) /\
  f (p + 4) = Vector (Vand 6 4 29) /\
  f (p + 8) = Wide (Wshift 1 0 12 4 4) /\
  f (p + 12) = Wide (Wmix 3 0 16 6 4) /\
  f (p + 16) = Wide (Wmix 7 0 17 6 4) /\
  f (p + 20) = Wide (Wtable 0 0 0 16) /\
  f (p + 24) = Wide (Wtable 0 1 1 17) /\
  f (p + 28) = Wide (Wlogic 0 2 7 7 30) /\
  f (p + 32) = Vector (Vand 6 7 29) /\
  f (p + 36) = Wide (Wshift 1 0 12 7 7) /\
  f (p + 40) = Wide (Wmix 3 0 16 6 7) /\
  f (p + 44) = Wide (Wmix 7 0 17 6 7) /\
  f (p + 48) = Wide (Wtable 0 2 2 16) /\
  f (p + 52) = Wide (Wtable 0 3 3 17);

theorem pack_unzip: !x y a b d e f R W v z c p m nf vf post.
  pack_unzip_code f p ==> p + 56 < WORD ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall d ==> vget v 3 = vall e ==>
  vget v 4 = vall x ==> vget v 7 = vall y ==>
  vget v 29 = vall (lane_spread 0 15 0 0) ==> vget v 30 = vall (lane_spread 3 9838263503687778304 0 0) ==>
  (!u. pack_fixed v u ==>
    vget u 0 = vall (unpack_words x y a b d e 0) ==> vget u 1 = vall (unpack_words x y a b d e 1) ==>
    vget u 2 = vall (unpack_words x y a b d e 2) ==> vget u 3 = vall (unpack_words x y a b d e 3) ==>
    returns f R W (Mach u z c (p + 56) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  unfold_at h1 [pack_unzip_code_def]
  apply step_or "0" "1" "16" "4" "4" "30" "x" "lane_spread 3 9838263503687778304 0 0" "p + 4"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { assumption } { assumption }
  apply step_and "0" "1" "16" "6" "4" "29" "unpack_biased x" "lane_spread 0 15 0 0" "p + 8"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { simp [vget_own, unpack_biased_def] } { simp [vget_own, vget_other] }
  apply step_right "0" "1" "16" "4" "12" "4" "4" "unpack_biased x" "p + 12"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith } { simp [wsize_def] } { diffs; arith }
    { simp [vget_own, vget_other, unpack_biased_def] }
  apply step_zip "3" "0" "0" "16" "6" "4" "1" "16" "8" "lane_and 0 (unpack_biased x) (lane_spread 0 15 0 0) 0" "lane_right 4 0 (unpack_biased x) 0 0" "unpack_indices x 0" "p + 16"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziplow_0 } { intro; arith } { intro; arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
    { simp [unpack_indices_def, unpack_zip_def, lane_ziplow_def, arith_add_0l] }
  apply step_zip "7" "8" "0" "17" "6" "4" "1" "16" "8" "lane_and 0 (unpack_biased x) (lane_spread 0 15 0 0) 0" "lane_right 4 0 (unpack_biased x) 0 0" "unpack_indices x 2" "p + 20"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziphigh_0 } { intro; arith } { intro; arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
    { simp [unpack_indices_def, unpack_zip_def, lane_ziphigh_def, arith_add_0l] }
  apply step_look "0" "0" "16" "a" "unpack_indices x 0" "p + 24"
    { assumption } { apply wadd_small >> arith } { arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
  apply step_look "1" "1" "17" "b" "unpack_indices x 2" "p + 28"
    { assumption } { apply wadd_small >> arith } { arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
  apply step_or "0" "1" "16" "7" "7" "30" "y" "lane_spread 3 9838263503687778304 0 0" "p + 32"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
  apply step_and "0" "1" "16" "6" "7" "29" "unpack_biased y" "lane_spread 0 15 0 0" "p + 36"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { simp [vget_own, unpack_biased_def] } { simp [vget_own, vget_other] }
  apply step_right "0" "1" "16" "4" "12" "7" "7" "unpack_biased y" "p + 40"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith } { simp [wsize_def] } { diffs; arith }
    { simp [vget_own, vget_other, unpack_biased_def] }
  apply step_zip "3" "0" "0" "16" "6" "7" "1" "16" "8" "lane_and 0 (unpack_biased y) (lane_spread 0 15 0 0) 0" "lane_right 4 0 (unpack_biased y) 0 0" "unpack_indices y 0" "p + 44"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziplow_0 } { intro; arith } { intro; arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
    { simp [unpack_indices_def, unpack_zip_def, lane_ziplow_def, arith_add_0l] }
  apply step_zip "7" "8" "0" "17" "6" "7" "1" "16" "8" "lane_and 0 (unpack_biased y) (lane_spread 0 15 0 0) 0" "lane_right 4 0 (unpack_biased y) 0 0" "unpack_indices y 2" "p + 48"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziphigh_0 } { intro; arith } { intro; arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
    { simp [unpack_indices_def, unpack_zip_def, lane_ziphigh_def, arith_add_0l] }
  apply step_look "2" "2" "16" "d" "unpack_indices y 0" "p + 52"
    { assumption } { apply wadd_small >> arith } { arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
  apply step_look "3" "3" "17" "e" "unpack_indices y 2" "p + 56"
    { assumption } { apply wadd_small >> arith } { arith }
    { simp [vget_own, vget_other] } { simp [vget_own, vget_other] }
  have write "!r n w. (n < 8 \/ 16 <= n) ==> n < 23 ==> pack_fixed v r ==> pack_fixed v (setv r n w)"
  { intro; apply pack_vec >> assumption }
  apply h11 >> { { repeat { apply write { arith } { arith } }; apply pack_same }
    | simp [vget_own, vget_other, unpack_words_def, unpack_data_def] }
qed
