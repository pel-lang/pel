define pack_mixed_code f p =
  pack_shift_code f p /\ pack_unzip_code f (p + 40) /\ pack_writes_code f (p + 96);

theorem pack_mixed_tables: !v u. pack_fixed v u ==> pack_tables v ==> pack_tables u
proof
  intro; unfold_at h1 [pack_fixed_def]
  have nine "u 9 = v 9" { apply h1; arith }
  unfold [pack_tables_def]; unfold_at h2 [pack_tables_def]; simp [nine, h4]
qed

theorem pack_mixed_frame: !v u s. pack_fixed v u ==> pack_writes_frame u s ==> pack_tables v ==>
  pack_tables s /\ (!j. j < 10 ==> ~(j = 3) ==> s j = v j) /\
  (!j. 16 <= j ==> ~scratch j ==> s j = v j) /\ (!j. 20 <= j ==> vget s j = vget v j)
proof
  intro
  have tables "pack_tables s"
  { apply pack_writes_tables "u" { assumption } { apply pack_mixed_tables "v" >> assumption } }
  unfold_at h1 [pack_fixed_def]; unfold_at h2 [pack_writes_frame_def]
  conjs
  { assumption }
  { intro; have old "s j = u j" { apply h2 >> arith }; rewrite [old]; apply h1; arith }
  { intro; have old "s j = u j" { apply h2 >> arith }; rewrite [old]; apply h4 >> assumption }
  { intro; rewrite [h6]; apply h5; assumption }
qed

theorem pack_mixed_stride: !v mask rank keep n i.
  pack_rank rank keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) mask ==>
  v 8 = selector_counts mask ==>
  v 8 < WORD /\ (!t. t < 8 ==> vbyte (v 8) t = DIFF (rank (i + 8 * t + 8)) (rank (i + 8 * t)))
proof
  intro; rewrite [h4]; split
  { unfold [selector_counts_def]; apply lane_limit; simp [pow2_num, WORD_def] }
  { use selector_lanes "rank" "keep" "n" "i" "mask"; assumption }
qed

theorem pack_mixed_vectors: !u data.
  vget u 0 = vall (data 0) ==> vget u 1 = vall (data 1) ==>
  vget u 2 = vall (data 2) ==> vget u 3 = vall (data 3) ==>
  !t. t < 4 ==> vget u t = vall (data t)
proof
  intro; cases "t = 0" { simp }; cases "t = 1" { simp }; cases "t = 2" { simp }
  have last "t = 3" { arith }; rewrite [last]; assumption
qed

theorem pack_mixed_unzip: !x y a b d e words f R W v z c p m nf vf post.
  pack_unzip_code f p ==> p + 56 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall d ==> vget v 3 = vall e ==>
  vget v 4 = vall x ==> vget v 7 = vall y ==>
  pack_words (unpack_words x y a b d e) = words ==>
  (!u data. pack_fixed v u ==> (!j. j < 4 ==> vget u j = vall (data j)) ==>
    pack_words data = words ==> returns f R W (Mach u z c (p + 56) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h3 [pack_tables_def]
  apply pack_unzip "x" "y" "a" "b" "d" "e" >>
    { assumption | { intro; apply h11 "u" "unpack_words x y a b d e"
        { assumption } { apply pack_mixed_vectors >> assumption } { assumption } } }
qed

theorem pack_mixed: !raw f R W p base n keep rank i mask v z c m nf vf post.
  pack_mixed_code f p ==> p + 160 < WORD ==>
  pack_rank rank keep n ==> i + 64 <= n ==> drop_masks (\r. keep (i + r)) mask ==>
  base + n < WORD ==> permits W base n ==> v 3 = base + rank i ==>
  pack_tables v ==> v 8 = selector_counts mask ==>
  vget v 0 = vall (load 16 raw (base + i)) ==> vget v 1 = vall (load 16 raw (base + i + 16)) ==>
  vget v 2 = vall (load 16 raw (base + i + 32)) ==> vget v 3 = vall (load 16 raw (base + i + 48)) ==>
  vget v 4 = vall mask ==> vget v 5 = vall (lane_cnt 0 mask 0 0) ==>
  (!u. u 3 = base + rank (i + 64) ==> pack_tables u ==>
    (!j. j < 10 ==> ~(j = 3) ==> u j = v j) ==>
    (!j. 16 <= j ==> ~scratch j ==> u j = v j) ==> (!j. 20 <= j ==> vget u j = vget v j) ==>
    returns f R W (Mach u z c (p + 160) (pack_stores 8 m base i rank (selector_words mask raw base i)) nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h1 [pack_mixed_code_def]
  apply pack_shift "f" "R" "W" "v" "z" "c" "p" "m" "nf" "vf" "post" "mask"
    { arith } { assumption } { assumption } { assumption } { assumption }
  intro
  note rows pack_mixed_unzip "count_low mask 4112 158782817667724909582135624279842383188 325796146621045775713516282589746 158798437896437949597794739394448947062" "count_high mask 4112 158782817667724909582135624279842383188 325796146621045775713516282589746 158798437896437949597794739394448947062"
  apply rows "load 16 raw (base + i)" "load 16 raw (base + i + 16)" "load 16 raw (base + i + 32)" "load 16 raw (base + i + 48)" "selector_words mask raw base i"
    { assumption } { arith } { apply pack_mixed_tables "v" >> assumption }
    { rewrite [h21]; assumption } { rewrite [h22]; assumption }
    { rewrite [h23]; assumption } { rewrite [h24]; assumption }
    { assumption } { assumption } { rewrite [selector_words_def] }
  intro
  have at "p + 40 + 56 = p + 96" { arith }; rewrite [at]
  have fixed "pack_fixed v u'" { apply pack_trans "u" >> assumption }
  have scalar "!j. j < 64 ==> u' j = v j" { unfold_at fixed [pack_fixed_def]; assumption }
  have baseptr "u' 3 = base + rank i" { simp [scalar, h8] }
  have counts "u' 8 = selector_counts mask" { simp [scalar, h10] }
  use pack_mixed_stride "u'" "mask" "rank" "keep" "n" "i"
  apply pack_writes "f" "R" "W" "p + 96" "base" "n" "keep" "rank" "i" "data"
    { assumption } { arith } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption }
  intro
  have next "p + 96 + 64 = p + 160" { arith }
  use pack_mixed_frame "v" "u'" "u''"
  rewrite [next, h29]; apply h17 >> assumption
qed
