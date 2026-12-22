theorem octet_limit_exists: ?g. g 0 = 1 /\ (!n. g (SUC n) = 256 * g n)
proof
  use num_rec "1" "\(m:num) (n:num). 256 * m"
  exists "g"; simp
qed

specify octet_limit_def octet_limit octet_limit_exists;

theorem read_limits:
  octet_limit 2 = 65536 /\ octet_limit 4 = 4294967296 /\ octet_limit 8 = 18446744073709551616
proof
  have step "!n m. n = SUC m ==> octet_limit n = 256 * octet_limit m" { intro; rewrite [h1, octet_limit_def] }
  have a0 "octet_limit 0 = 1" { rewrite [octet_limit_def] }
  have a1 "octet_limit 1 = 256 * octet_limit 0" { apply step; arith }
  have a2 "octet_limit 2 = 256 * octet_limit 1" { apply step; arith }
  have a3 "octet_limit 3 = 256 * octet_limit 2" { apply step; arith }
  have a4 "octet_limit 4 = 256 * octet_limit 3" { apply step; arith }
  have a5 "octet_limit 5 = 256 * octet_limit 4" { apply step; arith }
  have a6 "octet_limit 6 = 256 * octet_limit 5" { apply step; arith }
  have a7 "octet_limit 7 = 256 * octet_limit 6" { apply step; arith }
  have a8 "octet_limit 8 = 256 * octet_limit 7" { apply step; arith }
  rewrite [a8, a7, a6, a5, a4, a3, a2, a1, a0]; simp
qed

theorem octet_limit_word: octet_limit 8 = WORD
proof rewrite [read_limits, WORD_def] qed

theorem packed_bound: !n h a. (!j. j < n ==> h (a + j) < 256) ==> load n h a < octet_limit n
proof
  apply num_induct
  { intro; rewrite [load_def, octet_limit_def]; simp }
  { intro
    have lo "h a < 256" { have e "h (a + 0) < 256" { apply h2; arith }; have k "a + 0 = a" { arith }; unfold_at e [k]; assumption }
    have hi "load n h (a + 1) < octet_limit n"
    { apply h1; intro
      have offset "a + 1 + j = a + (1 + j)" { arith }
      rewrite [offset]; apply h2; arith }
    rewrite [load_def, octet_limit_def]; arith }
qed

define run_bytes (head:num -> (num -> num) -> bool) dst count (value:num -> num) =
  !i m. head i m ==> i < count ==> head (i + 1) (UPDATE m (dst + i) (value i));

theorem batch_steps: !n head dst count value i m a h.
  run_bytes head dst count value ==> head i m ==> i + n <= count ==>
  (!j. j < n ==> h (a + j) = value (i + j) /\ h (a + j) < 256) ==>
  head (i + n) (store n m (dst + i) (load n h a))
proof
  apply num_induct
  { intro; rewrite [store_def]; simp }
  { intro
    have first "h a = value i /\ h a < 256"
    { have z "h (a + 0) = value (i + 0) /\ h (a + 0) < 256" { apply h5; arith }; have k "a + 0 = a" { arith }; have l "i + 0 = i" { arith }; unfold_at z [k, l]; split >> assumption }
    have low "MOD (h a + 256 * load n h (a + 1)) 256 = h a"
    { apply arith_mod "h a + 256 * load n h (a + 1)" "256" "load n h (a + 1)" "h a" >> arith }
    have rest "DIV (h a + 256 * load n h (a + 1)) 256 = load n h (a + 1)"
    { apply arith_div "h a + 256 * load n h (a + 1)" "256" "load n h (a + 1)" "h a" >> arith }
    have step "head (i + 1) (UPDATE m (dst + i) (h a))"
    { unfold_at h2 [run_bytes_def]; rewrite [first]; apply h2 { assumption } { arith } }
    have end_at "i + SUC n = i + 1 + n" { arith }
    have more "dst + i + 1 = dst + (i + 1)" { arith }
    rewrite [load_def, store_def, low, rest, end_at, more]
    apply h1 "head" "dst" "count" "value" "i + 1" "UPDATE m (dst + i) (h a)" "a + 1" "h"
    { assumption } { assumption } { arith }
    { intro
      have src "a + 1 + j = a + (1 + j)" { arith }
      have pos "i + 1 + j = i + (1 + j)" { arith }
      rewrite [src, pos]; apply h5; arith } }
qed

define bytes_from value i (m:num -> num) p n =
  !j. j < n ==> m (p + j) = value (i + j) /\ m (p + j) < 256;

theorem low_bytes: !value i m p.
  bytes_from value i m p 16 ==> bytes_from value i m p 8
proof
  intro; unfold_at h1 [bytes_from_def]; unfold [bytes_from_def]
  intro; apply h1; arith
qed

theorem high_bytes: !value i m p.
  bytes_from value i m p 16 ==> bytes_from value (i + 8) m (p + 8) 8
proof
  intro; unfold_at h1 [bytes_from_def]; unfold [bytes_from_def]; intro
  have src "p + 8 + j = p + (8 + j)" { arith }
  have pos "i + 8 + j = i + (8 + j)" { arith }
  rewrite [src, pos]; apply h1; arith
qed

theorem packed_word: !value i m p. bytes_from value i m p 8 ==> load 8 m p < WORD
proof
  intro
  have bound "load 8 m p < octet_limit 8"
  { apply packed_bound; intro; unfold_at h1 [bytes_from_def]
    have b "m (p + j) = value (i + j) /\ m (p + j) < 256" { apply h1; assumption }
    cases b; assumption }
  unfold_at bound [octet_limit_word]; assumption
qed

define put_pair m dst lo hi = store 8 (store 8 m dst lo) (dst + 8) hi;

theorem advance_pair: !head dst count value i m p.
  run_bytes head dst count value ==> head i m ==> i + 16 <= count ==>
  bytes_from value i m p 16 ==>
  head (i + 16) (put_pair m (dst + i) (load 8 m p) (load 8 m (p + 8)))
proof
  intro
  have first "bytes_from value i m p 8" { apply low_bytes; assumption }
  have last "bytes_from value (i + 8) m (p + 8) 8" { apply high_bytes; assumption }
  have half "head (i + 8) (store 8 m (dst + i) (load 8 m p))"
  { unfold_at first [bytes_from_def]; apply batch_steps "8" "head" "dst" "count" "value" >> { assumption | arith } }
  have end_at "i + 16 = i + 8 + 8" { arith }
  have more "dst + i + 8 = dst + (i + 8)" { arith }
  unfold_at last [bytes_from_def]; rewrite [put_pair_def, end_at, more]
  apply batch_steps "8" "head" "dst" "count" "value" >> { assumption | arith }
qed

theorem within_word: !x. x < WORD ==> MOD x WORD = x
proof intro; apply arith_mod "x" "WORD" "0" "x" >> arith qed

define load_pair (v:num -> num) m a =
  UPDATE (UPDATE (UPDATE v 11 (a + 16)) 13 (load 8 m a)) 14 (load 8 m (a + 8));

theorem read_pair: !v z c p m nf vf R W a.
  v 11 = a ==> a + 16 < WORD ==> permits R a 16 ==>
  load 8 m a < WORD ==> load 8 m (a + 8) < WORD ==> p + 4 < WORD ==>
  go (Ext (Ldp 2 1 13 14 11 2 16)) R W v z c p m nf vf =
    Mach (load_pair v m a) z c (p + 4) m nf vf
proof
  intro; unfold_at h3 [permits_def]
  have room "a + 16 <= WORD" { arith }
  have bump "WADD a 16 = a + 16" { apply wadd_small >> arith }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have lo "MOD (load 8 m a) WORD = load 8 m a" { apply within_word; assumption }
  have hi "MOD (load 8 m (a + 8)) WORD = load 8 m (a + 8)" { apply within_word; assumption }
  rewrite [go_def, ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aldv_def, aput_def, alim_def, load_pair_def,
        h1, room, bump, pc, lo, hi]
qed

theorem write_pair: !v z c p m nf vf R W a x y.
  v 12 = a ==> a + 16 < WORD ==> permits W a 16 ==>
  v 13 = x ==> v 14 = y ==> x < WORD ==> y < WORD ==> p + 4 < WORD ==>
  go (Ext (Ldp 2 0 13 14 12 2 16)) R W v z c p m nf vf =
    Mach (UPDATE v 12 (a + 16)) z c (p + 4) (put_pair m a x y) nf vf
proof
  intro; unfold_at h3 [permits_def]
  have room "a + 16 <= WORD" { arith }
  have bump "WADD a 16 = a + 16" { apply wadd_small >> arith }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have lo "MOD x WORD = x" { apply within_word; assumption }
  have hi "MOD y WORD = y" { apply within_word; assumption }
  rewrite [go_def, ago_def]
  simp [apair_def, aaddr_def, awb_def, aok_def, aget_def, alim_def, put_pair_def,
        h1, h4, h5, room, bump, pc, lo, hi]
qed

theorem access_window: !allows base n i k.
  permits allows base n ==> i + k <= n ==> permits allows (base + i) k
proof
  intro; unfold [permits_def]; unfold_at h1 [permits_def]; intro
  have offset "base + i + i' = base + (i + i')" { arith }
  rewrite [offset]; apply h1; arith
qed

theorem used_bytes: !total left used.
  total < WORD ==> used + left = total ==> WSUB total left = used
proof
  intro; have valid "left <= total" { arith [arith_zero_le] }
  have sub "WSUB total left = DIFF total left" { apply checked_sub >> assumption }
  have eq "total = left + DIFF total left" { apply diff_spec; assumption }
  arith
qed

theorem keep_tmp: !r v d val.
  kept r v ==> 8 <= d ==> d < 16 ==> kept r (UPDATE v d val)
proof
  intro; unfold [kept_def]; split
  { intro; have away "~(j = d)" { arith }
    rewrite [UPDATE_def, away, select_no]; apply preserved_arg >> assumption }
  { intro; have away "~(j = d)" { arith }
    rewrite [UPDATE_def, away, select_no]; apply preserve >> assumption }
qed

theorem keep_pair: !r v m a. kept r v ==> kept r (load_pair v m a)
proof
  intro; unfold [load_pair_def]
  apply keep_tmp { apply keep_tmp { apply keep_tmp >> { arith | assumption } } { arith } { arith } } { arith } { arith }
qed

define transfer_from (head:num -> (num -> num) -> bool) dst src count =
  !i m. head i m ==> i + 16 <= count ==>
    load 8 m (src + i) < WORD /\ load 8 m (src + i + 8) < WORD /\
    head (i + 16) (put_pair m (dst + i) (load 8 m (src + i)) (load 8 m (src + i + 8)));

theorem batch_transfer: !value head dst src count.
  run_bytes head dst count value ==>
  (!i m. head i m ==> !j. j < count ==> m (src + j) = value j /\ m (src + j) < 256) ==>
  transfer_from head dst src count
proof
  intro; unfold [transfer_from_def]; intro
  have same "bytes_from value i m (src + i) 16"
  { unfold [bytes_from_def]; intro
    have offset "src + i + j = src + (i + j)" { arith }
    rewrite [offset]; apply h2 "i" { assumption } { arith } }
  conjs
  { apply packed_word "value" "i"; apply low_bytes; assumption }
  { apply packed_word "value" "i + 8"; apply high_bytes; assumption }
  { apply advance_pair "head" "dst" "count" "value" >> assumption }
qed

define pair_body (f:num -> instr) p =
  f (p + 20) = Ext (Ldp 2 1 13 14 11 2 16) /\
  f (p + 24) = Ext (Ldp 2 0 13 14 12 2 16) /\
  f (p + 28) = Subi 9 9 16;

define streaming f R W r p head post dst src count i =
  !v z c m nf vf. kept r v ==> head i m ==>
    i + v 9 = count ==> v 10 = 16 ==> v 11 = src + i ==> v 12 = dst + i ==>
    returns f R W (Mach v z c (p + 32) m nf vf) post;

theorem stream_step: !f R W r p head post dst src count i v z c m nf vf.
  pair_body f p ==> p + 32 < WORD ==> src + count < WORD ==> dst + count < WORD ==>
  permits R src count ==> permits W dst count ==> transfer_from head dst src count ==>
  kept r v ==> head i m ==> i + v 9 = count ==> v 10 = 16 ==>
  v 11 = src + i ==> v 12 = dst + i ==> 16 <= v 9 ==>
  streaming f R W r p head post dst src count (i + 16) ==>
  returns f R W (Mach v z c (p + 20) m nf vf) post
proof
  intro
  have room "i + 16 <= count" { arith }
  have load_ok "permits R (src + i) 16" { apply access_window "R" "src" "count" >> assumption }
  have store_ok "permits W (dst + i) 16" { apply access_window "W" "dst" "count" >> assumption }
  have yes "load 8 m (src + i) < WORD /\ load 8 m (src + i + 8) < WORD /\ head (i + 16) (put_pair m (dst + i) (load 8 m (src + i)) (load 8 m (src + i + 8)))"
  { unfold_at h7 [transfer_from_def]; apply h7 >> assumption }
  cases yes; unfold_at h1 [pair_body_def]
  have read "go (Ext (Ldp 2 1 13 14 11 2 16)) R W v z c (p + 20) m nf vf = Mach (load_pair v m (src + i)) z c (p + 20 + 4) m nf vf"
  { apply read_pair >> { assumption | arith } }
  have write "go (Ext (Ldp 2 0 13 14 12 2 16)) R W (load_pair v m (src + i)) z c (p + 24) m nf vf = Mach (UPDATE (load_pair v m (src + i)) 12 (dst + i + 16)) z c (p + 24 + 4) (put_pair m (dst + i) (load 8 m (src + i)) (load 8 m (src + i + 8))) nf vf"
  { apply write_pair >> { assumption | arith | simp [load_pair_def, UPDATE_def] } }
  have p24 "p + 20 + 4 = p + 24" { arith }
  have p28 "p + 24 + 4 = p + 28" { arith }
  have p32 "WADD (p + 28) 4 = p + 32" { apply wadd_small >> arith }
  apply enter "Ext (Ldp 2 1 13 14 11 2 16)" { assumption }
  rewrite [read, p24]
  apply enter "Ext (Ldp 2 0 13 14 12 2 16)" { assumption }
  rewrite [write, p28]
  apply enter "Subi 9 9 16" { assumption }
  rewrite [go_def, p32]
  unfold_at h15 [streaming_def]; apply h15
  { apply keep_tmp { apply keep_tmp { apply keep_pair; assumption } { arith } { arith } } { arith } { arith } }
  { assumption }
  { have rest "v 9 = 16 + DIFF (v 9) 16" { apply diff_spec; assumption }
    have down "WSUB (v 9) 16 = DIFF (v 9) 16" { apply checked_sub >> arith [arith_zero_le] }
    simp [load_pair_def, UPDATE_def, down]; arith }
  { simp [load_pair_def, UPDATE_def] }
  { simp [load_pair_def, UPDATE_def]; arith }
  { simp [load_pair_def, UPDATE_def]; arith }
qed

define pair_test (f:num -> instr) p len =
  f (p + 32) = Cmp 9 10 /\
  f (p + 36) = Bhs 18446744073709551600 /\
  f (p + 40) = Sub 8 len 9;

define handoff f R W r p (head:num -> (num -> num) -> bool) post =
  !i v z c m nf vf. kept r v ==> v 8 = i ==> head i m ==>
  returns f R W (Mach v z c p m nf vf) post;

theorem stream_loop: !f R W (r:num -> num) p head post dst src len.
  len < 8 ==> pair_body f p ==> pair_test f p len ==> p + 44 < WORD ==>
  src + r len < WORD ==> dst + r len < WORD ==>
  permits R src (r len) ==> permits W dst (r len) ==> transfer_from head dst src (r len) ==>
  handoff f R W r (p + 44) head post ==>
  !i. streaming f R W r p head post dst src (r len) i
proof
  intro; gen "i"; apply forward_induct "r len"; intro
  unfold [streaming_def]; intro
  unfold_at h3 [pair_test_def]
  have cmp_pc "WADD (p + 32) 4 = p + 36" { apply wadd_small >> arith }
  apply enter "Cmp 9 10" { assumption }
  rewrite [go_def, h15, cmp_pc]
  apply enter "Bhs 18446744073709551600" { assumption }
  cases "16 <= v 9"
  { have again "(if 16 <= v 9 then WADD (p + 36) 18446744073709551600 else WADD (p + 36) 4) = p + 20"
    { apply take_yes { assumption }
      apply pc_back { rewrite [WORD_def]; arith } { arith } }
    rewrite [go_def, again]
    apply stream_step "f" "R" "W" "r" "p" "head" "post" "dst" "src" "r len" "i" >>
      { assumption | arith | { apply h11 >> arith } } }
  { have done "(if 16 <= v 9 then WADD (p + 36) 18446744073709551600 else WADD (p + 36) 4) = p + 40"
    { apply take_no { assumption } { apply wadd_small >> arith } }
    rewrite [go_def, done]
    apply enter "Sub 8 len 9" { assumption }
    have finish "WADD (p + 40) 4 = p + 44" { apply wadd_small >> arith }
    have arg "v len = r len" { apply preserved_arg >> assumption }
    have used "WSUB (r len) (v 9) = i" { apply used_bytes >> arith [arith_zero_le] }
    rewrite [go_def, arg, used, finish]
    unfold_at h10 [handoff_def]; apply h10 "i"
    { apply keep_tmp >> { assumption | arith } }
    { simp [UPDATE_def] }
    { assumption } }
qed

define pair_block (f:num -> instr) p dst src len target origin =
  f p = Mov 9 len /\ f (p + 4) = Movz 10 16 /\
  f (p + 8) = Addi 11 src origin /\ f (p + 12) = Addi 12 dst target /\
  f (p + 16) = Branch 16 /\ pair_body f p /\ pair_test f p len;

theorem stream_start: !head dst src len target origin (r:num -> num) f R W v z c p m nf vf post.
  dst < 8 ==> src < 8 ==> len < 8 ==>
  pair_block f p dst src len target origin ==> p + 44 < WORD ==>
  r src + origin + r len < WORD ==> r dst + target + r len < WORD ==>
  permits R (r src + origin) (r len) ==> permits W (r dst + target) (r len) ==>
  head 0 m ==> transfer_from head (r dst + target) (r src + origin) (r len) ==>
  handoff f R W r (p + 44) head post ==> kept r v ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h4 [pair_block_def]
  have p4 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have p8 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have p12 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have p16 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have p32 "WADD (p + 16) 16 = p + 32" { apply wadd_small >> arith }
  have start "streaming f R W r p head post (r dst + target) (r src + origin) (r len) 0" { apply stream_loop >> assumption }
  have s9 "~(src = 9)" { arith }
  have s10 "~(src = 10)" { arith }
  have d9 "~(dst = 9)" { arith }
  have d10 "~(dst = 10)" { arith }
  have d11 "~(dst = 11)" { arith }
  have dst_at "WADD (r dst) target = r dst + target" { apply wadd_small >> arith [arith_zero_le] }
  have src_at "WADD (r src) origin = r src + origin" { apply wadd_small >> arith [arith_zero_le] }
  apply enter "Mov 9 len" { assumption }
  rewrite [go_def, p4]
  apply enter "Movz 10 16" { assumption }
  rewrite [go_def, p8]
  apply enter "Addi 11 src origin" { assumption }
  rewrite [go_def, p12]
  apply enter "Addi 12 dst target" { assumption }
  rewrite [go_def, p16]
  apply enter "Branch 16" { assumption }
  rewrite [go_def, p32]
  have source "v src = r src" { apply preserved_arg >> assumption }
  have target_at "v dst = r dst" { apply preserved_arg >> assumption }
  have count "v len = r len" { apply preserved_arg >> assumption }
  unfold_at start [streaming_def]; apply h20
  { unfold [kept_def]; split
    { intro; simp [UPDATE_def]; ifs; apply preserved_arg >> assumption }
    { intro; simp [UPDATE_def]; ifs; apply preserve >> assumption } }
  { assumption }
  { simp [UPDATE_def, source, target_at, count, src_at, dst_at] }
  { simp [UPDATE_def, source, target_at, count, src_at, dst_at] }
  { simp [UPDATE_def, source, target_at, count, src_at, dst_at] }
  { simp [UPDATE_def, source, target_at, count, src_at, dst_at] }
qed

define cursor (states:num -> (num -> num) -> (num -> num) -> bool) i m = !a. states i a m;

theorem resume_scalar: !skip at states f R W r p post.
  f (p + 44) = Branch skip ==> 44 + skip = at ==> p + at < WORD ==>
  (!i. ready f R W r (p + at) states post i) ==>
  handoff f R W r (p + 44) (cursor states) post
proof
  intro; unfold [handoff_def]; intro
  have pc "WADD (p + 44) skip = p + at" { apply wadd_small >> arith }
  apply enter "Branch skip" { assumption }
  rewrite [go_def, pc]
  apply resume_at "states" "i" "f" "R" "W" "r" >> { assumption | { unfold_at h7 [cursor_def]; apply h7 } | { apply h4 } }
qed

theorem group_stores: !seed edge inv dst src count modified h.
  ordinary src count h ==>
  (!i. i < count ==> modified (dst + i)) ==>
  (!i. i < count ==> ~modified (src + i)) ==>
  (!i a m. inv i a m ==> live modified h m) ==>
  (!i a m. i <= count ==> live modified h m ==> inv i a m) ==>
  (!i a b m. i < count ==> edge i a m (i + 1) b (UPDATE m (dst + i) (h (src + i)))) ==>
  transfer_from (cursor (tracked seed edge inv)) dst src count
proof
  intro; apply batch_transfer "\i. h (src + i)"
  { unfold [run_bytes_def]; intro
    unfold_at h7 [cursor_def]; unfold [cursor_def]; intro
    have state "tracked seed edge inv i a m" { apply h7 }
    have valid "inv i a m" { apply at_visit "seed" "edge" >> assumption }
    apply next_visit "i" "a" "m" { assumption } { apply h6; assumption }
    apply h5 { arith }
    apply live_store
    { apply h4 "i" "a" >> assumption }
    { apply h2; assumption }
    { apply typed_at "src" "count" >> assumption } }
  { intro; unfold_at h7 [cursor_def]
    have state "tracked seed edge inv i (\j. 0) m" { apply h7 }
    have valid "inv i (\j. 0) m" { apply at_visit "seed" "edge" >> assumption }
    have keep "live modified h m" { apply h4 "i" "\j. 0" >> assumption }
    have same "m (src + j) = h (src + j)"
    { apply live_read "modified" { assumption } { apply h3; assumption } }
    split { assumption }; rewrite [same]; apply typed_at "src" "count" >> assumption }
qed

theorem checked_transfer: !changed seed edge inv dst cap src span len target origin skip at (r:num -> num) f R W v z c p h nf vf post.
  dst < 8 ==> src < 8 ==> len < 8 ==>
  pair_block f p dst src len target origin ==> f (p + 44) = Branch skip ==> 44 + skip = at ==> p + at < WORD ==>
  ordinary (r dst) cap h ==> ordinary (r src) span h ==>
  target + r len <= cap ==> origin + r len <= span ==>
  (!i. i < r len ==> changed (r dst + target + i)) ==>
  (!i. i < r len ==> ~changed (r src + origin + i)) ==>
  permits R (r src) span ==> permits W (r dst) cap ==>
  (!a. seed 0 a h) ==>
  (!i a m. inv i a m ==> live changed h m) ==>
  (!i a m. i <= r len ==> live changed h m ==> inv i a m) ==>
  (!i a b m. i < r len ==> edge i a m (i + 1) b (UPDATE m (r dst + target + i) (h (r src + origin + i)))) ==>
  (!i. ready f R W r (p + at) (tracked seed edge inv) post i) ==>
  kept r v ==> returns f R W (Mach v z c p h nf vf) post
proof
  intro
  apply stream_start "cursor (tracked seed edge inv)" "dst" "src" "len" "target" "origin" "r"
  { assumption } { assumption } { assumption } { assumption } { arith [arith_zero_le] }
  { unfold_at h9 [ordinary_def]; arith }
  { unfold_at h8 [ordinary_def]; arith }
  { apply permits_view "r src" "span" >> assumption }
  { apply permits_view "r dst" "cap" >> assumption }
  { unfold [cursor_def]; intro; apply first_visit { apply h16 }
    apply h18 { arith [arith_zero_le] } { apply live_entry } }
  { apply group_stores "seed" "edge" "inv" "r dst + target" "r src + origin" "r len" "changed" "h"
    { apply ordinary_view "r src" "span" >> assumption }
    { assumption } { assumption }
    { assumption } { assumption } { assumption } }
  { apply resume_scalar "skip" "at" >> assumption }
  { assumption }
qed
