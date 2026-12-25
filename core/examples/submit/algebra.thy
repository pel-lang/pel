define unclobbered (r:num -> num) (v:num -> num) = !j. 16 <= j ==> v j = r j;

define computes image (result:(num -> num) -> num) =
  !lo hi R W r v z c p h nf vf.
    lo <= p ==> p + extent image <= hi ==> hi < WORD ==>
    aligned p ==> loaded image h p ==> unclobbered r v ==>
    returns (within lo hi (fetch h)) R W (Mach v z c p h nf vf)
      (\t. observed t 16 r (result v) h);

theorem fetch_first: !a b c d rest i lo hi h p.
  understood (word a b c d) = i ==>
  lo <= p ==> p + 4 <= hi ==> aligned p ==>
  loaded (Byte a (Byte b (Byte c (Byte d rest)))) h p ==>
  within lo hi (fetch h) p = i
proof
  intro
  have where "lo <= p /\ p + 4 <= hi" { split >> assumption }
  have view "installed (Cons i Nil) (fetch h) p"
  { apply load_word "a" "b" "c" "d" "rest" { assumption }
    { intro; simp [installed_def] } { assumption } { assumption } }
  unfold_at view [installed_def]; simp [within_def, where]
qed

theorem fetched_tail: !a b c d rest h p.
  loaded (Byte a (Byte b (Byte c (Byte d rest)))) h p ==> loaded rest h (p + 4)
proof
  intro; unfold_at h1 [loaded_def]
  have next "p + 4 = p + 1 + 1 + 1 + 1" { arith }
  rewrite [next]; assumption
qed

theorem finish: computes (Byte 192 (Byte 3 (Byte 95 (Byte 214 End)))) (\r. r 0)
proof
  unfold [computes_def]; intro
  have ret "understood (word 192 3 95 214) = Ret" { compute [understood_def, names18_def, names18_in_def, names18_at_def, word_def, decode_def, reg_def, sext_def] }
  have end_at "p + 4 <= hi" { unfold_at h2 [extent_def]; arith }
  apply enter "Ret"
  { apply fetch_first "192" "3" "95" "214" "End" >> assumption }
  rewrite [go_def]; apply leave; unfold [observed_def]
  unfold_at h6 [unclobbered_def]
  conjs >> { simp | assumption | { apply h6; arith } }
qed

define sets instruction dest (value:(num -> num) -> num) =
  !R W v z c p h nf vf.
    go instruction R W v z c p h nf vf =
      Mach (UPDATE v dest (value v)) z c (WADD p 4) h nf vf;

theorem prepend: !a b c d inst dest value suffix result.
  understood (word a b c d) = inst ==> sets inst dest value ==> dest < 16 ==>
  computes suffix result ==>
  computes (Byte a (Byte b (Byte c (Byte d suffix))))
    (\r. result (UPDATE r dest (value r)))
proof
  intro; unfold [computes_def]; intro
  have next "p + 4 + extent suffix <= hi" { unfold_at h6 [extent_def]; arith }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith [arith_zero_le] }
  apply enter "inst"
  { apply fetch_first "a" "b" "c" "d" "suffix" >> { assumption | arith [arith_zero_le] } }
  unfold_at h2 [sets_def]
  have effect "go inst R W v z c' p h nf vf = Mach (UPDATE v dest (value v)) z c' (WADD p 4) h nf vf"
  { apply h2 }
  rewrite [effect, pc]
  unfold_at h4 [computes_def]; apply h4
  { arith } { assumption } { assumption } { apply aligned_next; assumption }
  { apply fetched_tail "a" "b" "c" "d"; assumption }
  { unfold [unclobbered_def]; intro; unfold_at h10 [unclobbered_def]
    have keep "~(j = dest)" { arith }
    rewrite [UPDATE_def, keep, select_no]; apply h10; assumption }
qed

theorem set_mov: !x y. sets (Mov x y) x (\r. r y)
proof unfold [sets_def]; intro; rewrite [go_def] qed

theorem set_add: !x y z. sets (Add x y z) x (\r. WADD (r y) (r z))
proof unfold [sets_def]; intro; rewrite [go_def] qed

theorem set_sub: !x y z. sets (Sub x y z) x (\r. WSUB (r y) (r z))
proof unfold [sets_def]; intro; rewrite [go_def] qed

theorem set_mul: !x y z. sets (Mul x y z) x (\r. WMUL (r y) (r z))
proof unfold [sets_def]; intro; rewrite [go_def] qed

theorem set_literal: !x n. sets (Movz x n) x (\r. n)
proof unfold [sets_def]; intro; rewrite [go_def] qed

theorem register_write: !(before:num -> num) d v. UPDATE before d v d = v
proof intro; simp [UPDATE_def] qed

theorem register_keep: !(before:num -> num) d v k.
  (k = d <=> F) ==> UPDATE before d v k = before k
proof intro; simp [UPDATE_def] qed

define uint32_on (accept:(num -> num) -> bool) (g:(num -> num) -> num) =
  !r. accept r ==> g r < 4294967296;

theorem narrow_arg: !i n. n <= 4294967296 ==>
  uint32_on (\r. r i < WORD /\ r i < n) (\r. r i)
proof intro; unfold [uint32_on_def]; intro; arith qed

theorem narrow_const: !accept n. n < 4294967296 ==> uint32_on accept (\r. n)
proof intro; unfold [uint32_on_def]; intro; assumption qed

theorem possible_input: !i n. 0 < n ==> ?(r:num -> num). r i < WORD /\ r i < n
proof intro; exists "\j. 0"; unfold [WORD_def]; conjs >> { simp | arith } qed

theorem implements: !accept result laws image.
  (?r. accept r) ==> computes image result ==>
  (!r h. accept r ==> laws r h (result r) h) ==>
  complete 16 (\R W r h. accept r) laws image
proof
  intro
  apply replace_contract "(\R W r h. accept r)" "promises 16 laws" "laws"
  { apply certify { simp [entails_def] }
    unfold [conforms_def]; intro
    have exec "returns (within p (p + extent image) (fetch h)) R W (Mach r' z c p h nf vf) (\t. observed t 16 r' (result r') h)"
    { unfold_at h2 [computes_def]; apply h2 >> { assumption | arith | simp [unclobbered_def] } }
    have actual "?t. reaches (within p (p + extent image) (fetch h)) R W (Mach r' z c p h nf vf) t /\ runs R W (Mach r' z c p h nf vf) t /\ observed t 16 r' (result r') h"
    { apply from_returns >> assumption }
    cases actual; exists "t"; split { assumption }; split { assumption }
    unfold [promises_def]; exists "result r'"; exists "h"; split
    { assumption } { apply h3; assumption } }
  { unfold [viable_def]; exists "r"; exists "\i. 0"; assumption }
  { intro; assumption }
  { intro; assumption }
qed

theorem word_function: !image result. computes image result ==>
  complete 16 (\R W r h. T)
    (\r h answer after. answer = result r /\ after = h) image
proof
  intro; apply implements "(\r. T)" "result"
  { exists "\i. 0"; simp } { assumption } { simp }
qed

theorem checked_sum: !accept left right image.
  (?r. accept r) ==> uint32_on accept left ==> uint32_on accept right ==>
  computes image (\r. WADD (left r) (right r)) ==>
  (?(r:num -> num) (h:num -> num). accept r) /\
  complete 16 (\R W r h. accept r)
   (\r h answer after. left r + right r <= 18446744073709551615 /\
       answer = left r + right r /\ answer <= 18446744073709551615 /\ after = h) image
proof
  intro
  split { exists "r"; exists "\i. 0"; assumption }
  apply implements "accept" "(\r. WADD (left r) (right r))"
  { exists "r"; assumption }
  { assumption }
  intro
  have small_left "left r' < 4294967296"
  { unfold_at h2 [uint32_on_def]; apply h2; assumption }
  have small_right "right r' < 4294967296"
  { unfold_at h3 [uint32_on_def]; apply h3; assumption }
  have exact "WADD (left r') (right r') = left r' + right r'"
  { apply wadd_small { arith } { unfold [WORD_def]; arith } }
  conjs >> { simp | arith }
qed
