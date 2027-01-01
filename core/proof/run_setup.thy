theorem setup_read: !m a b x.
  a = b ==> load 8 (store 8 m a (MOD x WORD)) b = MOD x WORD
proof
  intro; rewrite [h1]; apply packed_roundtrip; rewrite [octet_limit_word]
  have pos "0 < WORD" { simp [WORD_def] }
  use div_mod "x" "WORD"; assumption
qed

theorem setup_earlier: !m a b x v.
  b + 8 <= a \/ a + 8 <= b ==> load 8 m b = v ==> load 8 (store 8 m a x) b = v
proof
  intro; have prior "load 8 (store 8 m a x) b = load 8 m b" { apply packed_disjoint; assumption }
  rewrite [prior]; assumption
qed

theorem setup_start: !start stop lo n base limit_reg slots R W r z c h nf vf.
  setup_space W r lo n ==> ordinary (r 0) (r 1) h ==>
  stop < WORD ==> untouched W start stop ==>
  (setup_zone W start stop lo n ==> r 31 = lo + n ==>
    setup_path start stop lo n R W r z c start h h nf vf (setup_target r lo n base limit_reg slots)) ==>
  ?u m. confined start stop R W (Mach r z c start h nf vf) (Mach u z c stop m nf vf) /\
        setup_ready W r h lo n base limit_reg slots u m
proof
  intro; unfold_at h1 [setup_space_def]
  have zone "setup_zone W start stop lo n" { unfold [setup_zone_def]; conjs >> { assumption | arith } }
  have path "setup_path start stop lo n R W r z c start h h nf vf (setup_target r lo n base limit_reg slots)"
  { apply h5 >> assumption }
  unfold_at path [setup_path_def]
  have same "framed (byte_in lo n) h h" { simp [framed_def] }
  use h11
  have bytes "!j. j < r 1 ==> t (r 0 + j) = h (r 0 + j)" { apply setup_slice "lo" "n" >> assumption }
  exists "u" "t"; split { assumption }
  unfold [setup_ready_def]; conjs { assumption } { assumption }
  { have target "setup_target r lo n base limit_reg slots u t" { assumption }
    unfold_at target [setup_target_def]
    have ptr "u 0 = r 0" { assumption }; have len "u 1 = r 1" { assumption }
    rewrite [ptr, len]; unfold [ordinary_def]; split
    { apply span_end "r 0" "r 1" "h"; assumption }
    intro; note eq bytes "i"; rewrite [eq]; apply typed_at "r 0" "r 1" >> assumption }
  { assumption }
  { intro; apply run_reload "image" "h" "a" "W" { assumption } { assumption }
    apply setup_protected "W" "lo" "n" >> assumption }
qed

theorem setup_then: !start stop lo n base limit_reg slots R W r z c h nf vf post.
  (?u m. confined start stop R W (Mach r z c start h nf vf) (Mach u z c stop m nf vf) /\
         setup_ready W r h lo n base limit_reg slots u m) ==>
  (!u m. u 0 = r 0 ==> u 1 = r 1 ==> u 30 = r 30 ==> u 31 = lo ==>
    u base = u 0 ==> u limit_reg = u 1 ==> ordinary (u 0) (u 1) m ==>
    (!image a. loaded image h a ==> untouched W a (a + extent image) ==> loaded image m a) ==>
    post u m) ==>
  ?u m. confined start stop R W (Mach r z c start h nf vf) (Mach u z c stop m nf vf) /\
        setup_ready W r h lo n base limit_reg slots u m /\ post u m
proof
  intro; exists "u" "m"; split { assumption }; split { assumption }
  have ready_ "setup_ready W r h lo n base limit_reg slots u m" { assumption }
  unfold_at ready_ [setup_ready_def, setup_target_def]
  apply h3 >> { assumption | arith }
qed

theorem setup_apart: !image p lo n h m.
  loaded image h p ==> (lo + n <= p \/ p + extent image <= lo) ==>
  framed (byte_in lo n) h m ==> loaded image m p
proof
  intro; apply run_reload "image" "h" "p" "byte_in lo n" { assumption }
  { unfold [untouched_def, byte_in_def]; intro; cases h2 >> arith }
  { unfold_at h3 [framed_def]; assumption }
qed

theorem setup_install: !a x b y caller entry data.
  (x + extent a <= y \/ y + extent b <= x) ==>
  (x + extent a <= entry \/ entry + extent caller <= x) ==>
  (y + extent b <= entry \/ entry + extent caller <= y) ==>
  x + extent a <= data ==> y + extent b <= data ==> entry + extent caller <= data ==>
  ?h. loaded a h x /\ loaded b h y /\ loaded caller h entry /\ h data = 0
proof
  intro
  use setup_place "a" "x" "\i. 0"
  use setup_place "b" "y" "m"
  use setup_place "caller" "entry" "m'"
  exists "m''"; conjs
  { apply setup_apart "a" "x" "entry" "extent caller" "m'"
    { apply setup_apart "a" "x" "y" "extent b" "m"
      { assumption } { cases h1 { right; assumption } { left; assumption } } { assumption } }
    { cases h2 { right; assumption } { left; assumption } } { assumption } }
  { apply setup_apart "b" "y" "entry" "extent caller" "m'"
    { assumption } { cases h3 { right; assumption } { left; assumption } } { assumption } }
  { assumption }
  { have last "m'' data = m' data"
    { apply frame_at "byte_in entry (extent caller)" { assumption }
      unfold [byte_in_def]; intro; arith }
    have mid "m' data = m data"
    { apply frame_at "byte_in y (extent b)" { assumption }
      unfold [byte_in_def]; intro; arith }
    rewrite [last, mid]; apply frame_at "byte_in x (extent a)" "(\i. 0)"
    { assumption } { unfold [byte_in_def]; intro; arith } }
qed

theorem setup_witness: !p data lo a x b y caller entry span n admit.
  aligned p ==> p + span <= data ==> data + 1 <= lo ==> lo + n < WORD ==>
  MOD lo 16 = 0 ==> MOD (lo + n) 16 = 0 ==>
  x + extent a <= span ==> y + extent b <= span ==> entry + extent caller <= span ==>
  (x + extent a <= y \/ y + extent b <= x) ==>
  (x + extent a <= entry \/ entry + extent caller <= x) ==>
  (y + extent b <= entry \/ entry + extent caller <= y) ==>
  (!h. h data = 0 ==> admit (\i. T) (\i. data <= i)
    (\i. if i = 0 then data else if i = 1 then 1 else if i = 31 then lo + n else 0) h) ==>
  setup_possible a x b y caller entry span n admit
proof
  intro
  have memory_ "?h. loaded a h (p + x) /\ loaded b h (p + y) /\ loaded caller h (p + entry) /\ h data = 0"
  { apply setup_install
    { cases h10 { left; arith } { right; arith } }
    { cases h11 { left; arith } { right; arith } }
    { cases h12 { left; arith } { right; arith } }
    { arith } { arith } { arith } }
  cases memory_; unfold [setup_possible_def]
  exists "\i. T" "\i. data <= i" "\i. if i = 0 then data else if i = 1 then 1 else if i = 31 then lo + n else 0" "p" "h" "lo"
  conjs { assumption } { arith } { assumption } { assumption } { assumption }
  { unfold [untouched_def]; intro; arith }
  { unfold [untouched_def]; intro; arith }
  { unfold [untouched_def]; intro; arith }
  { unfold [setup_space_def]; conjs
    { simp } { simp } { simp } { assumption }
    { unfold [permits_def]; intro; arith }
    { unfold [separate_def]; right; right; right; simp } }
  { apply h13; assumption }
  { simp }
qed
