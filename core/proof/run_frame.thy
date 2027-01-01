theorem run_reload: !image h p W m.
  loaded image h p ==> untouched W p (p + extent image) ==>
  (!q. ~W q ==> m q = h q) ==> loaded image m p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  intro; unfold_at h2 [loaded_def]; unfold_at h3 [untouched_def, extent_def]
  unfold [loaded_def]; split
  { have same "m p = h p" { apply h4; apply h3 >> arith }
    rewrite [same]; assumption }
  apply h1 "h" "p + 1" "W" "m"
    { assumption }
    { unfold [untouched_def]; intro; apply h3 "q" >> { arith | assumption } }
    { assumption }
qed

define setup_zone W start stop lo n =
  stop < WORD /\ untouched W start stop /\
  lo + n < WORD /\ MOD lo 16 = 0 /\ permits W lo n;

define setup_path start stop lo n R W v z c p h m nf vf post =
  framed (byte_in lo n) h m ==>
  ?u t. confined start stop R W (Mach v z c p m nf vf) (Mach u z c stop t nf vf) /\
        framed (byte_in lo n) h t /\ post u t;

theorem setup_protected: !W lo n h m.
  permits W lo n ==> framed (byte_in lo n) h m ==> !q. ~W q ==> m q = h q
proof
  intro; apply frame_at "byte_in lo n" { assumption }
  intro; have yes "W q" { apply permitted "W" "lo" "n" >> assumption }; absurd
qed

theorem setup_fetch: !W start stop h m p.
  untouched W start stop ==> (!q. ~W q ==> m q = h q) ==>
  start <= p ==> p + 4 <= stop ==> fetch m p = fetch h p
proof
  intro; unfold_at h1 [untouched_def]
  have a "m p = h p" { apply h2; apply h1 >> arith }
  have b "m (p + 1) = h (p + 1)" { apply h2; apply h1 >> arith }
  have d "m (p + 2) = h (p + 2)" { apply h2; apply h1 >> arith }
  have e "m (p + 3) = h (p + 3)" { apply h2; apply h1 >> arith }
  rewrite [fetch_def, a, b, d, e]
qed

theorem setup_step: !ins u t q start stop lo n R W v z c p h m nf vf post.
  setup_zone W start stop lo n ==> fetch h p = ins ==>
  start <= p ==> p + 4 = q ==> q <= stop ==>
  go ins R W v z c p m nf vf = Mach u z c (WADD p 4) t nf vf ==>
  framed (byte_in lo n) m t ==>
  setup_path start stop lo n R W u z c q h t nf vf post ==>
  setup_path start stop lo n R W v z c p h m nf vf post
proof
  intro; unfold [setup_path_def]; intro; unfold_at h1 [setup_zone_def]
  have current "fetch m p = fetch h p"
  { apply setup_fetch "W" "start" "stop" { assumption }
    { apply setup_protected "W" "lo" "n" >> assumption } { assumption } { arith } }
  have pc "WADD p 4 = q" { apply wadd_small >> arith }
  have new "framed (byte_in lo n) h t"
  { unfold [framed_def]; intro
    have next "t x = m x" { apply frame_at "byte_in lo n" >> assumption }
    rewrite [next]; apply frame_at "byte_in lo n" >> assumption }
  unfold_at h8 [setup_path_def]
  use h8
  exists "u'" "t'"; conjs
  { apply confined_rule2 { unfold [place_of_def]; assumption } { unfold [place_of_def]; arith }
    rewrite [dstep_def, current, h2, h6, pc]; assumption }
  { assumption } { assumption }
qed

theorem setup_end: !start stop lo n R W v z c h m nf vf post.
  post v m ==> setup_path start stop lo n R W v z c stop h m nf vf post
proof
  intro; unfold [setup_path_def]; intro; exists "v" "m"
  conjs { apply confined_rule1 } { assumption } { assumption }
qed

theorem setup_sub: !q start stop lo n R W v z c p h m nf vf post.
  setup_zone W start stop lo n ==> fetch h p = Subsp n ==>
  start <= p ==> p + 4 = q ==> q <= stop ==> v 31 = lo + n ==>
  setup_path start stop lo n R W (UPDATE v 31 lo) z c q h m nf vf post ==>
  setup_path start stop lo n R W v z c p h m nf vf post
proof
  intro; apply setup_step "Subsp n" "UPDATE v 31 lo" "m" "q"
    { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold_at h1 [setup_zone_def]
    have down "WSUB (v 31) n = DIFF (v 31) n" { apply checked_sub >> arith }
    have base "DIFF (v 31) n = lo" { diffs; arith }
    rewrite [go_def, down, base] }
  { simp [framed_def] } { assumption }
qed

theorem setup_mov: !d s x q start stop lo n R W v z c p h m nf vf post.
  setup_zone W start stop lo n ==> fetch h p = Mov d s ==>
  start <= p ==> p + 4 = q ==> q <= stop ==> v s = x ==>
  setup_path start stop lo n R W (UPDATE v d x) z c q h m nf vf post ==>
  setup_path start stop lo n R W v z c p h m nf vf post
proof
  intro; apply setup_step "Mov d s" "UPDATE v d x" "m" "q"
    >> { assumption | { rewrite [go_def, h6] } | { simp [framed_def] } }
qed

theorem setup_address: !d source_reg off at q start stop lo n R W v z c p h m nf vf post.
  setup_zone W start stop lo n ==> fetch h p = (if source_reg = 31 then Spadd d off else Addi d source_reg off) ==>
  start <= p ==> p + 4 = q ==> q <= stop ==> v source_reg + off = lo + at ==> at <= n ==>
  setup_path start stop lo n R W (UPDATE v d (lo + at)) z c q h m nf vf post ==>
  setup_path start stop lo n R W v z c p h m nf vf post
proof
  intro; apply setup_step "if source_reg = 31 then Spadd d off else Addi d source_reg off" "UPDATE v d (lo + at)" "m" "q"
    { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold_at h1 [setup_zone_def]
    have addr "WADD (v source_reg) off = lo + at" { apply wadd_small >> arith }
    cases "source_reg = 31" { unfold_at addr [h13]; simp [go_def] } { simp [go_def, addr] } }
  { simp [framed_def] } { assumption }
qed

theorem setup_spill_pair: !a b source_reg off at x y q start stop lo n R W v z c p h m nf vf post.
  setup_zone W start stop lo n ==> fetch h p = Ext (Ldp 2 0 a b source_reg 0 off) ==>
  start <= p ==> p + 4 = q ==> q <= stop ==> v 31 = lo ==>
  v source_reg + off = lo + at ==> at + 16 <= n ==>
  (if a = 31 then 0 else v a) = x ==> (if b = 31 then 0 else v b) = y ==>
  setup_path start stop lo n R W v z c q h
    (store 8 (store 8 m (lo + at) (MOD x WORD)) (lo + at + 8) (MOD y WORD)) nf vf post ==>
  setup_path start stop lo n R W v z c p h m nf vf post
proof
  intro
  apply setup_step "Ext (Ldp 2 0 a b source_reg 0 off)" "v" "store 8 (store 8 m (lo + at) (MOD x WORD)) (lo + at + 8) (MOD y WORD)" "q"
    { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold_at h1 [setup_zone_def]
    have addr "WADD (v source_reg) off = lo + at" { apply wadd_small >> arith }
    have ok "aok W v source_reg (lo + at) 16 = T"
    { rewrite [aok_def, h6]; simp; split { arith }
      intro; apply permitted "W" "lo" "n" { assumption } { unfold [byte_in_def]; split >> arith } }
    have width "2 * 8 = 16" { arith }
    have left_ "aget 1 v a = MOD x WORD" { rewrite [aget_def, h9]; simp [alim_def] }
    have right_ "aget 1 v b = MOD y WORD" { rewrite [aget_def, h10]; simp [alim_def] }
    rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def]; simp [width, addr, ok, left_, right_] }
  { apply frame_packed { intro; unfold [byte_in_def]; split >> arith }
    apply frame_packed { intro; unfold [byte_in_def]; split >> arith }
    simp [framed_def] }
  { assumption }
qed

theorem setup_slice: !lo n p k h m.
  separate lo n p k ==> framed (byte_in lo n) h m ==>
  !j. j < k ==> m (p + j) = h (p + j)
proof
  intro; apply frame_at "byte_in lo n" { assumption }
  unfold [byte_in_def]; intro; unfold_at h1 [separate_def]; cases h1 >> arith
qed

theorem setup_place: !image p h.
  ?m. loaded image m p /\ framed (byte_in p (extent image)) h m
proof
  apply bytes_induct
  { intro; exists "h"; simp [loaded_def, framed_def] }
  intro
  use h1 "p + 1" "UPDATE h p x0"
  exists "m"; split
  { unfold [loaded_def]; split
    { have head "m p = UPDATE h p x0 p"
      { apply frame_at "byte_in (p + 1) (extent x1)" { assumption }
        unfold [byte_in_def]; intro; arith }
      simp [head, UPDATE_def] }
    { assumption } }
  unfold [framed_def, extent_def]; intro
  have tail "m x = UPDATE h p x0 x"
  { apply frame_at "byte_in (p + 1) (extent x1)" { assumption }
    unfold [byte_in_def]; intro
    have inside "byte_in p (extent x1 + 1) x" { unfold [byte_in_def]; split >> arith }; absurd }
  have other "~(x = p)"
  { intro; have inside "byte_in p (extent x1 + 1) x" { unfold [byte_in_def]; split >> arith }; absurd }
  simp [tail, UPDATE_def, other]
qed
