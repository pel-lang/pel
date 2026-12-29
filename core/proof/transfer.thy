define outgoing_word (r:num -> num) i =
  if i < 4 then r (8 + i) else dget r (DIFF i 4);

define call_ready count room R W (r:num -> num) b =
  r 31 = b + room /\ b + room < WORD /\ MOD b 16 = 0 /\
  permits R b room /\ permits W b room /\ r 15 < WORD /\
  (!i. i < count ==> outgoing_word r i < WORD);

define call_sent count keep room (r:num -> num) h b after resume (u:num -> num) m =
  u 30 = resume /\ u 31 = b /\
  (!j. ~(j = 15) ==> ~(j = 30) ==> ~(j = 31) ==> u j = r j) /\
  (!i. i < count ==> load 8 m (b + 8 * i) = outgoing_word r i) /\
  load 8 m (b + 8 * count) = after /\
  (keep ==> load 8 m (b + (8 * count + 8)) = r 15) /\
  framed (byte_in b room) h m /\
  (count <= 4 ==> u 15 = r 15);

define call_back room W b (m:num -> num) (v:num -> num) k =
  v 31 = b /\ framed W m k /\
  (!x. byte_in b room x ==> k x = m x);

define call_clear mask b room = !x. byte_in b room x ==> ~mask x;

define call_done keep (r:num -> num) after (v:num -> num) (w:num -> num) =
  w 31 = r 31 /\ w 30 = after /\ w 15 = (if keep then r 15 else v 15) /\
  (!j. ~(j = 15) ==> ~(j = 30) ==> ~(j = 31) ==> w j = v j);

define call_route keep room R W r b h z c nf vf site entry resume u m =
  !v y d k a e. call_back room W b m v k ==>
    ?w. call_done keep r (site + 4) v w /\
      runs R W (Mach v y d resume k a e) (Mach w y d (site + 4) k a e) /\
      (runs R W (Mach u z c entry m nf vf) (Mach v y d resume k a e) ==>
       runs R W (Mach r z c site h nf vf) (Mach w y d (site + 4) k a e));

define call_ordinary keep room R W r b h z c nf vf site entry resume u m =
  !code input effect.
    conforms input effect code ==> aligned entry ==> resume < entry ==>
    loaded code h entry ==> entry + extent code < WORD ==>
    untouched W entry (entry + extent code) ==> input R W u m ==>
    (!v y d pc k a e. effect u m (Mach v y d pc k a e) ==>
      pc = resume /\ call_back room W b m v k) ==>
    ?v y d k a e w. effect u m (Mach v y d resume k a e) /\ framed W h k /\
      call_done keep r (site + 4) v w /\
      runs R W (Mach r z c site h nf vf) (Mach w y d (site + 4) k a e);

define call_process R W rule s (P:mach -> bool) =
  !X. (!s. P s ==> X s) ==> (!s t. runs R W s t ==> X t ==> X s) ==> rule X ==> X s;

define call_finished keep effect W r h site resume t =
  ?v y d k a e w. effect (Mach v y d resume k a e) /\ framed W h k /\
    call_done keep r (site + 4) v w /\ t = Mach w y d (site + 4) k a e;

define call_handled keep room R W r b h z c nf vf site entry resume u m =
  !rule effect.
    call_process R W rule (Mach u z c entry m nf vf) effect ==>
    (!v y d pc k a e. effect (Mach v y d pc k a e) ==>
      pc = resume /\ call_back room W b m v k) ==>
    call_process R W rule (Mach r z c site h nf vf) (call_finished keep effect W r h site resume);

define call_transfer count keep room R W r b h z c nf vf site entry resume =
  ?u m. runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) /\
    call_sent count keep room r h b (site + 4) resume u m /\
    call_route keep room R W r b h z c nf vf site entry resume u m /\
    (!code. loaded code h entry ==> untouched W entry (entry + extent code) ==> loaded code m entry) /\
    call_handled keep room R W r b h z c nf vf site entry resume u m /\
    call_ordinary keep room R W r b h z c nf vf site entry resume u m;

define transfer_at count keep room start site entry resume image =
  start + extent image = entry /\
  (!p h R W r b z c nf vf.
    aligned (p + start) ==> loaded image h (p + start) ==> p + entry < WORD ==>
    untouched W (p + start) (p + entry) ==> call_ready count room R W r b ==>
    call_transfer count keep room R W r b h z c nf vf (p + site) (p + entry) (p + resume));

theorem transfer_runs: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem transfer_call: !off next target f R W r z c p h nf vf P.
  f p = Ext (Bl off) ==> WADD p 4 = next ==> WADD p off = target ==>
  returns f R W (Mach (UPDATE r 30 next) z c target h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ext (Bl off)" { assumption }
  rewrite [go_def, ago_def, h2, h3]; assumption
qed

theorem transfer_lower: !n b next f R W (r:num -> num) z c p h nf vf P.
  f p = Subsp n ==> WADD p 4 = next ==> r 31 = b + n ==> b + n < WORD ==>
  returns f R W (Mach (UPDATE r 31 b) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Subsp n" { assumption }
  have low "WSUB (r 31) n = b"
  { have flat "WSUB (r 31) n = DIFF (r 31) n" { apply checked_sub >> arith }
    have full "r 31 = n + DIFF (r 31) n" { apply diff_spec; arith }
    arith }
  rewrite [go_def, h2, low]; assumption
qed

theorem transfer_raise: !n b next f R W (r:num -> num) z c p h nf vf P.
  f p = Addsp n ==> WADD p 4 = next ==> r 31 = b ==> b + n < WORD ==>
  returns f R W (Mach (UPDATE r 31 (b + n)) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Addsp n" { assumption }
  have high "WADD (r 31) n = b + n" { apply wadd_small >> arith }
  rewrite [go_def, h2, high]; assumption
qed

theorem transfer_push: !t i b n v next f R W (r:num -> num) z c p h nf vf P.
  f p = Strx t i ==> WADD p 4 = next ==> r 31 = b ==> r t = v ==>
  MOD b 16 = 0 ==> b + n < WORD ==> i + 8 <= n ==> permits W b n ==>
  returns f R W (Mach r z c next (store 8 h (b + i) v) nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Strx t i" { assumption }
  have open "!j. j < 8 ==> W (b + i + j)"
  { intro; have same "b + i + j = b + (i + j)" { arith }
    rewrite [same]; apply may_access "W" "b" "n" >> { assumption | arith } }
  have edge "b + i + 8 < WORD" { arith }
  have all "(MOD b 16 = 0 /\ b + i + 8 < WORD /\ (!j. j < 8 ==> W (b + i + j))) = T" { simp }
  rewrite [go_def, h3, h4, all, select_yes, h2]; assumption
qed

theorem transfer_pull: !t i b n v next f R W (r:num -> num) z c p h nf vf P.
  f p = Ldrx t i ==> WADD p 4 = next ==> r 31 = b ==> load 8 h (b + i) = v ==>
  MOD b 16 = 0 ==> b + n < WORD ==> i + 8 <= n ==> permits R b n ==>
  returns f R W (Mach (UPDATE r t v) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ldrx t i" { assumption }
  have open "!j. j < 8 ==> R (b + i + j)"
  { intro; have same "b + i + j = b + (i + j)" { arith }
    rewrite [same]; apply may_access "R" "b" "n" >> { assumption | arith } }
  have edge "b + i + 8 < WORD" { arith }
  have all "(MOD b 16 = 0 /\ b + i + 8 < WORD /\ (!j. j < 8 ==> R (b + i + j))) = T" { simp }
  rewrite [go_def, h3, all, select_yes, h2, h4]; assumption
qed

theorem transfer_return: !after f R W (r:num -> num) z c p h nf vf P.
  f p = Ret ==> r 30 = after ==> P (Mach r z c after h nf vf) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Ret" { assumption }
  rewrite [go_def, h2]; apply leave; assumption
qed

theorem transfer_spill: !i v next f R W (r:num -> num) z c p h nf vf P.
  f p = Vector (Vfmovx 15 i) ==> WADD p 4 = next ==> dget r i = v ==>
  returns f R W (Mach (UPDATE r 15 v) z c next h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "Vector (Vfmovx 15 i)" { assumption }
  rewrite [go_def, vgo_def, h2, h3]; assumption
qed

theorem transfer_store: !n b h m i v.
  framed (byte_in b n) h m ==> i + 8 <= n ==>
  framed (byte_in b n) h (store 8 m (b + i) v)
proof
  intro; unfold_at h1 [framed_def]
  unfold [framed_def]; intro
  have old "m x = h x" { apply h1; assumption }
  have outside "x < b + i \/ b + i + 8 <= x"
  { cases "x < b + i" { left; assumption }
    right; cases "x < b + i + 8"
    { have use "byte_in b n x" { unfold [byte_in_def]; split >> arith }
      absurd }
    { arith } }
  have same "store 8 m (b + i) v x = m x" { apply store_outside; assumption }
  rewrite [same, old]
qed

theorem transfer_kept: !count keep room W r b after resume h u m v k i value.
  call_sent count keep room r h b after resume u m ==>
  call_back room W b m v k ==>
  i + 8 <= room ==> load 8 m (b + i) = value ==> load 8 k (b + i) = value
proof
  intro; unfold_at h2 [call_back_def]
  have same "load 8 k (b + i) = load 8 m (b + i)"
  { apply load_match; intro; apply h6; unfold [byte_in_def]; split >> arith }
  rewrite [same]; assumption
qed

theorem transfer_frame: !W b room h m.
  permits W b room ==> framed (byte_in b room) h m ==> framed W h m
proof
  intro; unfold_at h2 [framed_def]; unfold [framed_def]; intro
  apply h2; intro; unfold_at h4 [byte_in_def]
  have offset "x = b + DIFF x b" { apply diff_spec; arith }
  have allowed "W (b + DIFF x b)" { apply may_access "W" "b" "room" >> { assumption | arith } }
  have back "b + DIFF x b = x" { arith }
  unfold_at allowed [back]; absurd
qed

theorem transfer_memory: !count keep room R W r b after resume h u m v k.
  call_ready count room R W r b ==>
  call_sent count keep room r h b after resume u m ==>
  call_back room W b m v k ==>
  framed W h k
proof
  intro; unfold_at h1 [call_ready_def]
  unfold_at h2 [call_sent_def]
  unfold_at h3 [call_back_def]
  have prior "framed W h m" { apply transfer_frame "W" "b" "room" >> assumption }
  unfold [framed_def]; intro
  have a "k x = m x" { unfold_at h17 [framed_def]; apply h17; assumption }
  rewrite [a]; unfold_at prior [framed_def]; apply h20; assumption
qed

theorem transfer_image: !code h m entry W.
  loaded code h entry ==> untouched W entry (entry + extent code) ==> framed W h m ==>
  loaded code m entry
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  intro; unfold_at h2 [loaded_def]; unfold_at h3 [untouched_def, extent_def]
  unfold [loaded_def]; split
  { have free "~W entry" { apply h3 >> arith }
    have same "m entry = h entry" { unfold_at h4 [framed_def]; apply h4; assumption }
    rewrite [same]; assumption }
  apply h1 "h" "m" "entry + 1" "W"
  { assumption }
  { unfold [untouched_def]; intro; apply h3 "q" >> { arith | assumption } }
  { assumption }
qed

theorem transfer_handle: !count keep room R W r b h z c nf vf site entry resume u m.
  call_ready count room R W r b ==>
  runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) ==>
  call_sent count keep room r h b (site + 4) resume u m ==>
  call_route keep room R W r b h z c nf vf site entry resume u m ==>
  call_handled keep room R W r b h z c nf vf site entry resume u m
proof
  intro; unfold [call_handled_def]; intro
  unfold [call_process_def]; intro
  apply h8 "Mach r z c site h nf vf" "Mach u z c entry m nf vf" { assumption }
  unfold_at h5 [call_process_def]; apply h5 "X"
  { intro; use mach_cases "s"; unfold_at h10 [h11]; rewrite [h11]
    note reply h6 "x0" "x1" "x2" "x3" "x4" "x5" "x6"
    cases reply; unfold_at h10 [h12]; rewrite [h12]
    unfold_at h4 [call_route_def]
    note returned h4 "x0" "x1" "x2" "x4" "x5" "x6"
    cases returned
    apply h8 "Mach x0 x1 x2 resume x4 x5 x6" "Mach w x1 x2 (site + 4) x4 x5 x6" { assumption }
    apply h7; unfold [call_finished_def]
    exists "x0" "x1" "x2" "x4" "x5" "x6" "w"
    split { assumption }
    split { apply transfer_memory "count" "keep" "room" "R" "W" "r" "b" "site + 4" "resume" "h" "u" "m" "x0" >> assumption }
    split { assumption } { simp } }
  { assumption } { assumption }
qed

define transfer_rule ring ask respond answer R W X =
  !(r:num -> num) z c p (h:num -> num) nf vf. rings ring h p ==> ask R W r h ==>
    (!w v e y d m a b. respond R W r h w v e m ==> (!q. ~W q ==> m q = h q) ==> answer r v e w d ==>
      X (Mach w y d (p + 4) m a b)) ==>
    X (Mach r z c p h nf vf);

theorem transfer_obeys: !ring ask respond answer R W s P.
  obeys ring ask respond answer R W s P =
  call_process R W (transfer_rule ring ask respond answer R W) s P
proof
  intro; rewrite [obeys_def, call_process_def, transfer_rule_def]
qed

theorem transfer_system: !count keep room R W r b h z c nf vf site entry resume u m ring ask respond answer input effect code.
  call_sent count keep room r h b (site + 4) resume u m ==>
  call_handled keep room R W r b h z c nf vf site entry resume u m ==>
  conforms_io ring ask respond answer input effect code ==> aligned entry ==> resume < entry ==>
  loaded code m entry ==> entry + extent code < WORD ==>
  untouched W entry (entry + extent code) ==> input R W u m ==>
  (!v y d pc k a e. effect u m (Mach v y d pc k a e) ==>
    pc = resume /\ call_back room W b m v k) ==>
  obeys ring ask respond answer R W (Mach r z c site h nf vf)
    (call_finished keep (effect u m) W r h site resume)
proof
  intro; unfold_at h2 [call_handled_def]; rewrite [transfer_obeys]
  have entered "obeys ring ask respond answer R W (Mach u z c entry m nf vf) (effect u m)"
  { unfold_at h1 [call_sent_def]; unfold_at h3 [conforms_io_def]
    apply h3 >> { assumption | arith | { left; arith } } }
  unfold_at entered [transfer_obeys]
  apply h2 >> assumption
qed

theorem transfer_compose: !count keep room R W r b h z c nf vf site entry resume u m.
  call_ready count room R W r b ==>
  runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) ==>
  call_sent count keep room r h b (site + 4) resume u m ==>
  call_route keep room R W r b h z c nf vf site entry resume u m ==>
  call_transfer count keep room R W r b h z c nf vf site entry resume
proof
  intro
  have safe "framed W h m"
  { unfold_at h1 [call_ready_def]; unfold_at h3 [call_sent_def]
    apply transfer_frame "W" "b" "room" >> assumption }
  have loaded_now "!code. loaded code h entry ==> untouched W entry (entry + extent code) ==> loaded code m entry"
  { intro; apply transfer_image "code" "h" "m" "entry" "W" >> assumption }
  unfold [call_transfer_def]; exists "u" "m"
  split { assumption }; split { assumption }; split { assumption }; split { assumption }
  split { apply transfer_handle "count" >> assumption }
  unfold [call_ordinary_def]; intro
  have link "u 30 = resume" { unfold_at h3 [call_sent_def]; assumption }
  unfold_at h5 [conforms_def]
  obtain "?t. reaches (within entry (entry + extent code) (fetch m)) R W (Mach u z c entry m nf vf) t /\ runs R W (Mach u z c entry m nf vf) t /\ effect u m t"
  { apply h5 >> { assumption | { apply loaded_now >> assumption } | { left; arith } } }
  use mach_cases "t"
  unfold_at h14 [h16]; unfold_at h15 [h16]
  note reply h12 "x0" "x1" "x2" "x3" "x4" "x5" "x6"
  cases reply
  unfold_at h14 [h17]; unfold_at h15 [h17]
  unfold_at h4 [call_route_def]
  note returned h4 "x0" "x1" "x2" "x4" "x5" "x6"
  cases returned
  exists "x0" "x1" "x2" "x4" "x5" "x6" "w"
  split { assumption }
  split { apply transfer_memory "count" "keep" "room" "R" "W" "r" "b" "site + 4" "resume" "h" "u" "m" "x0" >> assumption }
  split { assumption }; apply h21; assumption
qed

theorem transfer_real: !lo hi h R W r z c p g nf vf t.
  untouched W lo hi ==> framed W h g ==>
  reaches (within lo hi (fetch h)) R W (Mach r z c p g nf vf) t ==>
  runs R W (Mach r z c p g nf vf) t
proof
  intro; unfold_at h2 [framed_def]
  note dyn reaches_runs "within lo hi (fetch h)" "R" "W" "Mach r z c p g nf vf" "t"
  apply dyn "h"
  { intro; rewrite [memory_def]; apply h2; assumption }
  { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption }
qed

theorem transfer_close: !lo hi count keep room R W r b h z c nf vf site entry resume.
  untouched W lo hi ==> call_ready count room R W r b ==>
  returns (within lo hi (fetch h)) R W (Mach r z c site h nf vf)
    (\t. ?u m. t = Mach u z c entry m nf vf /\ call_sent count keep room r h b (site + 4) resume u m) ==>
  (!u m v y d k a e. call_sent count keep room r h b (site + 4) resume u m ==>
    call_back room W b m v k ==>
    returns (within lo hi (fetch h)) R W (Mach v y d resume k a e)
      (\t. ?w. t = Mach w y d (site + 4) k a e /\ call_done keep r (site + 4) v w)) ==>
  call_transfer count keep room R W r b h z c nf vf site entry resume
proof
  intro; unfold_at h3 [returns_def]
  have initial "reaches (within lo hi (fetch h)) R W (Mach r z c site h nf vf) t" { assumption }
  have same "t = Mach u z c entry m nf vf" { assumption }
  unfold_at initial [same]
  have start "runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf)"
  { apply transfer_real "lo" "hi" "h" >> { assumption | { apply frame_empty } } }
  apply transfer_compose "count" "keep" "room" "R" "W" "r" "b" "h" "z" "c" "nf" "vf" "site" "entry" "resume" "u" "m"
    { assumption } { assumption } { assumption }
  unfold [call_route_def]; intro
  have back "returns (within lo hi (fetch h)) R W (Mach v y d resume k a e) (\t. ?w. t = Mach w y d (site + 4) k a e /\ call_done keep r (site + 4) v w)"
  { apply h4 "u" "m" >> assumption }
  unfold_at back [returns_def]
  have last "runs R W (Mach v y d resume k a e) (Mach w y d (site + 4) k a e)"
  { apply transfer_real "lo" "hi" "h" { assumption }
    { apply transfer_memory "count" "keep" "room" "R" "W" "r" "b" "site + 4" "resume" "h" "u" "m" "v" >> assumption }
    unfold_at h9 [h10]; assumption }
  exists "w"; split { assumption }; split { assumption }; intro
  note ran transfer_runs "R" "W" "Mach r z c site h nf vf" "Mach u z c entry m nf vf"
  note continued transfer_runs "R" "W" "Mach u z c entry m nf vf" "Mach v y d resume k a e"
  apply ran; apply continued; assumption
qed

theorem transfer_saved: !count keep room W r b after resume h u m v k.
  call_sent count keep room r h b after resume u m ==>
  call_back room W b m v k ==>
  8 * count + 8 <= room ==> (keep ==> 8 * count + 16 <= room) ==>
  load 8 k (b + 8 * count) = after /\
  (keep ==> load 8 k (b + (8 * count + 8)) = r 15)
proof
  intro; split
  { apply transfer_kept "count" "keep" "room" "W" "r" "b" "after" "resume" "h" "u" "m" "v" >> { assumption | { unfold_at h1 [call_sent_def]; assumption } } }
  intro
  apply transfer_kept "count" "keep" "room" "W" "r" "b" "after" "resume" "h" "u" "m" "v"
    { assumption } { assumption } { have size "8 * count + 16 <= room" { apply h4; assumption }; arith }
    { unfold_at h1 [call_sent_def]; apply h10; assumption }
qed

theorem transfer_cut: !f lo hi p i.
  f p = i ==> lo <= p ==> p + 4 <= hi ==> within lo hi f p = i
proof
  intro; unfold [within_def]; simp
qed

theorem transfer_older: !i j b old h value.
  (i + 8 <= j \/ j + 8 <= i) ==> load 8 h (b + j) = value ==>
  load 8 (store 8 h (b + i) old) (b + j) = value
proof
  intro; have same "load 8 (store 8 h (b + i) old) (b + j) = load 8 h (b + j)"
  { apply cell_stays "h" "store 8 h (b + i) old" "b + i"
    { intro; apply store_outside; assumption }
    { cases h1 { right; arith } { left; arith } } }
  rewrite [same]; assumption
qed

theorem transfer_split: !first rest h p at next.
  loaded (join first rest) h (p + at) ==> at + extent first = next ==>
  loaded first h (p + at) /\ loaded rest h (p + next)
proof
  intro; note parts grouped_load "first" "rest" "h" "p + at"; cases parts
  split { assumption }
  have same "p + next = p + at + extent first" { arith }
  rewrite [same]; assumption
qed

theorem transfer_permitted: !W b n.
  permits W b n ==> !x. byte_in b n x ==> W x
proof
  intro; unfold_at h2 [byte_in_def]
  have delta "x = b + DIFF x b" { apply diff_spec; arith }
  have allowed "W (b + DIFF x b)" { apply may_access "W" "b" "n" >> { assumption | arith } }
  have same "b + DIFF x b = x" { arith }
  unfold_at allowed [same]; assumption
qed

theorem transfer_union: !A B W.
  (!x. A x ==> W x) ==> (!x. B x ==> W x) ==> !x. A x \/ B x ==> W x
proof
  intro; cases h3 { apply h1; assumption } { apply h2; assumption }
qed

theorem transfer_region: !mask W b room m k v.
  v 31 = b ==> call_clear mask b room ==>
  (!x. mask x ==> W x) ==> framed mask m k ==>
  call_back room W b m v k
proof
  intro; unfold_at h2 [call_clear_def]; unfold_at h4 [framed_def]
  unfold [call_back_def]; split { assumption }; split
  { unfold [framed_def]; intro; apply h4; intro
    have in_bounds "W x" { apply h3; assumption }; absurd }
  { intro; apply h4; apply h2; assumption }
qed

theorem transfer_scratch: !n b room W v g m k.
  n <= b ==> permits W (DIFF b n) n ==> call_back room W b m v g ==>
  (!x. ~byte_in (DIFF b n) n x ==> k x = g x) ==> call_back room W b m v k
proof
  intro; unfold_at h3 [call_back_def]; unfold [call_back_def]
  split { assumption }; split
  { unfold [framed_def]; intro
    have outside "~byte_in (DIFF b n) n x"
    { intro; have allowed "W x" { apply transfer_permitted "W" "DIFF b n" "n" >> assumption }; absurd }
    have eq "k x = g x" { apply h4; assumption }
    rewrite [eq]; unfold_at h5 [framed_def]; apply h5; assumption }
  intro
  have outside "~byte_in (DIFF b n) n x"
  { have span "b = n + DIFF b n" { apply diff_spec; assumption }
    intro; unfold_at h7 [byte_in_def]; unfold_at h8 [byte_in_def]; arith }
  have eq "k x = g x" { apply h4; assumption }
  rewrite [eq]; apply h6; assumption
qed
