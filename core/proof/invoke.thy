define invoke_entry count keep room (r:num -> num) h b after resume (u:num -> num) m =
  u 30 = resume /\ u 31 = b /\
  (!i. i < 8 ==> u i = r i) /\
  (!i. i < count ==> load 8 m (b + 8 * i) = outgoing_word r i) /\
  ordinary b (8 * count) m /\ framed (byte_in b room) h m /\
  (if room = 0 then u = UPDATE r 30 after /\ resume = after /\ m = h
   else call_sent count keep room r h b after resume u m);

define invoke_route count keep room R W r b h z c nf vf site entry resume =
  ?u m. runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) /\
    invoke_entry count keep room r h b (site + 4) resume u m /\
    (!v y d a e. v 31 = b ==> v 30 = resume ==>
      ?w. call_done keep r (site + 4) v w /\
        runs R W (Mach v y d resume m a e) (Mach w y d (site + 4) m a e));

define invoke_prefix count keep room start site entry resume image =
  start + extent image = entry /\
  (!p h R W r b z c nf vf.
    aligned (p + start) ==> loaded image h (p + start) ==> p + entry < WORD ==>
    untouched W (p + start) (p + entry) ==> call_ready count room R W r b ==>
    invoke_route count keep room R W r b h z c nf vf (p + site) (p + entry) (p + resume));

define invoke_agree u m t s first second =
  first ==> ?v. observed t 16 u v m /\ v < WORD /\ (second ==> observed s 16 u v m);

define invoke_contract count keep room accepts_body effect =
  (!R W r b h after resume u m.
    call_ready count room R W r b ==> (!i. i < 8 ==> r i < WORD) ==>
    invoke_entry count keep room r h b after resume u m ==> accepts_body R W u m) /\
  (!R W u m t s. accepts_body R W u m ==>
    invoke_agree u m t s (effect u m t) (effect u m s));

define invoke_done count keep room effect R W r b h z c nf vf site entry resume =
  ?u m v y d a e w.
    invoke_entry count keep room r h b (site + 4) resume u m /\
    runs R W (Mach r z c site h nf vf) (Mach u z c entry m nf vf) /\
    runs R W (Mach u z c entry m nf vf) (Mach v y d resume m a e) /\
    effect u m (Mach v y d resume m a e) /\
    runs R W (Mach v y d resume m a e) (Mach w y d (site + 4) m a e) /\
    call_done keep r (site + 4) v w /\ framed W h m /\
    w 0 = v 0 /\ w 0 < WORD /\ (!t. effect u m t ==> observed t 16 u (w 0) m) /\
    runs R W (Mach r z c site h nf vf) (Mach w y d (site + 4) m a e);

define invoke_at count keep room start site entry resume finish effect image =
  start + extent image = finish /\
  (!p h R W r b z c nf vf.
    aligned (p + start) ==> loaded image h (p + start) ==> p + finish < WORD ==>
    untouched W (p + start) (p + finish) ==> call_ready count room R W r b ==>
    (!i. i < 8 ==> r i < WORD) ==>
    invoke_done count keep room effect R W r b h z c nf vf (p + site) (p + entry) (p + resume));

theorem invoke_empty: !b h. b < WORD ==> ordinary b 0 h
proof unfold [ordinary_def]; intro; split >> { arith | { intro; arith } } qed

theorem invoke_store: !n i b h v.
  n = i + 8 ==> b + n < WORD ==> ordinary b i h ==>
  ordinary b n (store 8 h (b + i) v)
proof
  intro; unfold_at h3 [ordinary_def]; unfold [ordinary_def]; split { assumption }; intro
  cases "i' < i"
  { have held "store 8 h (b + i) v (b + i') = h (b + i')" { apply store_outside; left; arith }
    rewrite [held]; apply h4; assumption }
  have loc "i' = i + DIFF i' i" { apply diff_spec; arith }
  have index "b + i' = b + i + DIFF i' i" { arith }
  have under "DIFF i' i < 8" { arith }
  use store_byte "DIFF i' i" "8" "h" "b + i" "v"
  rewrite [index, h7]; have pos "0 < 256" { arith }
  use div_mod "DIV v (octet_limit (DIFF i' i))" "256"; assumption
qed

theorem invoke_branch: !off R W r b h z c nf vf site entry.
  call_ready 0 0 R W r b ==> fetch h site = Ext (Bl off) ==>
  WADD site 4 = site + 4 ==> WADD site off = entry ==>
  invoke_route 0 F 0 R W r b h z c nf vf site entry (site + 4)
proof
  intro; unfold_at h1 [call_ready_def]
  have top "r 31 = b" { arith }
  unfold [invoke_route_def]; exists "UPDATE r 30 (site + 4)" "h"; split
  { apply runs_rule2; rewrite [dstep_def, h2, go_def, ago_def, h3, h4]; apply runs_rule1 }
  split
  { unfold [invoke_entry_def]; conjs
    { simp [put_apply] }
    { simp [put_apply, top] }
    { intro; have other "~(i = 30)" { arith }; simp [put_apply, other] }
    { intro; arith }
    { apply invoke_empty; arith }
    { apply frame_empty }
    { simp } }
  intro; exists "v"; split { simp [call_done_def, top] } { apply runs_rule1 }
qed

theorem invoke_sent: !count keep room r h b after resume u m.
  0 < room ==> call_sent count keep room r h b after resume u m ==> ordinary b (8 * count) m ==>
  invoke_entry count keep room r h b after resume u m
proof
  intro; have active "~(room = 0)" { arith }
  unfold [invoke_entry_def]; split
  { unfold_at h2 [call_sent_def]; assumption }
  have held "!j. ~(j = 15) ==> ~(j = 30) ==> ~(j = 31) ==> u j = r j"
  { unfold_at h2 [call_sent_def]; assumption }
  conjs >> { { intro; apply held >> arith } | { unfold_at h2 [call_sent_def]; assumption } | assumption | simp [active] }
qed

theorem invoke_close: !lo hi count keep room R W r b h z c nf vf site entry resume.
  untouched W lo hi ==> call_ready count room R W r b ==>
  returns (within lo hi (fetch h)) R W (Mach r z c site h nf vf)
    (\t. ?u m. t = Mach u z c entry m nf vf /\ call_sent count keep room r h b (site + 4) resume u m /\ ordinary b (8 * count) m) ==>
  (!u m v y d k a e. call_sent count keep room r h b (site + 4) resume u m ==>
    call_back room W b m v k ==>
    returns (within lo hi (fetch h)) R W (Mach v y d resume k a e)
      (\t. ?w. t = Mach w y d (site + 4) k a e /\ call_done keep r (site + 4) v w)) ==>
  0 < room ==> invoke_route count keep room R W r b h z c nf vf site entry resume
proof
  intro; unfold_at h3 [returns_def]; unfold_at h3 [h6]
  unfold [invoke_route_def]; exists "u" "m"; split
  { apply transfer_real "lo" "hi" "h" >> { assumption | { apply frame_empty } } }
  split { apply invoke_sent >> assumption }
  intro
  have back "call_back room W b m v m"
  { unfold [call_back_def]; split { assumption }; split { apply frame_empty } { simp } }
  use h4 "u" "m" "v" "y" "d" "m" "a" "e"
  unfold_at h11 [returns_def]; unfold_at h11 [h12]
  exists "w"; split { assumption }
  apply transfer_real "lo" "hi" "h" { assumption }
  { apply transfer_memory "count" "keep" "room" "R" "W" "r" "b" "site + 4" "resume" "h" "u" "m" "v" >> assumption }
  { assumption }
qed

theorem invoke_same: !u m t s v.
  v < WORD ==> invoke_agree u m t s (observed t 16 u v m) (observed s 16 u v m)
proof
  intro; unfold [invoke_agree_def]; intro; exists "v"; simp
qed

theorem invoke_lowered: !prior u m t v.
  (!i. 16 <= i ==> ~scratch i ==> prior i = u i) ==>
  observed t 16 prior v m ==> observed t 16 u v m
proof
  intro; use mach_cases "t"; unfold_at h2 [h3, observed_def]; rewrite [h3, observed_def]
  have same "prior 30 = u 30" { apply h1 { arith } { simp [scratch_def] } }
  conjs { arith } { assumption } { assumption }
  intro; use h1 "i"; use h6 "i"; arith
qed

theorem invoke_promises: !prior u m t s law.
  (!i. 16 <= i ==> ~scratch i ==> prior i = u i) ==>
  (!v k. law prior m v k ==> v < WORD /\ k = m /\
    (!w g. law prior m w g ==> w = v /\ g = m)) ==>
  invoke_agree u m t s (promises 16 law prior m t) (promises 16 law prior m s)
proof
  intro; unfold [invoke_agree_def]; intro; unfold_at h3 [promises_def]
  use h2 "v" "m'"; unfold_at h3 [h6]
  exists "v"; split { apply invoke_lowered "prior" >> assumption }; split { assumption }
  intro; unfold_at h8 [promises_def]; use h7 "v'" "m''"
  unfold_at h8 [h10, h11]; apply invoke_lowered "prior" >> assumption
qed

theorem invoke_arguments: !count keep room R W r b h after resume u m.
  8 * count <= room ==> call_ready count room R W r b ==> (!i. i < 8 ==> r i < WORD) ==>
  invoke_entry count keep room r h b after resume u m ==>
  (!i. i < 8 ==> u i < WORD) /\ MOD (u 31) 16 = 0 /\
  ordinary (u 31) (8 * count) m /\ permits R (u 31) (8 * count) /\
  (!i. i < count ==> load 8 m (u 31 + 8 * i) < WORD)
proof
  intro; unfold_at h2 [call_ready_def]; unfold_at h4 [invoke_entry_def]
  rewrite [h11]; conjs
  { intro; use h3 "i"; use h12 "i"; arith }
  { assumption } { assumption }
  { unfold_at h7 [permits_def]; unfold [permits_def]; intro; apply h7; arith }
  { intro; use h10 "i"; use h13 "i"; arith }
qed

theorem invoke_result: !count keep room accepts_body effect R W u m v y d pc k a e.
  invoke_contract count keep room accepts_body effect ==> accepts_body R W u m ==>
  effect u m (Mach v y d pc k a e) ==>
  pc = u 30 /\ k = m /\ v 31 = u 31 /\ v 30 = u 30 /\ v 0 < WORD /\
  (!s. effect u m s ==> observed s 16 u (v 0) m)
proof
  intro; unfold_at h1 [invoke_contract_def]
  have each "!s. ?x. observed (Mach v y d pc k a e) 16 u x m /\ x < WORD /\ (effect u m s ==> observed s 16 u x m)"
  { intro; use h4 "R" "W" "u" "m" "Mach v y d pc k a e" "s"
    unfold_at h5 [invoke_agree_def]; apply h5; assumption }
  use each "Mach v y d pc k a e"; unfold_at h5 [observed_def]
  conjs { assumption } { assumption }
  { apply h10 { arith } { simp [scratch_def] } }
  { apply h10 { arith } { simp [scratch_def] } }
  { arith }
  intro; use each "s"
  have answer "v 0 = x'" { unfold_at h12 [observed_def]; assumption }
  rewrite [answer]; apply h14; assumption
qed

theorem invoke_body: !code count keep room accepts_body effect R W u m entry resume z c nf vf.
  conforms accepts_body effect code ==> invoke_contract count keep room accepts_body effect ==>
  aligned entry ==> resume < entry ==> loaded code m entry ==> entry + extent code < WORD ==>
  untouched W entry (entry + extent code) ==> accepts_body R W u m ==> u 30 = resume ==>
  ?v y d a e. runs R W (Mach u z c entry m nf vf) (Mach v y d resume m a e) /\
    effect u m (Mach v y d resume m a e) /\ v 31 = u 31 /\ v 30 = resume /\
    v 0 < WORD /\ (!t. effect u m t ==> observed t 16 u (v 0) m)
proof
  intro; unfold_at h1 [conforms_def]
  have apart "u 30 < entry \/ entry + extent code <= u 30" { left; arith }
  use h1 "R" "W" "u" "z" "c" "entry" "m" "nf" "vf"
  use mach_cases "t"; unfold_at h11 [h13]; unfold_at h12 [h13]
  use invoke_result "count" "keep" "room" "accepts_body" "effect" "R" "W" "u" "m" "x0" "x1" "x2" "x3" "x4" "x5" "x6"
  unfold_at h11 [h14, h15, h9]; unfold_at h12 [h14, h15, h9]
  exists "x0" "x1" "x2" "x5" "x6"; conjs >> { assumption | arith }
qed

theorem invoke_run: !code accepts_body count keep room effect R W r b h z c nf vf site entry resume.
  conforms accepts_body effect code ==> invoke_contract count keep room accepts_body effect ==>
  aligned entry ==> resume < entry ==> loaded code h entry ==> entry + extent code < WORD ==>
  untouched W entry (entry + extent code) ==> call_ready count room R W r b ==>
  (!i. i < 8 ==> r i < WORD) ==>
  invoke_route count keep room R W r b h z c nf vf site entry resume ==>
  invoke_done count keep room effect R W r b h z c nf vf site entry resume
proof
  intro; unfold_at h10 [invoke_route_def]
  have proper "accepts_body R W u m"
  { unfold_at h2 [invoke_contract_def]; apply h2 "R" "W" "r" "b" "h" "site + 4" "resume" >> assumption }
  have held "framed W h m"
  { unfold_at h8 [call_ready_def]; unfold_at h11 [invoke_entry_def]; apply transfer_frame "W" "b" "room" >> assumption }
  have still "loaded code m entry" { apply transfer_image "code" "h" "m" "entry" "W" >> assumption }
  have link "u 30 = resume" { unfold_at h11 [invoke_entry_def]; assumption }
  have top "u 31 = b" { unfold_at h11 [invoke_entry_def]; assumption }
  use invoke_body "code" "count" "keep" "room" "accepts_body" "effect" "R" "W" "u" "m" "entry" "resume" "z" "c" "nf" "vf"
  unfold_at h15 [top]; use h12 "v" "y" "d" "a" "e"
  have answer "w 0 = v 0" { unfold_at h19 [call_done_def]; apply h23 >> arith }
  unfold [invoke_done_def]; exists "u" "m" "v" "y" "d" "a" "e" "w"
  rewrite [answer]; conjs >> { assumption | simp | {
    note first transfer_runs "R" "W" "Mach r z c site h nf vf" "Mach u z c entry m nf vf"
    note next transfer_runs "R" "W" "Mach u z c entry m nf vf" "Mach v y d resume m a e"
    apply first; apply next; assumption } }
qed

theorem invoke_site: !prefix code accepts_body shift count keep room start site entry resume finish effect image.
  image = join prefix code ==> entry = start + 4 * shift ==> resume < entry ==>
  entry + extent code = finish ==> invoke_prefix count keep room start site entry resume prefix ==>
  conforms accepts_body effect code ==> invoke_contract count keep room accepts_body effect ==>
  invoke_at count keep room start site entry resume finish effect image
proof
  intro; unfold_at h5 [invoke_prefix_def]; unfold [invoke_at_def]; split
  { rewrite [h1, grouped_size]; arith }
  intro; unfold_at h10 [h1]
  have whole "loaded prefix h (p + start) /\ loaded code h (p + entry)"
  { apply transfer_split { assumption } { assumption } }
  cases whole
  have aligned_body "aligned (p + entry)"
  { unfold_at h9 [aligned_def]; unfold [aligned_def]; exists "k + shift"; arith }
  have before "untouched W (p + start) (p + entry)"
  { unfold_at h12 [untouched_def]; unfold [untouched_def]; intro; apply h12 "q" >> { assumption | arith } }
  have beyond "untouched W (p + entry) (p + entry + extent code)"
  { unfold_at h12 [untouched_def]; unfold [untouched_def]; intro; apply h12 "q" >> { assumption | arith } }
  have bound "p + entry < WORD" { arith }
  use h8 "p" "h" "R" "W" "r" "b" "z" "c" "nf" "vf"
  apply invoke_run "code" "accepts_body" >> { assumption | arith }
qed
