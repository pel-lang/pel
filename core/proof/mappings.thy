define responsive grant answer R W (r:num -> num) (h:num -> num) =
  ?(w:num -> num) (v:num) (e:num) (d:bool) (m:num -> num) (U:num -> bool) (V:num -> bool).
    grant R W r h w v e m U V /\ answer r v e w d;

define transacts p ring ask grant answer R W s P =
  ?(r:num -> num) z c (h:num -> num) nf vf.
    dstep s R W = Mach r z c p h nf vf /\ rings ring h p /\ ask R W r h /\
    responsive grant answer R W r h /\
    (!w v e y d m a b U V. grant R W r h w v e m U V ==> answer r v e w d ==>
      ?t. runs U V (Mach w y d (p + 4) m a b) t /\ P r h w d m v e U V t);

theorem transacts_follow: !Q p ring ask grant answer R W s P.
  transacts p ring ask grant answer R W s Q ==>
  (!r h w d m v e U V t. Q r h w d m v e U V t ==> visits ring ask grant answer U V t P) ==>
  visits ring ask grant answer R W s P
proof
  intro; unfold_at h1 [transacts_def]
  apply visits_step; rewrite [h1]
  apply visits_ring { assumption } { assumption }
  intro; use h6 "w" "v" "e" "y" "d" "m" "a" "b" "U" "V"
  apply visits_runs "t" { assumption }
  apply h2 "r" "h" "w" "d" "m" "v" "e" >> assumption
qed

define request_pages selector op flags (r:num -> num) =
  r selector = op /\ r 0 = 0 /\ 0 < r 1 /\ r 1 < 9223372036854775808 /\
  r 2 = 3 /\ r 3 = flags /\ r 4 = 18446744073709551615 /\ r 5 = 0;

define release_pages selector op owns R W (r:num -> num) =
  r selector = op /\ owns (r 0) (r 1) /\ 0 < r 1 /\ r 0 + r 1 < WORD /\
  permits R (r 0) (r 1) /\ permits W (r 0) (r 1);

define page_request selector create flags remove owns R W r (h:num -> num) =
  request_pages selector create flags r \/ release_pages selector remove owns R W r;

define page_change selector create base length R W (r:num -> num) h (w:num -> num) v e m U V =
  (~(e = 0) /\ U = R /\ V = W /\ m = h) \/
  (e = 0 /\ r selector = create /\ grant_region v (r 1) R W h m U V /\
     separate base length v (r 1) /\ (!x. byte_in v (r 1) x ==> m x = 0)) \/
  (e = 0 /\ ~(r selector = create) /\ v = 0 /\ revoke_region (r 0) (r 1) R W h m U V);

define linux_page_answer (r:num -> num) v e w d =
  linux_reply v e w d /\ (!i. ~(i = 0) ==> ~ghost i ==> w i = r i);

define macos_page_answer (r:num -> num) v e w d =
  macos_reply v e w d /\ (!i. ~(i = 0) ==> ~(i = 1) ==> ~(i = 18) ==> ~ghost i ==> w i = r i);

theorem linux_pages_responsive: !base length R W r h.
  responsive (page_change 8 222 base length) linux_page_answer R W r h
proof
  intro; unfold [responsive_def]
  exists "UPDATE r 0 18446744073709551604" "0" "12" "F" "h" "R" "W"
  split
  { unfold [page_change_def]; left; simp }
  { unfold [linux_page_answer_def]; split
    { unfold [linux_reply_def]; right; simp [WORD_def, UPDATE_def] }
    { intro; simp [UPDATE_def] } }
qed

theorem macos_pages_responsive: !base length R W r h.
  responsive (page_change 16 197 base length) macos_page_answer R W r h
proof
  intro; unfold [responsive_def]
  exists "UPDATE r 0 12" "0" "12" "T" "h" "R" "W"
  split
  { unfold [page_change_def]; left; simp }
  { unfold [macos_page_answer_def]; split
    { unfold [macos_reply_def]; right; simp [WORD_def, UPDATE_def] }
    { intro; simp [UPDATE_def] } }
qed

theorem release_protected: !p n R W h m U V base length.
  revoke_region p n R W h m U V ==> untouched W base (base + length) ==>
  untouched V base (base + length) /\ (!x. byte_in base length x ==> m x = h x)
proof
  intro; unfold_at h1 [revoke_region_def]; unfold_at h2 [untouched_def]
  split
  { rewrite [h7]; unfold [untouched_def, minus_def]; intro
    have off "~W q" { apply h2 >> assumption }; absurd }
  { intro; apply frame_at "byte_in p n" { assumption }
    unfold_at h9 [byte_in_def]; have off "~W x" { apply h2 >> assumption }
    intro; have on "W x" { apply permitted "W" "p" "n" >> assumption }; absurd }
qed

theorem page_change_protected: !selector create base length R W r h w v e m U V.
  page_change selector create base length R W r h w v e m U V ==>
  untouched W base (base + length) ==>
  untouched V base (base + length) /\ (!x. byte_in base length x ==> m x = h x)
proof
  intro; unfold_at h1 [page_change_def]
  cases h1
  { simp; assumption }
  { apply grant_region_protected "v" "r 1" "R" "W" "h" "m" "U" >> assumption }
  { apply release_protected "r 0" "r 1" "R" "W" "h" "m" "U" >> assumption }
qed

theorem fetch_kept: !base length m h q.
  (!x. byte_in base length x ==> m x = h x) ==>
  base <= q ==> q + 4 <= base + length ==> fetch m q = fetch h q
proof
  intro
  have e0 "m q = h q" { apply h1; unfold [byte_in_def]; split >> arith }
  have e1 "m (q + 1) = h (q + 1)" { apply h1; unfold [byte_in_def]; split >> arith }
  have e2 "m (q + 2) = h (q + 2)" { apply h1; unfold [byte_in_def]; split >> arith }
  have e3 "m (q + 3) = h (q + 3)" { apply h1; unfold [byte_in_def]; split >> arith }
  unfold [fetch_def]; rewrite [e0, e1, e2, e3]
qed

theorem transacts_issue: !selector op ring ask grant answer R W r z c p h nf vf P.
  fetch h p = Movz selector op ==> p + 4 < WORD ==> rings ring h (p + 4) ==>
  ask R W (UPDATE r selector op) h ==>
  responsive grant answer R W (UPDATE r selector op) h ==>
  (!w v e y d m a b U V. grant R W (UPDATE r selector op) h w v e m U V ==>
    answer (UPDATE r selector op) v e w d ==>
    ?t. runs U V (Mach w y d (p + 8) m a b) t /\ P (UPDATE r selector op) h w d m v e U V t) ==>
  transacts (p + 4) ring ask grant answer R W (Mach r z c p h nf vf) P
proof
  intro; unfold [transacts_def]
  exists "UPDATE r selector op" "z" "c" "h" "nf" "vf"
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have next "p + 4 + 4 = p + 8" { arith }
  conjs
  { rewrite [dstep_def, h1, go_def, pc] }
  { assumption }
  { assumption }
  { assumption }
  { rewrite [next]; assumption }
qed

define page_done grant answer R W (r0:num -> num) (h0:num -> num) post r h (w:num -> num) d (m:num -> num) (v:num) (e:num) U V t =
  r = r0 /\ h = h0 /\
  (?z c a b. grant R W r h w v e m U V /\ answer r v e w d /\
     t = Mach (UPDATE w 7 e) z c post m a b);

theorem page_fetch: !selector create base length R W r h w v e m U V q instruction.
  page_change selector create base length R W r h w v e m U V ==>
  untouched W base (base + length) ==>
  base <= q ==> q + 4 <= base + length ==> fetch h q = instruction ==>
  within base (base + length) (fetch m) q = instruction
proof
  intro; use page_change_protected "selector" "create" "base" "length" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"
  have fresh "fetch m q = fetch h q" { apply fetch_kept "base" "length" >> assumption }
  have at "base <= q /\ q + 4 <= base + length" { split >> assumption }
  unfold [within_def]; rewrite [at, cond_true, fresh, h5]; simp
qed

theorem page_done_runs: !d grant answer R W r h post w m z c a b v e U V.
  grant R W r h w v e m U V ==> answer r v e w d ==>
  page_done grant answer R W r h post r h w d m v e U V (Mach (UPDATE w 7 e) z c post m a b)
proof
  intro; unfold [page_done_def]; conjs
  { simp }
  { simp }
  { exists "z" "c" "a" "b"; conjs >> { assumption | simp } }
qed

theorem page_segment: !base length R W r z c p h nf vf P.
  untouched W base (base + length) ==>
  returns (within base (base + length) (fetch h)) R W (Mach r z c p h nf vf) P ==>
  ?t. runs R W (Mach r z c p h nf vf) t /\ P t
proof
  intro
  use from_returns "base" "base + length" "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "P"
  exists "t"; split >> assumption
qed

theorem linux_page_event: !base length owns op R W r z c p h nf vf.
  fetch h p = Movz 8 op ==> rings 0 h (p + 4) ==>
  fetch h (p + 8) = Ext (AddI 1 0 1 31 0 4095) ==>
  fetch h (p + 12) = Ext (Csel 1 1 1 7 31 0 3) ==>
  base <= p ==> p + 16 <= base + length ==> base + length < WORD ==>
  untouched W base (base + length) ==>
  page_request 8 222 34 215 owns R W (UPDATE r 8 op) h ==>
  transacts (p + 4) 0 (page_request 8 222 34 215 owns) (page_change 8 222 base length) linux_page_answer
    R W (Mach r z c p h nf vf)
    (page_done (page_change 8 222 base length) linux_page_answer R W (UPDATE r 8 op) h (p + 16))
proof
  intro
  apply transacts_issue "8" "op" { assumption } { arith } { assumption } { assumption } { apply linux_pages_responsive }
  intro
  use page_change_protected "8" "222" "base" "length" "R" "W" "UPDATE r 8 op" "h" "w" "v" "e" "m" "U" "V"
  apply page_segment "base" "length" { assumption }
  have first "within base (base + length) (fetch m) (p + 8) = Ext (AddI 1 0 1 31 0 4095)"
  { apply page_fetch "8" "222" "base" "length" "R" "W" "UPDATE r 8 op" "h" "w" "v" "e" "m" "U" "V" >> { assumption | arith } }
  have second "within base (base + length) (fetch m) (p + 12) = Ext (Csel 1 1 1 7 31 0 3)"
  { apply page_fetch "8" "222" "base" "length" "R" "W" "UPDATE r 8 op" "h" "w" "v" "e" "m" "U" "V" >> { assumption | arith } }
  have next "p + 8 + 4 = p + 12" { arith }
  have endpc "p + 8 + 8 = p + 16" { arith }
  have sent "linux_reply v e w d"
  { have received "linux_page_answer (UPDATE r 8 op) v e w d" { assumption }
    unfold_at received [linux_page_answer_def]; assumption }
  apply linux_reply_step "v" "e" { assumption } { rewrite [next]; assumption } { arith } { assumption }
  intro; apply leave; rewrite [endpc]
  apply page_done_runs >> assumption
qed

theorem macos_page_event: !base length owns op R W r z c p h nf vf.
  fetch h p = Movz 16 op ==> rings 16 h (p + 4) ==>
  fetch h (p + 8) = Ext (Csel 1 0 0 7 0 31 2) ==>
  base <= p ==> p + 12 <= base + length ==> base + length < WORD ==>
  untouched W base (base + length) ==>
  page_request 16 197 4098 73 owns R W (UPDATE r 16 op) h ==>
  transacts (p + 4) 16 (page_request 16 197 4098 73 owns) (page_change 16 197 base length) macos_page_answer
    R W (Mach r z c p h nf vf)
    (page_done (page_change 16 197 base length) macos_page_answer R W (UPDATE r 16 op) h (p + 12))
proof
  intro
  apply transacts_issue "16" "op" { assumption } { arith } { assumption } { assumption } { apply macos_pages_responsive }
  intro
  use page_change_protected "16" "197" "base" "length" "R" "W" "UPDATE r 16 op" "h" "w" "v" "e" "m" "U" "V"
  apply page_segment "base" "length" { assumption }
  have first "within base (base + length) (fetch m) (p + 8) = Ext (Csel 1 0 0 7 0 31 2)"
  { apply page_fetch "16" "197" "base" "length" "R" "W" "UPDATE r 16 op" "h" "w" "v" "e" "m" "U" "V" >> { assumption | arith } }
  have endpc "p + 8 + 4 = p + 12" { arith }
  have sent "macos_reply v e w d"
  { have received "macos_page_answer (UPDATE r 16 op) v e w d" { assumption }
    unfold_at received [macos_page_answer_def]; assumption }
  apply macos_reply_step "v" "e" { assumption } { arith } { assumption }
  intro; apply leave; rewrite [endpc]
  apply page_done_runs >> assumption
qed

define page_site span selector op ring ask change answer image =
  extent image = span /\
  (?(h:num -> num) (r:num -> num) R W owns. loaded image h 4 /\ untouched W 4 (4 + span) /\
     ask owns R W (UPDATE r selector op) h) /\
  (!base length owns R W r z c p h nf vf.
    aligned p ==> loaded image h p ==> base <= p ==> p + span <= base + length ==>
    base + length < WORD ==> untouched W base (base + length) ==>
    ask owns R W (UPDATE r selector op) h ==>
    transacts (p + 4) ring (ask owns) (change base length) answer R W (Mach r z c p h nf vf)
      (page_done (change base length) answer R W (UPDATE r selector op) h (p + span)));

define site_at k test image =
  ?piece. test piece /\ k + extent piece <= extent image /\
    (!h p. loaded image h p ==> loaded piece h (p + k));

define linux_acquire = page_site 16 8 222 0 (page_request 8 222 34 215) (page_change 8 222) linux_page_answer;
define linux_release = page_site 16 8 215 0 (page_request 8 222 34 215) (page_change 8 222) linux_page_answer;
define macos_acquire = page_site 12 16 197 16 (page_request 16 197 4098 73) (page_change 16 197) macos_page_answer;
define macos_release = page_site 12 16 73 16 (page_request 16 197 4098 73) (page_change 16 197) macos_page_answer;

theorem site_inside: !test prefix piece suffix k.
  extent prefix = k ==> test piece ==> site_at k test (join prefix (join piece suffix))
proof
  intro; unfold [site_at_def]; exists "piece"
  split { assumption }
  split
  { rewrite [grouped_size]; arith }
  { intro; use grouped_load "prefix" "join piece suffix" "h" "p"
    use grouped_load "piece" "suffix" "h" "p + extent prefix"
    unfold_at h6 [h1]; assumption }
qed

theorem packet_ring: !a b c d rest ring h p.
  loaded (Byte a (Byte b (Byte c (Byte d (Byte 1 (Byte ring (Byte 0 (Byte 212 rest)))))))) h p ==>
  rings ring h (p + 4)
proof
  intro; unfold_at h1 [loaded_def]
  have start "p + 4 = p + 1 + 1 + 1 + 1" { arith }
  have third "p + 4 + 2 = p + 4 + 1 + 1" { arith }
  have last "p + 4 + 3 = p + 4 + 1 + 1 + 1" { arith }
  unfold [rings_def]; rewrite [third, last]; rewrite [start]; conjs >> assumption
qed

theorem site_first: !piece test tail.
  test piece ==> site_at 0 test (join piece tail)
proof
  intro; unfold [site_at_def]; exists "piece"; split { assumption }
  split
  { rewrite [grouped_size]; arith }
  { intro; use grouped_load "piece" "tail" "h" "p"
    have same "p + 0 = p" { arith }; rewrite [same]; assumption }
qed

theorem site_next: !offset prefix piece k test.
  extent prefix + offset = k ==> site_at offset test piece ==>
  site_at k test (join prefix piece)
proof
  intro; unfold_at h2 [site_at_def]; unfold [site_at_def]; exists "piece'"
  split { assumption }
  split
  { rewrite [grouped_size]; arith }
  { intro; use grouped_load "prefix" "piece" "h" "p"
    have next "p + k = p + extent prefix + offset" { arith }
    rewrite [next]; apply h4; assumption }
qed
