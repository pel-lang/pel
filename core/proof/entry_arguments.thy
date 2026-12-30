define argv_process pay (visible:(num -> num) -> (num -> num) -> journal -> (num -> num) -> (num -> num) -> bool) start n tail =
  !R W (r:num -> num) z c (h:num -> num) nf vf k b l.
    argument_stack R h (r 31) n k b l ==>
    loaded start h 4198400 ==> rings 0 h 4198420 ==>
    loaded (join argv_decoder tail) h 4198424 ==>
    4198424 + extent (join argv_decoder tail) <= 268435456 ==>
    untouched W 4198400 (4198424 + extent (join argv_decoder tail)) ==>
    permits R 268435456 n ==> permits W 268435456 n ==>
    (!i. i < n ==> h (268435456 + i) = 0) ==>
    ?u. arguments_at u (r 31) k b /\
      runs R W (Mach r z c 4198400 h nf vf) (Mach u z c (4198424 + extent argv_decoder) h nf vf) /\
      admitted R W u h /\
      records pay (visible u h) 0 legal reply linux_answer R W NoEvents (Mach r z c 4198400 h nf vf)
        (departing u h);

theorem argv_link: !h. loaded prologue h 4198400 ==>
  fetch h 4198400 = Branch 12 /\ fetch h 4198412 = Ext (Bl 12) /\ fetch h 4198416 = Movz 8 94
proof
  intro
  have first "aligned 4198400" { unfold [aligned_def]; exists "1049600"; simp }
  have call "aligned 4198412" { unfold [aligned_def]; exists "1049603"; simp }
  have exit "aligned 4198416" { unfold [aligned_def]; exists "1049604"; simp }
  simp_at h1 [loaded_def,prologue_def]
  conjs >> { simp [fetch_def]; compute [understood_def,names18_def,names18_in_def,names18_at_def,decode_def,reg_def,sext_def,word_def] }
qed

theorem argv_code: !h. loaded argv_decoder h 4198424 ==>
  argv_path h /\ @rooms
proof
  intro
  have aligned_start "aligned 4198424" { unfold [aligned_def]; exists "1049606"; simp }
  have words "!m p. aligned p /\ loaded argv_decoder m p ==> installed @list (fetch m) p"
  { unfold [argv_decoder_def]
    repeat { apply load_word { compute [understood_def,names18_def,names18_in_def,names18_at_def,decode_def,reg_def,sext_def,word_def] } }
    intro; apply load_nil >> assumption }
  have steps "installed @list (fetch h) 4198424" { apply words >> assumption }
  unfold_at steps [installed_def]
  unfold [argv_path_def,argv_loop_def]; conjs >> assumption
qed

theorem argv_rooms: !R W r z c h nf vf sp k b.
  loaded argv_decoder h 4198424 ==> argv_pair r sp k b ==>
  ?u. runs R W (Mach r z c 4198472 h nf vf) (Mach u z c 4198512 h nf vf) /\ arguments_at u sp k b
proof
  intro; note code argv_code "h"; cases code
  exists "@registers"
  split
  { @materialize
    apply runs_rule1 }
  { unfold_at h2 [argv_pair_def]; simp [arguments_at_def,argv_pair_def,UPDATE_def] }
qed

theorem argv_startup: !R W (r:num -> num) z c h nf vf n k b l.
  argument_stack R h (r 31) n k b l ==> loaded prologue h 4198400 ==> loaded argv_decoder h 4198424 ==>
  ?u. arguments_at u (r 31) k b /\
      runs R W (Mach r z c 4198400 h nf vf) (Mach u z c 4198512 h nf vf)
proof
  intro
  note hdr argv_link "h"; cases hdr
  note code argv_code "h"; cases code
  have call "runs R W (Mach r z c 4198400 h nf vf) (Mach (UPDATE r 30 4198416) z c 4198424 h nf vf)"
    { apply argv_entry >> assumption }
  have meta "argument_stack R h (UPDATE r 30 4198416 31) n k b l" { simp [UPDATE_def] }
  have link "UPDATE r 30 4198416 30 = 4198416" { simp [UPDATE_def] }
  note walk argv_read "R" "W" "UPDATE r 30 4198416" "z" "c" "h" "nf" "vf" "n" "k" "b" "l"
  cases walk
  have fields "argv_pair u (r 31) k b" { have pair "argv_pair u (UPDATE r 30 4198416 31) k b" { assumption }; simp_at pair [UPDATE_def]; assumption }
  note end argv_rooms "R" "W" "u" "z" "c" "h" "nf" "vf" "r 31" "k" "b"
  cases end
  exists "u'"; split { assumption }
  apply argv_then "R" "W" "Mach r z c 4198400 h nf vf" "Mach (UPDATE r 30 4198416) z c 4198424 h nf vf" { assumption }
  apply argv_then "R" "W" "Mach (UPDATE r 30 4198416) z c 4198424 h nf vf" "Mach u z c 4198472 h nf vf" >> assumption
qed

theorem argv_permission: !n R a len.
  permits R 268435456 n ==> 268435456 <= a ==> a + len <= 268435456 + n ==> permits R a len
proof
  intro; unfold [permits_def]; unfold_at h1 [permits_def]; intro
  have addr "a + i = 268435456 + (DIFF a 268435456 + i)" { diffs; arith }
  rewrite [addr]; apply h1; diffs; arith
qed

theorem argv_zero: !n h a len.
  (!i. i < n ==> h (268435456 + i) = 0) ==>
  268435456 <= a ==> a + len <= 268435456 + n ==> a + len < WORD ==> ordinary a len h
proof
  intro; unfold [ordinary_def]; split { assumption }; intro
  have zero "h (a + i) = 0" { apply from_zero_range "h" "268435456" "n" >> { assumption | arith } }
  arith
qed

theorem argv_apart: !n p w a len.
  (w = 0 \/ 268435456 + n <= p) ==> a + len <= 268435456 + n ==> separate p w a len
proof
  intro; unfold [separate_def]; cases h1
  { left; assumption }
  { right; right; right; arith }
qed

theorem argv_admitted: !R W u h sp k b l.
  argument_stack R h sp @size k b l ==> arguments_at u sp k b ==>
  permits R 268435456 @size ==> permits W 268435456 @size ==>
  (!i. i < @size ==> h (268435456 + i) = 0) ==> admitted R W u h
proof
  intro
  note span argv_span "R" "h" "sp" "@size" "k" "b" "l"
  cases span
  unfold_at h2 [arguments_at_def,argv_pair_def]
  unfold [admitted_def]; simp
  conjs >> { assumption |
    { apply argv_permission "@size" >> { assumption | arith } } |
    { apply argv_zero "@size" >> { assumption | arith [WORD_def] } } |
    { apply argv_apart "@size" >> { assumption | arith } } |
    { apply from_zero_range "h" "268435456" "@size" >> { assumption | arith } } |
    { simp [separate_def] } | arith [WORD_def] }
qed

theorem argv_subframe: !D H h m.
  framed D h m ==> (!q. D q ==> H q) ==> framed H h m
proof
  intro; unfold_at h1 [framed_def]; unfold [framed_def]; intro
  apply h1; intro; apply h3; apply h2; assumption
qed

theorem argv_depart: !sp k b pay watch R W r h log t.
  fetch h 4198416 = Movz 8 94 ==> rings 0 h 4198420 ==>
  arguments_at r sp k b ==> expected r h log t ==>
  records pay watch 0 legal reply linux_answer R W log t (departing r h)
proof
  intro
  have back "expected r h log t" { assumption }
  unfold_at back [expected_def,agreed_def]
  have land "?u i j k l. t = Mach u i j (r 30) m k l /\ (\u. u 0 = v /\ (!i. 19 <= i ==> ~passing i ==> u i = r i)) u"
    { apply landed; assumption }
  cases land
  have lr "r 30 = 4198416" { unfold_at h3 [arguments_at_def,argv_pair_def]; assumption }
  have ret "t = Mach u i j 4198416 m k' l"
    { have raw "t = Mach u i j (r 30) m k' l" { assumption }; rewrite [raw,lr] }
  have keep "framed (byte_in 268435456 @size) h m" { @frame }
  have clear "untouched (byte_in 268435456 @size) 4198416 4198424"
    { unfold [untouched_def,byte_in_def]; intro; arith }
  have fetches "fetch m 4198416 = Movz 8 94"
    { have again "fetch m 4198416 = fetch h 4198416" { apply launch_kept "@size"; assumption }
      rewrite [again,h1] }
  have ring "rings 0 m 4198420"
    { apply rings_kept "byte_in 268435456 @size" "4198416" "4198424" "0" "h"
        { assumption } { arith } { arith } { unfold_at keep [framed_def]; assumption } { assumption } }
  apply records_steps "Mach (UPDATE u 8 94) i j 4198420 m k' l"
  { rewrite [ret]; apply runs_rule2; rewrite [dstep_def,fetches,go_def]
    simp [WADD_def,WORD_def]; apply runs_rule1 }
  { apply records_return; unfold [departing_def]
    exists "u" "i" "j" "m" "k'" "l"
    split { simp } { split { assumption } { unfold_at h4 [ret]; assumption } } }
qed

theorem processes: !tail.
  conforms_events @pay waiting 0 legal reply linux_answer admitted expected tail ==>
  argv_process @pay waiting prologue linux_room tail
proof
  intro; unfold [argv_process_def,linux_room_def]; intro
  have len "extent argv_decoder = 88" { simp [argv_decoder_def,extent_def] }
  have size "extent (join argv_decoder tail) = 88 + extent tail" { rewrite [grouped_size,len] }
  have split_image "loaded argv_decoder h 4198424 /\ loaded tail h (4198424 + extent argv_decoder)"
    { apply grouped_load; assumption }
  cases split_image
  note land argv_startup "R" "W" "r" "z" "c" "h" "nf" "vf" "@size" "k" "b" "l"
  cases land
  have meta "arguments_at u (r 31) k b" { assumption }
  have valid "admitted R W u h" { apply argv_admitted "R" "W" "u" "h" "r 31" "k" "b" "l" >> assumption }
  have lr "u 30 = 4198416" { unfold_at meta [arguments_at_def,argv_pair_def]; assumption }
  have execution "runs R W (Mach r z c 4198400 h nf vf) (Mach u z c 4198512 h nf vf)" { assumption }
  exists "u"
  split { assumption }
  split { simp [len] }
  split { assumption }
  apply records_steps "Mach u z c 4198512 h nf vf" { assumption }
  apply records_bind "expected u h"
  { have body "loaded tail h 4198512" { simp_at h12 [len]; assumption }
    have limit "4198512 + extent tail <= 268435456" { arith }
    unfold_at h1 [conforms_events_def]; apply h1
    { unfold [aligned_def]; exists "1049628"; simp }
    { assumption }
    { arith [WORD_def] }
    { arith [WORD_def] }
    { unfold_at h7 [untouched_def]; unfold [untouched_def]; intro; apply h7 "q" { arith } { arith } { assumption } }
    { left; arith }
    { assumption } }
  { intro; note hdr argv_link "h"; cases hdr; apply argv_depart "r 31" "k" "b" >> assumption }
qed
