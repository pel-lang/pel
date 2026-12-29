define count_set stack data r h = UPDATE r 1 (count_operand stack data r h);

theorem count_then: !stack data lead k image R W r z c p h a b P.
  site_at k (count_block stack data lead) image ==>
  aligned (p + k) ==> loaded image h p ==> p + extent image < WORD ==>
  count_access stack data R r ==>
  at_state R W (Mach (count_set stack data r h) z c (p + k + lead) h a b) P ==>
  at_state R W (Mach r z c (p + k) h a b) P
proof
  intro; unfold_at h6 [count_set_def]
  apply at_follow "\t. t = Mach (UPDATE r 1 (count_operand stack data r h)) z c (p + k + lead) h a b"
  { apply count_at "stack" "data" "lead" "k" "image" >> assumption }
  { intro; rewrite [h7]; assumption }
qed

define saves_error both status R W h bad finish =
  !u z c a b. unmap_write both W (u 31) (u 31 + DIFF status 8) ==>
  at_state R W (Mach u z c bad h a b)
    (\t. t = Mach u z c finish (release_record both h (u 31 + DIFF status 8) (u 7)) a b);

theorem error_entry: !both width cap slot status gate tail span selector create flags remove ring answer k image base len R W p h.
  site_at k (unmap_block both width cap slot status gate tail span selector create flags remove ring answer) image ==>
  aligned (p + k) ==> loaded image h p ==> base <= p ==> p + extent image <= base + len ==>
  base + len < WORD ==> untouched W base (base + len) ==>
  saves_error both status R W h (p + k + tail + 12) (p + k + span)
proof
  intro; unfold_at h1 [site_at_def]
  unfold_at h1 [unmap_block_def]; unfold [saves_error_def]; intro
  have held "loaded piece h (p + k)" { apply h9; assumption }
  have lo "base <= p + k" { arith }
  have hi "p + k + span <= base + len" { arith }
  use h13 "base" "len" "\u v. F" "R" "W" "u" "z" "c" "p + k" "h" "a" "b"
  apply h16; assumption
qed

theorem map_at: !width cap gate span fail selector create flags remove ring answer k image base len owns R W r z c p h a b.
  site_at k (map_block width cap gate span fail selector create flags remove ring answer) image ==>
  aligned (p + k) ==> loaded image h p ==> base <= p ==> p + extent image <= base + len ==>
  base + len < WORD ==> k + fail + 4 <= extent image ==> untouched W base (base + len) ==>
  at_state R W (Mach r z c (p + k) h a b)
    (map_edge selector create flags ring (page_request selector create flags remove owns)
      (page_change selector create base len) answer R W r h cap width (p + k + gate) (p + k + span) (p + k + fail))
proof
  intro; unfold_at h1 [site_at_def]; unfold_at h1 [map_block_def]
  have held "loaded piece h (p + k)" { apply h10; assumption }
  apply h12 >> { assumption | arith }
qed

theorem release_at: !both width cap slot status gate tail span selector create flags remove ring answer k image base len owns R W r z c p h a b ptr prior.
  site_at k (unmap_block both width cap slot status gate tail span selector create flags remove ring answer) image ==>
  aligned (p + k) ==> loaded image h p ==> base <= p ==> p + extent image <= base + len ==>
  base + len < WORD ==> untouched W base (base + len) ==>
  r 1 < cap ==>
  (0 < r 1 ==> unmap_input both owns R W h (r 31) (r 31 + DIFF status 8) slot ptr (r 1 * width) prior) ==>
  at_state R W (Mach r z c (p + k) h a b)
    (unmap_edge both slot (r 31 + DIFF status 8) ptr prior selector remove ring
      (page_request selector create flags remove owns) (page_change selector create base len)
      answer R W r z c h a b width (p + k + gate) (p + k + span))
proof
  intro; unfold_at h1 [site_at_def]; unfold_at h1 [unmap_block_def]
  have held "loaded piece h (p + k)" { apply h11; assumption }
  have lo "base <= p + k" { arith }
  have hi "p + k + span <= base + len" { arith }
  use h15 "base" "len" "owns" "R" "W" "r" "z" "c" "p + k" "h" "a" "b"
  apply h16 >> assumption
qed

define retains_sp answer =
  !(u:num -> num) (v:num) (e:num) (w:num -> num) (d:bool). answer u v e w d ==> w 31 = u 31;

theorem linux_sp: retains_sp linux_page_answer
proof
  unfold [retains_sp_def, linux_page_answer_def]; intro; apply h2 >> { simp [ghost_def] }
qed

theorem macos_sp: retains_sp macos_page_answer
proof
  unfold [retains_sp_def, macos_page_answer_def]; intro; apply h2 >> { simp [ghost_def] }
qed

define map_reply both s grant answer R W r h0 ok bad finish u h w d m v e U V t =
  ?exit. page_exit grant answer R W r h0 ok bad u h w d m v e U V exit /\
   ((e = 0 /\ t = exit) \/
    (~(e = 0) /\ U = R /\ V = W /\ m = h0 /\
     (?z c a b. exit = Mach (UPDATE w 7 e) z c bad h0 a b /\
                t = Mach (UPDATE w 7 e) z c finish (release_record both h0 s e) a b)));

theorem with_error: !both status R W h bad finish u z c a b sp e.
  saves_error both status R W h bad finish ==>
  unmap_write both W sp (sp + DIFF status 8) ==> u 31 = sp ==> u 7 = e ==>
  at_state R W (Mach u z c bad h a b)
    (\t. t = Mach u z c finish (release_record both h (sp + DIFF status 8) e) a b)
proof
  intro; unfold_at h1 [saves_error_def]
  note ready h1 "u" "z" "c" "a" "b"
  unfold_at ready [h3, h4]; apply h5; assumption
qed

theorem map_failed_reply: !selector create base len R W u h w v e m U V.
  page_change selector create base len R W u h w v e m U V ==> ~(e = 0) ==>
  U = R /\ V = W /\ m = h
proof
  intro; unfold_at h1 [page_change_def]; cases h1 >> { absurd | { conjs >> assumption } }
qed

theorem save_reply: !selector create base len both status answer R W r h0 ok bad finish u h w d m v e U V t.
  retains_sp answer ==>
  saves_error both status R W h0 bad finish ==>
  unmap_write both W (r 31) (r 31 + DIFF status 8) ==>
  page_exit (page_change selector create base len) answer R W r h0 ok bad u h w d m v e U V t ==>
  at_state U V t
    (map_reply both (r 31 + DIFF status 8) (page_change selector create base len) answer R W r h0 ok bad finish u h w d m v e U V)
proof
  intro; by_cases "e = 0"
  { apply at_first; unfold [map_reply_def]; exists "t"; split
    { assumption } { left; split { assumption } { simp } } }
  have keep "page_exit (page_change selector create base len) answer R W r h0 ok bad u h w d m v e U V t" { assumption }
  unfold_at h4 [page_exit_def, page_done_def]; unfold_at h1 [retains_sp_def]
  use map_failed_reply "selector" "create" "base" "len" "R" "W" "u" "h" "w" "v" "e" "m" "U" "V"
  have ptr "UPDATE w 7 e 31 = r 31"
  { use h1 "u" "v" "e" "w" "d"; simp [UPDATE_def, h13, h4] }
  have raw "t = Mach (UPDATE w 7 e) z c bad h0 a b" { simp_at h9 [h5, h12, h6]; assumption }
  have proceed "at_state U V t (\t'. t' = Mach (UPDATE w 7 e) z c finish (release_record both h0 (r 31 + DIFF status 8) e) a b)"
  { rewrite [raw, h10, h11]
    apply with_error "both" "status" >> { assumption | simp [UPDATE_def] } }
  unfold_at proceed [at_state_def]; unfold [at_state_def]
  exists "t'"; split { assumption }
  unfold [map_reply_def]; exists "t"; split { assumption }
  right; conjs { assumption } { assumption } { assumption } { rewrite [h12, h6]; simp }
  exists "z" "c" "a" "b"; split >> assumption
qed

define map_progress both status selector create flags ring ask grant answer R W r h cap width op ok bad finish t =
  (cap <= r 1 /\ (?a b. t = Mach (page_checked r cap) (r 1 = cap) T finish
    (release_record both h (r 31 + DIFF status 8) 12) a b)) \/
  (r 1 = 0 /\ ?a b. t = Mach (page_ready r cap 0) F F ok h a b) \/
  (0 < r 1 /\ r 1 < cap /\ 0 < r 1 * width /\ r 1 * width < 9223372036854775808 /\
   (?a b. t = Mach (map_configured r cap (r 1 * width) flags) F F op h a b) /\
   transacts (op + 4) ring ask grant answer R W t
     (map_reply both (r 31 + DIFF status 8) grant answer R W
       (UPDATE (map_configured r cap (r 1 * width) flags) selector create) h ok bad finish));

theorem map_complete: !both status selector create flags ring ask base len answer R W r h cap width op ok bad finish t.
  (selector = 8 \/ selector = 16) ==>
  retains_sp answer ==>
  saves_error both status R W h bad finish ==>
  unmap_write both W (r 31) (r 31 + DIFF status 8) ==>
  map_edge selector create flags ring ask (page_change selector create base len) answer R W r h cap width op ok bad t ==>
  at_state R W t
    (map_progress both status selector create flags ring ask (page_change selector create base len) answer
      R W r h cap width op ok bad finish)
proof
  intro; unfold_at h5 [map_edge_def]; cases h5
  { rewrite [h6]
    apply at_follow "\t. t = Mach (page_checked r cap) (r 1 = cap) T finish (release_record both h (r 31 + DIFF status 8) 12) a b"
    { apply with_error "both" "status" >> { assumption | simp [page_checked_def, UPDATE_def] } }
    intro; apply at_first; unfold [map_progress_def]
    left; split { assumption } { exists "a" "b"; assumption } }
  { apply at_first; unfold [map_progress_def]; right; left
    split { assumption } { exists "a" "b"; assumption } }
  apply at_first; unfold [map_progress_def]; right; right
  conjs { assumption } { assumption } { assumption } { assumption }
  { exists "a" "b"; assumption }
  apply at_transaction "page_exit (page_change selector create base len) answer R W (UPDATE (map_configured r cap (r 1 * width) flags) selector create) h ok bad"
  { assumption }
  intro
  have sp "UPDATE (map_configured r cap (r 1 * width) flags) selector create 31 = r 31"
  { cases h1 >> { simp [map_configured_def, page_ready_def, map_flags_def, page_checked_def, UPDATE_def] } }
  have needed "unmap_write both W (UPDATE (map_configured r cap (r 1 * width) flags) selector create 31) (UPDATE (map_configured r cap (r 1 * width) flags) selector create 31 + DIFF status 8)"
  { rewrite [sp]; assumption }
  use save_reply "selector" "create" "base" "len" "both" "status" "answer" "R" "W" "UPDATE (map_configured r cap (r 1 * width) flags) selector create" "h" "ok" "bad" "finish" "r'" "h'" "w" "d" "m" "v" "e" "U" "V" "t'"
  unfold_at h12 [sp]; assumption
qed

define page_pair selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image =
  !base len owns R W r z c p h a b.
    aligned p ==>
    loaded image h p ==> base <= p ==> p + extent image <= base + len ==>
    base + len < WORD ==> untouched W base (base + len) ==> count_access stack data R r ==>
    ((unmap_write both W (r 31) (r 31 + DIFF status 8) ==>
      at_state R W (Mach r z c (p + first) h a b)
        (map_progress both status selector create flags ring (page_request selector create flags remove owns)
          (page_change selector create base len) answer R W (count_set stack data r h) h cap width
          (p + start + gate) (p + start + span) (p + last + tail + 12) (p + last + full))) /\
     (!ptr prior. count_operand stack data r h < cap ==>
       (0 < count_operand stack data r h ==>
         unmap_input both owns R W h (r 31) (r 31 + DIFF status 8) slot ptr (count_operand stack data r h * width) prior) ==>
       at_state R W (Mach r z c (p + drop) h a b)
         (unmap_edge both slot (r 31 + DIFF status 8) ptr prior selector remove ring
           (page_request selector create flags remove owns) (page_change selector create base len)
           answer R W (count_set stack data r h) z c h a b width (p + last + lift) (p + last + full))));

define linux_pages = page_pair 8 222 34 215 0 linux_page_answer;
define macos_pages = page_pair 16 197 4098 73 16 macos_page_answer;

theorem shifted_address: !p k. aligned p ==> aligned k ==> aligned (p + k)
proof
  unfold [aligned_def]; intro; exists "k' + k''"; arith
qed

theorem page_pair_intro: !lead back fail selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image.
  (selector = 8 \/ selector = 16) ==> retains_sp answer ==>
  first + lead = start ==> drop + back = last ==> start + fail = last + tail + 12 ==>
  site_at first (count_block stack data lead) image ==>
  mapped_block start (start + fail + 4) (map_block width cap gate span fail selector create flags remove ring answer) image ==>
  site_at drop (count_block stack data back) image ==>
  mapped_block last (last + full) (unmap_block both width cap slot status lift tail full selector create flags remove ring answer) image ==>
  (!p. aligned p ==> aligned (p + first) /\ aligned (p + start) /\ aligned (p + drop) /\ aligned (p + last)) ==>
  page_pair selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image
proof
  intro; unfold_at h7 [mapped_block_def]; unfold_at h9 [mapped_block_def]
  unfold [page_pair_def]; intro; use h10 "p"
  have sp "count_set stack data r h 31 = r 31" { simp [count_set_def, UPDATE_def] }
  have n "count_set stack data r h 1 = count_operand stack data r h" { simp [count_set_def, UPDATE_def] }
  have first_pc "p + first + lead = p + start" { arith }
  have last_pc "p + drop + back = p + last" { arith }
  have capture "p + start + fail = p + last + tail + 12" { arith }
  split
  { intro; apply count_then "stack" "data" "lead" "first" "image"
      { assumption } { assumption } { assumption } { arith } { assumption }
    rewrite [first_pc]
    apply at_follow "map_edge selector create flags ring (page_request selector create flags remove owns) (page_change selector create base len) answer R W (count_set stack data r h) h cap width (p + start + gate) (p + start + span) (p + start + fail)"
    { apply map_at "width" "cap" "gate" "span" "fail" "selector" "create" "flags" "remove" "ring" "answer" "start" "image" >> assumption }
    intro; apply map_complete { assumption } { assumption }
    { apply error_entry "both" "width" "cap" "slot" "status" "lift" "tail" "full" "selector" "create" "flags" "remove" "ring" "answer" "last" "image" "base" "len" >> assumption }
    { rewrite [sp]; assumption }
    { unfold_at h25 [capture]; assumption } }
  intro
  apply count_then "stack" "data" "back" "drop" "image"
      { assumption } { assumption } { assumption } { arith } { assumption }
  rewrite [last_pc]
  note freed release_at "both" "width" "cap" "slot" "status" "lift" "tail" "full" "selector" "create" "flags" "remove" "ring" "answer" "last" "image" "base" "len" "owns" "R" "W" "count_set stack data r h" "z" "c" "p" "h" "a" "b" "ptr" "prior"
  unfold_at freed [sp, n]
  apply h26 >> assumption
qed
