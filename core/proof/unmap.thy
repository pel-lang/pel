define unmap_write both W sp s =
  MOD sp 16 = 0 /\ s + 24 < WORD /\ permits W (s + 8) 8 /\ (both ==> permits W (s + 16) 8);

define unmap_stack both R W h sp s prior =
  unmap_write both W sp s /\ permits R (s + 8) 8 /\ load 8 h (s + 8) = prior /\ prior < WORD;

define unmap_input both owns R W h sp s slot ptr bytes prior =
  unmap_stack both R W h sp s prior /\ sp <= s /\ s + 24 <= sp + slot /\
  sp + slot + 8 < WORD /\ permits R (sp + slot) 8 /\ load 8 h (sp + slot) = ptr /\
  separate sp (slot + 8) ptr bytes /\ owns ptr bytes /\ ptr + bytes < WORD /\
  permits R ptr bytes /\ permits W ptr bytes;

define unmap_result R W ptr bytes h m e U V =
  (e = 0 /\ revoke_region ptr bytes R W h m U V) \/
  (~(e = 0) /\ U = R /\ V = W /\ m = h);

define unmap_saved sp slot R W h U V m =
  !x. byte_in sp (slot + 8) x ==> U x = R x /\ V x = W x /\ m x = h x;

define unmap_done both slot s prior answer R W (r0:num -> num) h0 finish r h w d m v e U V t =
  r = r0 /\ h = h0 /\ answer r v e w d /\ w 31 = r 31 /\ e < WORD /\ v = 0 /\
  unmap_result R W (r 0) (r 1) h m e U V /\ unmap_saved (r 31) slot R W h U V m /\
  unmap_stack both U V m (r 31) s prior /\
  load 8 (release_memory both m s prior e) (s + 8) = (if prior = 0 then e else prior) /\
  (?z c a b. t = Mach (release_regs (UPDATE w 7 e) prior e) z c finish (release_memory both m s prior e) a b);

define unmap_args (r:num -> num) ptr bytes = UPDATE (UPDATE r 1 bytes) 0 ptr;

define unmap_edge both slot s ptr prior selector remove ring ask grant answer R W r z c h a b width op finish t =
  (r 1 = 0 /\ t = Mach r z c finish h a b) \/
  (0 < r 1 /\ 0 < r 1 * width /\ r 1 * width < 9223372036854775808 /\
   t = Mach (unmap_args r ptr (r 1 * width)) z c op h a b /\
   transacts (op + 4) ring ask grant answer R W t
     (unmap_done both slot s prior answer R W (UPDATE (unmap_args r ptr (r 1 * width)) selector remove) h finish));

theorem unmap_saved_result: !sp slot ptr bytes R W h m e U V.
  separate sp (slot + 8) ptr bytes ==> unmap_result R W ptr bytes h m e U V ==>
  unmap_saved sp slot R W h U V m
proof
  intro; unfold_at h2 [unmap_result_def]; unfold [unmap_saved_def]; intro
  cases h2
  { have away "~byte_in ptr bytes x"
    { unfold_at h1 [separate_def]; unfold_at h3 [byte_in_def]; unfold [byte_in_def]; intro; cases h1 >> arith }
    have revoke "revoke_region ptr bytes R W h m U V" { assumption }
    unfold_at revoke [revoke_region_def]
    have same "m x = h x" { apply frame_at "byte_in ptr bytes" >> assumption }
    simp [minus_def, away, same] }
  { simp }
qed

theorem unmap_stack_saved: !both sp s slot R W h U V m prior.
  sp <= s ==> s + 24 <= sp + slot ==> unmap_stack both R W h sp s prior ==>
  unmap_saved sp slot R W h U V m ==> unmap_stack both U V m sp s prior
proof
  intro; unfold_at h3 [unmap_stack_def, unmap_write_def, permits_def]
  have same "!x. s + 8 <= x ==> x < s + 24 ==> U x = R x /\ V x = W x /\ m x = h x"
  { unfold_at h4 [unmap_saved_def]; intro; apply h4; unfold [byte_in_def]; split >> arith }
  have kept "load 8 m (s + 8) = load 8 h (s + 8)"
  { apply load_same; intro; have high "j < s + 24" { arith }; use same "j"; assumption }
  unfold [unmap_stack_def, unmap_write_def, permits_def]
  conjs
  { assumption } { assumption }
  { intro; have low "s + 8 <= s + 8 + i" { arith }; have high "s + 8 + i < s + 24" { arith }; use same "s + 8 + i"; simp; apply h6; assumption }
  { intro; have low "s + 8 <= s + 16 + i" { arith }; have high "s + 16 + i < s + 24" { arith }; use same "s + 16 + i"; simp; apply h7 >> assumption }
  { intro; have low "s + 8 <= s + 8 + i" { arith }; have high "s + 8 + i < s + 24" { arith }; use same "s + 8 + i"; simp; apply h8; assumption }
  { rewrite [kept]; assumption }
  { assumption }
qed

define unmap_tail both i q finish (f:num -> instr) =
  (~both /\ finish = q + 16 /\ f q = Cbz 7 16 /\ f (q + 4) = Ldrx 6 i /\
   f (q + 8) = Ext (Cbr 1 1 6 8) /\ f (q + 12) = Strx 7 i) \/
  (both /\ finish = q + 20 /\ f q = Cbz 7 20 /\ f (q + 4) = Ldrx 6 i /\
   f (q + 8) = Ext (Cbr 1 1 6 12) /\ f (q + 12) = Strx 7 i /\
   f (q + 16) = Ext (Ldst 3 0 31 31 0 (i + 8)));

theorem unmap_tail_kept: !both i q finish h base length m.
  unmap_tail both i q finish (fetch h) ==> base <= q ==> finish <= base + length ==>
  (!x. byte_in base length x ==> m x = h x) ==>
  unmap_tail both i q finish (within base (base + length) (fetch m))
proof
  intro
  have at "!p op. q <= p ==> p + 4 <= finish ==> fetch h p = op ==> within base (base + length) (fetch m) p = op"
  { intro; apply code_window { arith } { arith }
    have same "fetch m p = fetch h p" { apply fetch_kept "base" "length" >> { assumption | arith } }
    rewrite [same]; assumption }
  unfold_at h1 [unmap_tail_def]; unfold [unmap_tail_def]
  cases h1
  { left; conjs >> { assumption | { apply at >> { arith | assumption } } } }
  { right; conjs >> { assumption | { apply at >> { arith | assumption } } } }
qed

theorem unmap_cleanup: !both i s prior e finish f R W r z c q h a b P.
  unmap_tail both i q finish f ==> finish < WORD ==> r 31 + i = s + 8 ==> r 7 = e ==>
  unmap_stack both R W h (r 31) s prior ==>
  returns f R W (Mach (release_regs r prior e) z c finish (release_memory both h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro; unfold_at h1 [unmap_tail_def]; unfold_at h5 [unmap_stack_def, unmap_write_def]
  cases h1
  { have pc "finish = q + 16" { assumption }
    have one "both = F" { simp }; unfold_at h6 [pc, one]
    apply release_status_step_at "i" "s" "prior" "e" >> { assumption | arith } }
  { have pc "finish = q + 20" { assumption }
    have two "both = T" { simp }; unfold_at h6 [pc, two]
    have last "permits W (s + 16) 8" { apply h9; assumption }
    apply release_value_step_at "i" "s" "prior" "e" >> { assumption | arith } }
qed

theorem unmap_direct: !both i s finish q f R W r z c h a b.
  unmap_tail both i q finish f ==> finish < WORD ==> r 31 + i = s + 8 ==>
  unmap_write both W (r 31) s ==>
  returns f R W (Mach r z c (q + 12) h a b)
    (\t. t = Mach r z c finish (release_record both h s (r 7)) a b)
proof
  intro; unfold_at h1 [unmap_tail_def]; unfold_at h4 [unmap_write_def]
  cases h1
  { apply release_status_store_at "i" "s" "r 7" { assumption } { arith } { assumption } { assumption } { arith } { assumption } { simp }
    apply leave; have pc "q + 12 + 4 = finish" { arith }; simp [release_record_def, pc] }
  { have last "permits W (s + 16) 8" { apply h7; assumption }
    have here "q + 12 + 4 = q + 16" { arith }
    apply release_value_store_at "i" "s" "r 7" { assumption } { rewrite [here]; assumption } { arith }
      { assumption } { assumption } { assumption } { assumption } { assumption } { simp }
    apply leave; have pc "q + 12 + 8 = finish" { arith }; simp [release_record_def, pc] }
qed

theorem unmap_linux_answer: !r v e w d.
  linux_page_answer r v e w d ==> w 31 = r 31 /\ e < WORD /\ (~(e = 0) ==> v = 0)
proof
  intro; unfold_at h1 [linux_page_answer_def]; conjs
  { apply h2 >> simp [ghost_def] }
  { apply linux_reply_bound "v" "e" "w" "d"; assumption }
  { intro; apply linux_reply_error "v" "e" "w" "d" >> assumption }
qed

theorem unmap_macos_answer: !r v e w d.
  macos_page_answer r v e w d ==> w 31 = r 31 /\ e < WORD /\ (~(e = 0) ==> v = 0)
proof
  intro; unfold_at h1 [macos_page_answer_def]; conjs
  { apply h2 >> simp [ghost_def] }
  { apply macos_reply_bound "v" "e" "w" "d"; assumption }
  { intro; apply macos_reply_error "v" "e" "w" "d" >> assumption }
qed

theorem unmap_change: !selector create base length R W r h w v e m U V.
  page_change selector create base length R W r h w v e m U V ==>
  ~(r selector = create) ==> (~(e = 0) ==> v = 0) ==>
  v = 0 /\ unmap_result R W (r 0) (r 1) h m e U V
proof
  intro; unfold_at h1 [page_change_def]; unfold [unmap_result_def]
  cases h1
  { split { apply h3; assumption } { right; conjs >> assumption } }
  { absurd }
  { split { assumption } { left; split >> assumption } }
qed

theorem unmap_return: !i q both slot s prior selector create base length pc ring ask answer R W state r0 h0 finish.
  transacts pc ring ask (page_change selector create base length) answer R W state
    (page_done (page_change selector create base length) answer R W r0 h0 q) ==>
  ~(r0 selector = create) ==>
  (!r v e w d. answer r v e w d ==> w 31 = r 31 /\ e < WORD /\ (~(e = 0) ==> v = 0)) ==>
  r0 31 + i = s + 8 ==> r0 31 <= s ==> s + 24 <= r0 31 + slot ==>
  unmap_stack both R W h0 (r0 31) s prior ==> separate (r0 31) (slot + 8) (r0 0) (r0 1) ==>
  unmap_tail both i q finish (fetch h0) ==> base <= q ==> finish <= base + length ==>
  base + length < WORD ==> untouched W base (base + length) ==>
  transacts pc ring ask (page_change selector create base length) answer R W state
    (unmap_done both slot s prior answer R W r0 h0 finish)
proof
  intro
  apply at_transaction "page_done (page_change selector create base length) answer R W r0 h0 q" { assumption }
  intro; unfold_at h14 [page_done_def]
  use h3 "r" "v" "e" "w" "d"
  have remove "~(r selector = create)" { rewrite [h14]; assumption }
  use unmap_change "selector" "create" "base" "length" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"
  have saved "unmap_saved (r 31) slot R W h U V m"
  { apply unmap_saved_result "r 31" "slot" "r 0" "r 1" "R" "W" "h" "m" "e"
      { rewrite [h14]; assumption } { assumption } }
  have frame "unmap_stack both U V m (r 31) s prior"
  { apply unmap_stack_saved "both" "r 31" "s" "slot" "R" "W" "h" >> { assumption | { rewrite [h14, h15]; assumption } } }
  use page_change_protected "selector" "create" "base" "length" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"
  rewrite [h18]
  apply at_return "base" "length" { assumption }
  have sp "UPDATE w 7 e 31 = r 31" { simp [UPDATE_def]; assumption }
  apply unmap_cleanup "both" "i" "s" "prior" "e" "finish"
  { apply unmap_tail_kept "both" "i" "q" "finish" "h" >> { assumption | { rewrite [h15]; assumption } } }
  { arith } { rewrite [sp, h14]; assumption } { simp [UPDATE_def] } { rewrite [sp]; assumption }
  apply leave; unfold [unmap_done_def]; conjs
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { assumption } { assumption } { assumption }
  { unfold_at frame [unmap_stack_def]; apply release_status_load >> assumption }
  { exists "z" "c" "a" "b"; simp }
qed

theorem unmap_call: !q i both slot s prior ptr bytes selector create flags remove base length ring owns answer R W r z c op h a b finish.
  (selector = 8 \/ selector = 16) ==> ~(remove = create) ==> 0 < bytes ==>
  unmap_input both owns R W h (r 31) s slot ptr bytes prior ==> r 31 + i = s + 8 ==>
  (!j v e w d. answer j v e w d ==> w 31 = j 31 /\ e < WORD /\ (~(e = 0) ==> v = 0)) ==>
  unmap_tail both i q finish (fetch h) ==> base <= q ==> finish <= base + length ==>
  base + length < WORD ==> untouched W base (base + length) ==>
  (page_request selector create flags remove owns R W (UPDATE (unmap_args r ptr bytes) selector remove) h ==>
   transacts (op + 4) ring (page_request selector create flags remove owns)
     (page_change selector create base length) answer R W (Mach (unmap_args r ptr bytes) z c op h a b)
     (page_done (page_change selector create base length) answer R W (UPDATE (unmap_args r ptr bytes) selector remove) h q)) ==>
  transacts (op + 4) ring (page_request selector create flags remove owns)
    (page_change selector create base length) answer R W (Mach (unmap_args r ptr bytes) z c op h a b)
    (unmap_done both slot s prior answer R W (UPDATE (unmap_args r ptr bytes) selector remove) h finish)
proof
  intro; unfold_at h4 [unmap_input_def]
  have first "UPDATE (unmap_args r ptr bytes) selector remove 0 = ptr"
  { cases h1 >> simp [unmap_args_def, UPDATE_def] }
  have count "UPDATE (unmap_args r ptr bytes) selector remove 1 = bytes"
  { cases h1 >> simp [unmap_args_def, UPDATE_def] }
  have sp "UPDATE (unmap_args r ptr bytes) selector remove 31 = r 31"
  { cases h1 >> simp [unmap_args_def, UPDATE_def] }
  have number "UPDATE (unmap_args r ptr bytes) selector remove selector = remove" { simp [UPDATE_def] }
  have ask "page_request selector create flags remove owns R W (UPDATE (unmap_args r ptr bytes) selector remove) h"
  { unfold [page_request_def]; right; rewrite [release_pages_def, first, count, number]; conjs >> { simp | assumption } }
  apply unmap_return "i" "q" >>
  { assumption | { apply h12; assumption } | { rewrite [sp, first, count, number]; assumption } }
qed

theorem unmap_prefix: !k cap loadpc owns width slot op both s ptr prior selector remove ring ask grant answer f R W r z c p h a b span.
  page_stride k width cap ==> r 1 < cap ==> f p = Cbz 1 span ==> p + span < WORD ==> p + 4 < WORD ==>
  page_scale f k (p + 4) loadpc ==> f loadpc = Ldrx 0 slot ==> loadpc + 4 = op ==> op < WORD ==>
  (0 < r 1 ==> unmap_input both owns R W h (r 31) s slot ptr (r 1 * width) prior) ==>
  (0 < r 1 * width ==> unmap_input both owns R W h (r 31) s slot ptr (r 1 * width) prior ==>
   transacts (op + 4) ring ask grant answer R W (Mach (unmap_args r ptr (r 1 * width)) z c op h a b)
     (unmap_done both slot s prior answer R W (UPDATE (unmap_args r ptr (r 1 * width)) selector remove) h (p + span))) ==>
  returns f R W (Mach r z c p h a b)
    (unmap_edge both slot s ptr prior selector remove ring ask grant answer R W r z c h a b width op (p + span))
proof
  intro
  apply page_release_size_step "k" "width" "cap" "r 1" "span" "p + span" "loadpc"
    { assumption } { simp } { assumption } { assumption } { assumption } { apply wadd_small >> arith } { assumption }
  { intro; apply leave; unfold [unmap_edge_def]; left; split { assumption } { simp } }
  intro
  have ready "unmap_input both owns R W h (r 31) s slot ptr (r 1 * width) prior" { apply h10; assumption }
  have mem "MOD (r 31) 16 = 0 /\ r 31 + slot + 8 < WORD /\ permits R (r 31 + slot) 8 /\ load 8 h (r 31 + slot) = ptr"
  { unfold_at ready [unmap_input_def, unmap_stack_def, unmap_write_def]; conjs >> assumption }
  unfold_at mem [permits_def]
  have pc "WADD loadpc 4 = op" { apply wadd_small >> assumption }
  have sp "UPDATE r 1 (r 1 * width) 31 = r 31" { simp [UPDATE_def] }
  apply enter "Ldrx 0 slot" { assumption }
  rewrite [go_def, pc, sp]; simp
  have arg "UPDATE (UPDATE r 1 (r 1 * width)) 0 ptr = unmap_args r ptr (r 1 * width)" { simp [unmap_args_def] }
  rewrite [arg]; apply leave; unfold [unmap_edge_def]; right; conjs
  { assumption } { assumption } { assumption } { simp }
  apply h11 >> assumption
qed

define unmap_block both width cap slot status gate tail span selector create flags remove ring answer image =
  extent image = span /\ (?h. loaded image h 4) /\ 8 <= status /\ status + 16 <= slot /\
  (!base length owns R W r z c p h a b.
    aligned p ==> loaded image h p ==> base <= p ==> p + span <= base + length ==>
    base + length < WORD ==> untouched W base (base + length) ==>
    ((!ptr prior. r 1 < cap ==>
      (0 < r 1 ==> unmap_input both owns R W h (r 31) (r 31 + DIFF status 8) slot ptr (r 1 * width) prior) ==>
      at_state R W (Mach r z c p h a b)
        (unmap_edge both slot (r 31 + DIFF status 8) ptr prior selector remove ring
          (page_request selector create flags remove owns) (page_change selector create base length)
          answer R W r z c h a b width (p + gate) (p + span))) /\
     (unmap_write both W (r 31) (r 31 + DIFF status 8) ==>
      at_state R W (Mach r z c (p + tail + 12) h a b)
        (\t. t = Mach r z c (p + span) (release_record both h (r 31 + DIFF status 8) (r 7)) a b))));

define linux_unmap both width cap slot status gate tail span =
  unmap_block both width cap slot status gate tail span 8 222 34 215 0 linux_page_answer;

define macos_unmap both width cap slot status gate tail span =
  unmap_block both width cap slot status gate tail span 16 197 4098 73 16 macos_page_answer;
