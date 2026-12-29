theorem settle_at: !Q ring ask grant answer R W s P.
  at_state R W s Q ==>
  (!t. Q t ==> visits ring ask grant answer R W t P /\ (?U V y. P U V y)) ==>
  visits ring ask grant answer R W s P /\ (?U V y. P U V y)
proof
  intro; unfold_at h1 [at_state_def]; use h2 "t"
  split { apply visits_runs "t" >> assumption }
  exists "U" "V" "y"; assumption
qed

define ready_request ask grant answer R W r h =
  ask R W r h /\ responsive grant answer R W r h;

theorem always_ready: !p ring ask grant answer R W s P.
  transacts p ring ask grant answer R W s P ==>
  transacts p ring (ready_request ask grant answer) grant answer R W s P
proof
  intro; unfold_at h1 [transacts_def]; unfold [transacts_def]
  exists "r" "z" "c" "h" "nf" "vf"; unfold [ready_request_def]; conjs >> assumption
qed

theorem settle_transaction: !Q pc ring ask grant answer R W s P.
  transacts pc ring ask grant answer R W s Q ==>
  (!r h w d m v e U V t. Q r h w d m v e U V t ==> P U V t) ==>
  visits ring (ready_request ask grant answer) grant answer R W s P /\ (?U V t. P U V t)
proof
  intro; split
  { apply transacts_follow "Q" "pc" { apply always_ready; assumption }
    intro; apply visits_leave; apply h2 "r" "h" "w" "d" "m" "v" "e"; assumption }
  { unfold_at h1 [transacts_def]; unfold_at h5 [responsive_def]
    use h6 "w" "v" "e" "F" "d" "m" "F" "F" "U" "V"
    exists "U" "V" "t"; apply h2 "r" "h" "w" "d" "m" "v" "e"; assumption }
qed

theorem settle_now: !ring ask grant answer R W t P.
  P R W t ==> visits ring ask grant answer R W t P /\ (?U V y. P U V y)
proof
  intro; split { apply visits_leave; assumption } { exists "R" "W" "t"; assumption }
qed

define map_answers answer =
  !(u:num -> num) v e (w:num -> num) (d:bool). answer u v e w d ==>
    w 31 = u 31 /\ e < WORD /\ (e = 0 ==> w 0 = v) /\ (~(e = 0) ==> v = 0);

theorem linux_map_answers: map_answers linux_page_answer
proof
  unfold [map_answers_def]; intro; use unmap_linux_answer "u" "v" "e" "w" "d"
  conjs { assumption } { assumption }
  { intro; unfold_at h1 [linux_page_answer_def]; apply linux_reply_success "v" "e" "w" "d" >> assumption }
  { assumption }
qed

theorem macos_map_answers: map_answers macos_page_answer
proof
  unfold [map_answers_def]; intro; use unmap_macos_answer "u" "v" "e" "w" "d"
  conjs { assumption } { assumption }
  { intro; unfold_at h1 [macos_page_answer_def]; apply macos_reply_success "v" "e" "w" "d" >> assumption }
  { assumption }
qed

theorem recorded_error: !both h s e.
  e < WORD ==> load 8 (release_record both h s e) (s + 8) = e
proof
  intro
  have saved "load 8 (store 8 h (s + 8) e) (s + 8) = e"
  { apply store_load_same { arith } { rewrite [octet_limit_word]; assumption } }
  have kept "load 8 (store 8 (store 8 h (s + 8) e) (s + 16) 0) (s + 8) = load 8 (store 8 h (s + 8) e) (s + 8)"
  { apply store_load_below; arith }
  cases "both:bool" >> simp [release_record_def, saved, kept]
qed

theorem granted_bytes: !selector create base len R W r h w v e m U V bytes.
  r selector = create ==> r 1 = bytes ==> e = 0 ==>
  page_change selector create base len R W r h w v e m U V ==>
  grant_region v bytes R W h m U V
proof
  intro; unfold_at h4 [page_change_def, h2]; cases h4 >> { absurd | assumption }
qed

define map_decision both s S A B R W h bytes ok finish (w:num -> num) m v e U V t =
  (e = 0 /\ w 0 = v /\ grant_region v bytes R W h m U V /\
   page_ledger (PageBlock v bytes S) A B U V /\
   (?z c a b. t = Mach (UPDATE w 7 e) z c ok m a b)) \/
  (~(e = 0) /\ v = 0 /\ e < WORD /\ U = R /\ V = W /\ m = h /\
   page_ledger S A B U V /\ load 8 (memory t) (s + 8) = e /\
   (?z c a b. t = Mach (UPDATE w 7 e) z c finish (release_record both h s e) a b));

theorem settle_map_reply: !selector create base len both s S A B answer R W req h0 bytes sp ok bad finish u h w d m v e U V t.
  map_answers answer ==> page_ledger S A B R W ==>
  req selector = create ==> req 1 = bytes ==> req 31 = sp ==>
  map_reply both s (page_change selector create base len) answer R W req h0 ok bad finish u h w d m v e U V t ==>
  stack_top t = sp /\ map_decision both s S A B R W h0 bytes ok finish w m v e U V t
proof
  intro; unfold_at h6 [map_reply_def]; unfold_at h6 [page_exit_def, page_done_def]
  unfold_at h1 [map_answers_def]; use h1 "u" "v" "e" "w" "d"
  have held "UPDATE w 7 e 31 = sp" { simp [UPDATE_def, h12, h6, h5] }
  have reply "page_change selector create base len R W req h0 w v e m U V"
  { unfold_at h9 [h6, h8]; assumption }
  unfold [map_decision_def]; cases h7
  { have grant "grant_region v bytes R W h0 m U V"
    { apply granted_bytes "selector" "create" "base" "len" "R" "W" "req" "h0" "w" "v" "e" >> assumption }
    have state "t = Mach (UPDATE w 7 e) z c ok m a b" { rewrite [h16, h11]; simp }
    split { rewrite [state, stack_top_def, held] }
    left; conjs { assumption } { apply h14; assumption } { assumption }
    { apply page_push "S" "A" "B" "R" "W" "v" "bytes" "h0" "m" >> assumption }
    { exists "z" "c" "a" "b"; assumption } }
  { split { rewrite [h20, stack_top_def, held] }
    right; conjs { assumption } { apply h15; assumption } { assumption }
    { assumption } { assumption } { assumption } { rewrite [h16, h17]; assumption }
    { rewrite [h20, memory_def]; apply recorded_error; assumption }
    { exists "z'" "c'" "a'" "b'"; assumption } }
qed

define map_settled both status selector create flags base len answer S A B R W r h cap width ok bad finish U V t =
  stack_top t = r 31 /\
  ((cap <= r 1 /\ U = R /\ V = W /\ page_ledger S A B U V /\
    load 8 (memory t) (r 31 + DIFF status 8 + 8) = 12 /\
    (?a b. t = Mach (page_checked r cap) (r 1 = cap) T finish
      (release_record both h (r 31 + DIFF status 8) 12) a b)) \/
   (r 1 = 0 /\ U = R /\ V = W /\ page_ledger S A B U V /\
    (?a b. t = Mach (page_ready r cap 0) F F ok h a b)) \/
   (0 < r 1 /\ r 1 < cap /\ 0 < r 1 * width /\ r 1 * width < 9223372036854775808 /\
    (?u h0 w d m v e.
      map_reply both (r 31 + DIFF status 8) (page_change selector create base len) answer R W
        (UPDATE (map_configured r cap (r 1 * width) flags) selector create) h ok bad finish u h0 w d m v e U V t /\
      map_decision both (r 31 + DIFF status 8) S A B R W h (r 1 * width) ok finish w m v e U V t)));

theorem settle_map_progress: !op both status selector create flags ring ask base len answer S A B R W r h cap width ok bad finish t.
  (selector = 8 \/ selector = 16) ==> map_answers answer ==> page_ledger S A B R W ==>
  map_progress both status selector create flags ring ask (page_change selector create base len) answer
    R W r h cap width op ok bad finish t ==>
  visits ring (ready_request ask (page_change selector create base len) answer) (page_change selector create base len) answer R W t
    (map_settled both status selector create flags base len answer S A B R W r h cap width ok bad finish) /\
  (?U V y. map_settled both status selector create flags base len answer S A B R W r h cap width ok bad finish U V y)
proof
  intro; unfold_at h4 [map_progress_def]; cases h4
  { apply settle_now; unfold [map_settled_def]; split
    { rewrite [h5, stack_top_def]; simp [page_checked_def, UPDATE_def] }
    left; conjs { assumption } { simp } { simp } { assumption }
    { rewrite [h5, memory_def]; apply recorded_error; simp [WORD_def] }
    { exists "a" "b"; assumption } }
  { apply settle_now; unfold [map_settled_def]; split
    { rewrite [h5, stack_top_def]; simp [page_ready_def, page_checked_def, UPDATE_def] }
    right; left; conjs { assumption } { simp } { simp } { assumption }
    { exists "a" "b"; assumption } }
  { apply settle_transaction "map_reply both (r 31 + DIFF status 8) (page_change selector create base len) answer R W (UPDATE (map_configured r cap (r 1 * width) flags) selector create) h ok bad finish" "op + 4" { assumption }
    intro
    have done "stack_top t' = r 31 /\ map_decision both (r 31 + DIFF status 8) S A B R W h (r 1 * width) ok finish w m v e U V t'"
    { apply settle_map_reply "selector" "create" "base" "len" "both" "r 31 + DIFF status 8" "S" "A" "B" "answer" "R" "W" "UPDATE (map_configured r cap (r 1 * width) flags) selector create" "h" "r 1 * width" "r 31" "ok" "bad" "finish" "r'" "h'" "w" "d"
      { assumption } { assumption } { simp [UPDATE_def] }
      { cases h1 >> simp [map_configured_def, map_flags_def, page_ready_def, UPDATE_def] }
      { cases h1 >> simp [map_configured_def, map_flags_def, page_ready_def, page_checked_def, UPDATE_def] }
      { assumption } }
    cases done; unfold [map_settled_def]; split { assumption }
    right; right; conjs { assumption } { assumption } { assumption } { assumption }
    exists "r'" "h'" "w" "d" "m" "v" "e"; split >> assumption }
qed

define page_pending ptr count width S =
  if count = 0 then S else PageBlock ptr (count * width) S;

theorem settle_unmap_done: !both slot s prior answer S L A B R W req h0 ptr bytes sp finish u h w d m v e U V t.
  page_book (PageBlock ptr bytes S) L A B R W ==> req 0 = ptr ==> req 1 = bytes ==> req 31 = sp ==>
  unmap_done both slot s prior answer R W req h0 finish u h w d m v e U V t ==>
  stack_top t = sp /\ place_of t = finish /\ load 8 (memory t) (s + 8) = (if prior = 0 then e else prior) /\
  page_head (PageBlock ptr bytes S) (u 0) (u 1) /\
  page_unmap ptr bytes R W h0 e m U V /\ page_book S (page_failed ptr bytes e L) A B U V
proof
  intro; unfold_at h5 [unmap_done_def]
  have reply "page_unmap ptr bytes R W h0 e m U V"
  { unfold_at h11 [h5, h6, h2, h3, unmap_result_def]; unfold [page_unmap_def]; assumption }
  conjs
  { rewrite [h15, stack_top_def]; cases "e = 0" >> simp [release_regs_def, UPDATE_def, h8, h5, h4] }
  { rewrite [h15, place_of_def] }
  { rewrite [h15, memory_def]; assumption }
  { rewrite [page_head_def, h5]; split >> assumption }
  { assumption }
  { apply page_settle "ptr" "bytes" "S" "L" "A" "B" "R" "W" "h0" "e" "m" >> assumption }
qed

define unmap_settled both slot s ptr prior selector remove answer S L A B R W r z c h a b width finish U V t =
  stack_top t = r 31 /\ place_of t = finish /\
  ((r 1 = 0 /\ U = R /\ V = W /\ page_book S L A B U V /\ t = Mach r z c finish h a b) \/
   (0 < r 1 /\ 0 < r 1 * width /\ r 1 * width < 9223372036854775808 /\
    (?u h0 w d m v e.
      unmap_done both slot s prior answer R W (UPDATE (unmap_args r ptr (r 1 * width)) selector remove) h finish
        u h0 w d m v e U V t /\
      load 8 (memory t) (s + 8) = (if prior = 0 then e else prior) /\
      page_head (PageBlock ptr (r 1 * width) S) (u 0) (u 1) /\
      page_unmap ptr (r 1 * width) R W h e m U V /\
      page_book S (page_failed ptr (r 1 * width) e L) A B U V)));

theorem settle_unmap_edge: !op both slot s ptr prior selector remove ring ask grant answer S L A B R W r z c h a b width finish t.
  (selector = 8 \/ selector = 16) ==> page_book (page_pending ptr (r 1) width S) L A B R W ==>
  unmap_edge both slot s ptr prior selector remove ring ask grant answer R W r z c h a b width op finish t ==>
  visits ring (ready_request ask grant answer) grant answer R W t
    (unmap_settled both slot s ptr prior selector remove answer S L A B R W r z c h a b width finish) /\
  (?U V y. unmap_settled both slot s ptr prior selector remove answer S L A B R W r z c h a b width finish U V y)
proof
  intro; unfold_at h3 [unmap_edge_def]; cases h3
  { simp_at h2 [page_pending_def, h3]; apply settle_now; unfold [unmap_settled_def]
    split { rewrite [h4, stack_top_def] }; split { rewrite [h4, place_of_def] }
    left; conjs >> { assumption | simp } }
  { have some "~(r 1 = 0)" { arith }
    simp_at h2 [page_pending_def, some]
    apply settle_transaction "unmap_done both slot s prior answer R W (UPDATE (unmap_args r ptr (r 1 * width)) selector remove) h finish" "op + 4" { assumption }
    intro
    have done "stack_top t' = r 31 /\ place_of t' = finish /\ load 8 (memory t') (s + 8) = (if prior = 0 then e else prior) /\ page_head (PageBlock ptr (r 1 * width) S) (r' 0) (r' 1) /\ page_unmap ptr (r 1 * width) R W h e m U V /\ page_book S (page_failed ptr (r 1 * width) e L) A B U V"
    { apply settle_unmap_done "both" "slot" "s" "prior" "answer" "S" "L" "A" "B" "R" "W" "UPDATE (unmap_args r ptr (r 1 * width)) selector remove" "h" "ptr" "r 1 * width" "r 31" "finish" "r'" "h'" "w" "d" "m" "v"
      { assumption }
      { cases h1 >> simp [unmap_args_def, UPDATE_def] }
      { cases h1 >> simp [unmap_args_def, UPDATE_def] }
      { cases h1 >> simp [unmap_args_def, UPDATE_def] }
      { assumption } }
    cases done; unfold [unmap_settled_def]; split { assumption }; split { assumption }
    right; conjs { assumption } { assumption } { assumption }
    exists "r'" "h'" "w" "d" "m" "v" "e"; conjs >> assumption }
qed

theorem page_frame_apart: !S L A B R W ptr bytes sp wide.
  page_book (PageBlock ptr bytes S) L A B R W ==>
  permits A sp wide ==> separate sp wide ptr bytes
proof
  intro; unfold_at h1 [page_book_def]
  have top "page_has (PageBlock ptr bytes S) ptr bytes" { simp [page_has_def] }
  use page_live "PageBlock ptr bytes S" "page_rights L A" "page_rights L B" "R" "W" "ptr" "bytes"
  have apart "separate ptr bytes sp wide"
  { apply usable_separate "A" "A" "A" { apply page_clear_base "L"; assumption }
    unfold [usable_def]; intro
    have here "A x" { apply permitted "A" "sp" "wide" { assumption } { unfold [byte_in_def]; split >> assumption } }
    conjs >> assumption }
  unfold_at apart [separate_def]; unfold [separate_def]; cases h10 >> arith
qed

define unmap_frame both R W h sp s slot ptr bytes prior =
  unmap_stack both R W h sp s prior /\ sp <= s /\ s + 24 <= sp + slot /\
  sp + slot + 8 < WORD /\ permits R (sp + slot) 8 /\ load 8 h (sp + slot) = ptr /\
  separate sp (slot + 8) ptr bytes;

theorem unmap_from_book: !S L A B both owns R W h sp s slot ptr bytes prior.
  page_book (PageBlock ptr bytes S) L A B R W ==> owns ptr bytes ==>
  unmap_frame both R W h sp s slot ptr bytes prior ==>
  unmap_input both owns R W h sp s slot ptr bytes prior
proof
  intro; unfold_at h1 [page_book_def]; unfold_at h3 [unmap_frame_def]
  have top "page_has (PageBlock ptr bytes S) ptr bytes" { simp [page_has_def] }
  use page_live "PageBlock ptr bytes S" "page_rights L A" "page_rights L B" "R" "W" "ptr" "bytes"
  unfold [unmap_input_def]; conjs >> assumption
qed

define settled_pair selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image =
  !base len owns R W r z c p h a b.
    aligned p ==> loaded image h p ==> base <= p ==> p + extent image <= base + len ==>
    base + len < WORD ==> untouched W base (base + len) ==> count_access stack data R r ==>
    ((!S A B. page_ledger S A B R W ==> unmap_write both W (r 31) (r 31 + DIFF status 8) ==>
      visits ring (ready_request (page_request selector create flags remove owns) (page_change selector create base len) answer) (page_change selector create base len)
        answer R W (Mach r z c (p + first) h a b)
        (map_settled both status selector create flags base len answer S A B R W (count_set stack data r h) h
          cap width (p + start + span) (p + last + tail + 12) (p + last + full)) /\
      (?U V t. map_settled both status selector create flags base len answer S A B R W (count_set stack data r h) h
          cap width (p + start + span) (p + last + tail + 12) (p + last + full) U V t)) /\
     (!ptr prior S L A B. count_operand stack data r h < cap ==>
       page_book (page_pending ptr (count_operand stack data r h) width S) L A B R W ==>
       (0 < count_operand stack data r h ==>
         owns ptr (count_operand stack data r h * width) /\
         unmap_frame both R W h (r 31) (r 31 + DIFF status 8) slot ptr (count_operand stack data r h * width) prior) ==>
       visits ring (ready_request (page_request selector create flags remove owns) (page_change selector create base len) answer) (page_change selector create base len)
         answer R W (Mach r z c (p + drop) h a b)
         (unmap_settled both slot (r 31 + DIFF status 8) ptr prior selector remove answer S L A B R W
           (count_set stack data r h) z c h a b width (p + last + full)) /\
       (?U V t. unmap_settled both slot (r 31 + DIFF status 8) ptr prior selector remove answer S L A B R W
           (count_set stack data r h) z c h a b width (p + last + full) U V t)));

theorem settle_pair: !selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image.
  (selector = 8 \/ selector = 16) ==> map_answers answer ==>
  page_pair selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image ==>
  settled_pair selector create flags remove ring answer stack data width cap slot status both first start gate span drop last lift tail full image
proof
  intro; unfold_at h3 [page_pair_def]; unfold [settled_pair_def]; intro
  use h3 "base" "len" "owns" "R" "W" "r" "z" "c" "p" "h" "a" "b"
  split
  { intro
    apply settle_at "map_progress both status selector create flags ring (page_request selector create flags remove owns) (page_change selector create base len) answer R W (count_set stack data r h) h cap width (p + start + gate) (p + start + span) (p + last + tail + 12) (p + last + full)"
    { apply h11; assumption }
    intro; apply settle_map_progress "p + start + gate" >> assumption }
  { intro
    have n "count_set stack data r h 1 = count_operand stack data r h" { simp [count_set_def, UPDATE_def] }
    have book "page_book (page_pending ptr (count_set stack data r h 1) width S) L A B R W"
    { rewrite [n]; assumption }
    apply settle_at "unmap_edge both slot (r 31 + DIFF status 8) ptr prior selector remove ring (page_request selector create flags remove owns) (page_change selector create base len) answer R W (count_set stack data r h) z c h a b width (p + last + lift) (p + last + full)"
    { apply h12 "ptr" "prior" { assumption }
      intro; use h15
      have some "~(count_operand stack data r h = 0)" { arith }
      simp_at h14 [page_pending_def, some]
      apply unmap_from_book "S" "L" "A" "B" >> assumption }
    { intro; apply settle_unmap_edge "p + last + lift" >> assumption } }
qed

theorem unmap_summary: !both slot s ptr prior selector remove answer S L A B R W r z c h a b width finish U V t.
  (selector = 8 \/ selector = 16) ==> load 8 h (s + 8) = prior ==>
  unmap_settled both slot s ptr prior selector remove answer S L A B R W r z c h a b width finish U V t ==>
  stack_top t = r 31 /\ place_of t = finish /\
  (?e. e < WORD /\ load 8 (memory t) (s + 8) = (if prior = 0 then e else prior) /\
       page_book S (page_failed ptr (r 1 * width) e L) A B U V /\
       ((r 1 = 0 /\ e = 0 /\ U = R /\ V = W /\ memory t = h) \/
        (0 < r 1 /\ ?m. page_unmap ptr (r 1 * width) R W h e m U V /\
          unmap_saved (r 31) slot R W h U V m /\ memory t = release_memory both m s prior e)))
proof
  intro; unfold_at h3 [unmap_settled_def]; split { assumption }; split { assumption }
  cases h5
  { exists "0"; split { simp [WORD_def] }
    split { rewrite [h9, memory_def, h2]; cases "prior = 0" >> simp }
    split { have none "page_failed ptr (r 1 * width) 0 L = L" { simp [page_failed_def] }; rewrite [none]; assumption }
    left; conjs >> { assumption | simp | rewrite [h9, memory_def] } }
  { unfold_at h8 [unmap_done_def]
    have sp "u 31 = r 31" { rewrite [h8]; cases h1 >> simp [unmap_args_def, UPDATE_def] }
    exists "e"; split { assumption }; split { assumption }; split { assumption }
    right; split { assumption }; exists "m"; conjs
    { assumption }
    { unfold_at h19 [sp, h13]; assumption }
    { rewrite [h22, memory_def] } }
qed

theorem map_reply_zeroed: !both s selector create base len answer R W req h0 ok bad finish u h w d m v e U V t bytes.
  req selector = create ==> req 1 = bytes ==> e = 0 ==>
  map_reply both s (page_change selector create base len) answer R W req h0 ok bad finish u h w d m v e U V t ==>
  separate base len v bytes /\ (!x. byte_in v bytes x ==> m x = 0)
proof
  intro; unfold_at h4 [map_reply_def]; unfold_at h4 [page_exit_def, page_done_def]
  unfold_at h7 [page_change_def, h4, h2]; cases h7 >> { absurd | { split >> assumption } }
qed

theorem map_summary: !both status selector create flags base len answer S A B R W r h cap width ok bad finish U V t.
  (selector = 8 \/ selector = 16) ==> 0 < cap ==>
  map_settled both status selector create flags base len answer S A B R W r h cap width ok bad finish U V t ==>
  stack_top t = r 31 /\
  ((r 1 < cap /\ ?u z c a b. t = Mach u z c ok (memory t) a b /\
    page_ledger (page_pending (u 0) (r 1) width S) A B U V /\
    ((r 1 = 0 /\ u 0 = 0 /\ U = R /\ V = W /\ memory t = h) \/
     (0 < r 1 /\ grant_region (u 0) (r 1 * width) R W h (memory t) U V /\
       separate base len (u 0) (r 1 * width) /\ (!x. byte_in (u 0) (r 1 * width) x ==> memory t x = 0)))) \/
   (0 < r 1 /\ place_of t = finish /\ U = R /\ V = W /\ page_ledger S A B U V /\
    ?e. 0 < e /\ e < WORD /\ (cap <= r 1 ==> e = 12) /\
        load 8 (memory t) (r 31 + DIFF status 8 + 8) = e /\
        memory t = release_record both h (r 31 + DIFF status 8) e))
proof
  intro; unfold_at h3 [map_settled_def]; split { assumption }; cases h4
  { right; split { arith }; split { rewrite [h9, place_of_def] }
    split { assumption }; split { assumption }; split { assumption }
    exists "12"; conjs >> { assumption | simp [WORD_def] | rewrite [h9, memory_def] } }
  { left; split { arith }; exists "page_ready r cap 0" "F" "F" "a" "b"
    split { rewrite [h8, memory_def] }
    have none "page_pending (page_ready r cap 0 0) (r 1) width S = S" { simp [page_pending_def] }
    split { rewrite [none]; assumption }
    left; conjs >> { assumption | simp [page_ready_def, UPDATE_def] | rewrite [h8, memory_def] } }
  { unfold_at h9 [map_decision_def]; cases h9
    { left; split { assumption }; exists "UPDATE w 7 e" "z" "c" "a" "b"
      have yes "~(r 1 = 0)" { arith }
      have result "UPDATE w 7 e 0 = v" { simp [UPDATE_def] }
      have pending "page_pending v (r 1) width S = PageBlock v (r 1 * width) S" { simp [page_pending_def] }
      split { rewrite [h13, memory_def] }
      split { rewrite [result, pending]; assumption }
      right; rewrite [result, h13, memory_def]; split { assumption }; split { assumption }
      apply map_reply_zeroed "both" "r 31 + DIFF status 8" "selector" "create" "base" "len" "answer" "R" "W" "UPDATE (map_configured r cap (r 1 * width) flags) selector create" "h" "ok" "bad" "finish" "u" "h0" "w" "d" "m" "v" "e" "U" "V" "t"
      { simp [UPDATE_def] }
      { cases h1 >> simp [map_configured_def, map_flags_def, page_ready_def, UPDATE_def] }
      { assumption } { assumption } }
    { right; split { assumption }; split { rewrite [h17, place_of_def] }
      split { assumption }; split { assumption }; split { assumption }
      exists "e"; conjs { arith } { assumption } { intro; arith } { assumption }
      { rewrite [h17, memory_def] } } }
qed
