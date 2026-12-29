define page_buffer depth sp ptr bytes R W h =
  bytes < 9223372036854775808 /\ ordinary ptr bytes h /\ permits R ptr bytes /\ permits W ptr bytes /\
  separate ptr bytes sp depth /\ (!x. byte_in ptr bytes x ==> h x = 0);

theorem buffer_away: !ptr bytes sp depth R.
  clear R ptr bytes ==> permits R sp depth ==> separate ptr bytes sp depth
proof
  intro; apply usable_separate "R" "R" "R" { assumption }
  unfold [usable_def]; intro
  have here "R x" { apply permitted "R" "sp" "depth" { assumption } { unfold [byte_in_def]; split >> assumption } }
  conjs >> assumption
qed

theorem buffer_grant: !ptr bytes sp depth R W h X Y g.
  permits R sp depth ==> bytes < 9223372036854775808 ==>
  scope_offer bytes ptr R W h X Y g ==> page_buffer depth sp ptr bytes X Y g
proof
  intro; unfold_at h3 [scope_offer_def]; unfold [page_buffer_def]; cases h3
  { rewrite [h3, h4]; simp [WORD_def, ordinary_def, permits_def, separate_def, byte_in_def] >> { intro; arith } }
  use grant_region_permits "ptr" "bytes" "R" "W" "h" "g" "X" "Y"
  unfold_at h4 [grant_region_def]; conjs >> { assumption | { apply buffer_away "ptr" "bytes" "sp" "depth" "R" >> assumption } }
qed

theorem buffer_store: !depth sp ptr bytes R W g slot.
  page_buffer depth sp ptr bytes R W g ==> slot + 8 <= depth ==>
  page_buffer depth sp ptr bytes R W (store 8 g (sp + slot) ptr)
proof
  intro; unfold_at h1 [page_buffer_def]
  have kept "!x. byte_in ptr bytes x ==> store 8 g (sp + slot) ptr x = 0"
  { intro; use h7 "x"
    have same "store 8 g (sp + slot) ptr x = g x"
    { apply store_outside; unfold_at h8 [byte_in_def]; unfold_at h6 [separate_def]; cases h6 >> arith }
    rewrite [same]; assumption }
  unfold [page_buffer_def]; conjs { assumption }
  { unfold_at h3 [ordinary_def]; unfold [ordinary_def]; split { assumption }
    intro; have at "byte_in ptr bytes (ptr + i)" { unfold [byte_in_def]; split >> arith }
    use kept "ptr + i"; arith }
  { assumption } { assumption } { assumption } { assumption }
qed

theorem buffer_at_entry: !read stack data image p sp depth out inputs slot A B r h S R W m.
  slot = out + 24 + inputs * 8 ==> slot + 8 <= depth ==> count_source stack data out inputs read ==>
  frame_inputs image p sp depth out inputs slot A B r h ==>
  inside_page stack data 1 9223372036854775808 slot (entry_save depth out inputs A B r h) sp S R W m ==>
  page_buffer depth sp (load 8 m (sp + slot)) (read r) R W m
proof
  intro; unfold_at h5 [inside_page_def]
  have saved "saved_counts depth out inputs sp r R' W' h'"
  { apply counts_from_entry "image" "p" "sp" "depth" "out" "inputs" "slot" "A" "B" "r" "h" "S'" >> assumption }
  unfold_at saved [saved_counts_def]; unfold_at h3 [count_source_def]
  have count "read r = n" { use h3 "sp" "r" "h'"; arith }
  have one "n * 1 = n" { arith }; unfold_at h8 [one]
  have space "frame_space sp depth out slot" { rewrite [h1]; assumption }
  use offer_access "sp" "depth" "n" "ptr" "R'" "W'" "h'" "R" "W" "g"
  use scope_new "sp" "out" "slot" "depth" "n" "ptr" "R'" "W'" "h'" "R" "W" "g"
  rewrite [h10, count, h18]; apply buffer_store
  { apply buffer_grant "ptr" "n" "sp" "depth" "R'" "W'" "h'" >> assumption }
  { assumption }
qed

define buffer_inputs depth inputs slot read admits R W (r:num -> num) h =
  MOD (r 31) 16 = 0 /\ r 31 + depth < WORD /\ slot + 8 <= depth /\ permits R (r 31 + slot) 8 /\
  (!i. i < inputs ==> r i < WORD) /\
  page_buffer depth (r 31) (load 8 h (r 31 + slot)) (read r) R W h /\
  admits R W (UPDATE r inputs (load 8 h (r 31 + slot))) h;

define buffer_agreement inputs ptr effect r h m status =
  !s t. (!i. i < inputs ==> s i = r i) ==>
    (effect (UPDATE s inputs ptr) h t <=> observed t 16 (UPDATE s inputs ptr) status m);

define buffer_output inputs slot read effect r h t =
  ?v m. observed t 16 r v m /\ v < WORD /\
    framed (byte_in (load 8 h (r 31 + slot)) (read r)) h m /\
    buffer_agreement inputs (load 8 h (r 31 + slot)) effect r h m v;

define buffer_reply depth inputs slot read effect r sp (S:page_stack) R W h m value status =
  value = 0 /\
  page_buffer depth sp (load 8 h (sp + slot)) (read r) R W h /\
  framed (byte_in (load 8 h (sp + slot)) (read r)) h m /\
  buffer_agreement inputs (load 8 h (sp + slot)) effect r h m status;

define buffer_contract inputs read admits =
  (!(r:num -> num) (s:num -> num). (!i. i < inputs ==> s i = r i) ==> read s = read r) /\
  (!depth sp ptr R W (r:num -> num) h.
    (!i. i < inputs ==> r i < WORD) ==> page_buffer depth sp ptr (read r) R W h ==>
    admits R W (UPDATE r inputs ptr) h);

theorem buffer_ready: !stack data image p sp depth out inputs slot fence resume A B r h S R W u m read admits.
  slot = out + 24 + inputs * 8 ==> slot + 8 <= depth ==> count_source stack data out inputs read ==>
  buffer_contract inputs read admits ==> frame_inputs image p sp depth out inputs slot A B r h ==>
  page_call_ready image p sp depth out inputs fence resume A B
    (inside_page stack data 1 9223372036854775808 slot (entry_save depth out inputs A B r h)) S R W u m ==>
  buffer_inputs depth inputs slot read admits R W u m /\
  (!i. i < inputs ==> u i = r i) /\ read u = read r
proof
  intro
  have kept "page_inputs_kept depth out inputs (scope_inputs stack data 1 9223372036854775808 slot (\entry. entry))"
  { apply page_inputs_step { arith } { assumption } { apply page_inputs_first } }
  have words "!i. i < inputs ==> u i = r i /\ u i < WORD"
  { apply page_input_words "slot" "scope_inputs stack data 1 9223372036854775808 slot (\entry. entry)" "image" "p" "sp" "depth" "out" "inputs" "fence" "resume" "A" "B" "r" "h" "S" "R" "W" "u" "m" >> { assumption | { unfold [scope_inputs_def]; assumption } } }
  have agree "!i. i < inputs ==> u i = r i" { intro; use words "i"; assumption }
  have small "!i. i < inputs ==> u i < WORD" { intro; use words "i"; assumption }
  unfold_at h4 [buffer_contract_def]
  have amount "read u = read r" { apply h4; assumption }
  unfold_at h6 [page_call_ready_def]
  have buf "page_buffer depth (u 31) (load 8 m (u 31 + slot)) (read u) R W m"
  { rewrite [h11, amount]
    apply buffer_at_entry "read" "stack" "data" "image" "p" "sp" "depth" "out" "inputs" "slot" "A" "B" "r" "h" "S" >> assumption }
  split
  { unfold [buffer_inputs_def]; unfold_at h6 [scope_ok_def, frame_space_def]
    conjs { rewrite [h11]; assumption } { rewrite [h11]; assumption } { assumption }
    { rewrite [h11]; apply frame_slot "depth" >> assumption }
    { assumption } { assumption } { apply h7 "depth" "u 31" >> assumption } }
  split >> assumption
qed

theorem buffer_stack: !depth ptr bytes sp i h m.
  i + 8 <= depth ==> separate ptr bytes sp depth ==> framed (byte_in ptr bytes) h m ==>
  load 8 m (sp + i) = load 8 h (sp + i)
proof
  intro; apply load_same; intro
  have stack "byte_in sp depth j" { unfold [byte_in_def]; split >> arith }
  apply frame_at "byte_in ptr bytes" { assumption }
  intro; have different "~(j = j)" { apply separate_points "ptr" "bytes" "sp" "depth" >> assumption }
  arith
qed

theorem buffer_saved: !depth ptr bytes R W sp out fence h m.
  out + 24 <= fence ==> fence <= depth ==> page_buffer depth sp ptr bytes R W h ==>
  framed (byte_in ptr bytes) h m ==> frame_words sp out fence h m
proof
  intro; unfold_at h3 [page_buffer_def]; unfold [frame_words_def]; intro
  apply buffer_stack "depth" "ptr" "bytes" { cases h10 >> arith } { assumption } { assumption }
qed

theorem buffer_pointer: !d slot depth sp ptr bytes q h f R W r z c p m a b result.
  f p = Ldrx d slot ==> WADD p 4 = q ==> r 31 = sp ==> ptr = load 8 h (sp + slot) ==>
  MOD sp 16 = 0 ==> sp + depth < WORD ==> slot + 8 <= depth ==> permits R (sp + slot) 8 ==>
  separate ptr bytes sp depth ==> live (byte_in ptr bytes) h m ==>
  returns f R W (Mach (UPDATE r d ptr) z c q m a b) result ==>
  returns f R W (Mach r z c p m a b) result
proof
  intro
  have ok "(MOD sp 16 = 0 /\ sp + slot + 8 < WORD /\ (!j. j < 8 ==> R (sp + slot + j))) = T"
  { unfold_at h8 [permits_def]; simp >> arith }
  have actual "load 8 m (sp + slot) = ptr"
  { rewrite [h4]; unfold_at h10 [live_def]; apply buffer_stack "depth" "ptr" "bytes" >> assumption }
  apply enter "Ldrx d slot" { assumption }
  rewrite [go_def, h3, ok, select_yes, actual, h2]; assumption
qed

theorem buffer_done: !depth inputs slot read effect r sp out fence S R W u h admits x z c q m a b.
  out + 24 <= fence ==> fence <= depth ==> u 31 = sp ==> (!i. i < inputs ==> u i = r i) ==>
  read u = read r ==> buffer_inputs depth inputs slot read admits R W u h ==>
  buffer_output inputs slot read effect u h (Mach x z c q m a b) ==>
  page_call_result sp out fence F S R W u h (buffer_reply depth inputs slot read effect r) x q m
proof
  intro; unfold_at h7 [buffer_output_def]
  have kept "16 <= 31" { arith }
  use page_observed_regs "16" "u" "v" "m'" "x" "z" "c" "q" "m" "a" "b"
  unfold_at h6 [buffer_inputs_def]
  unfold_at h19 [h3,h5]; unfold_at h9 [h3,h5]; unfold_at h10 [h3]
  unfold [page_call_result_def]; conjs
  { assumption } { assumption } { arith } { simp }
  { rewrite [h14]
    apply buffer_saved "depth" "load 8 h (sp + slot)" "read r" "R" "W" "sp" "out" "fence" "h" "m'" >> assumption }
  simp [buffer_reply_def]
  unfold_at h10 [buffer_agreement_def]; unfold [buffer_agreement_def]; intro
  have same "!i. i < inputs ==> s i = u i" { intro; use h4 "i"; use h21 "i"; arith }
  apply h10; assumption
qed

define memory_page selector create flags remove ring answer depth out inputs slot leave read effect image =
  !p sp A B r z c h a b.
    frame_inputs image p sp depth out inputs slot A B r h ==>
    executes ring (page_request selector create flags remove (owned_after A B))
      (page_change selector create p (extent image)) answer A B (Mach r z c p h a b)
      (frame_exit depth out inputs F sp A B r h
        (leave (written_result F out (ordinary_result (buffer_reply depth inputs slot read effect r)))));

theorem memory_page_wrap: !suffix admits fence dest resume stack data selector create flags remove ring answer depth out inputs slot leave read effect image.
  suffix_at dest (join suffix End) image ==> aligned dest ==> resume < dest ==>
  conforms (buffer_inputs depth inputs slot read admits) (buffer_output inputs slot read effect) suffix ==>
  slot = out + 24 + inputs * 8 ==> slot + 8 <= depth ==> out + 24 <= fence ==> fence <= depth ==>
  count_source stack data out inputs read ==> buffer_contract inputs read admits ==>
  page_wrapper selector create flags remove ring answer depth out inputs F slot fence dest resume
    (scope_inputs stack data 1 9223372036854775808 slot (\entry. entry)) leave image ==>
  memory_page selector create flags remove ring answer depth out inputs slot leave read effect image
proof
  intro
  have actual "suffix_at dest suffix image"
  { unfold_at h1 [suffix_at_def, grouped_size, extent_def]; unfold [suffix_at_def]; split { arith }
    intro; use h12 "h" "p"; use grouped_load "suffix" "End" "h" "p + dest"; assumption }
  unfold_at h11 [page_wrapper_def]; unfold [memory_page_def]; intro
  apply h11 { assumption } { apply page_environment }
  unfold [scope_inputs_def]
  apply page_call "suffix" "buffer_inputs depth inputs slot read admits" "buffer_output inputs slot read effect"
  { assumption } { assumption } { assumption } { assumption }
  { intro
    use buffer_ready "stack" "data" "image" "p" "sp" "depth" "out" "inputs" "slot" "fence" "resume" "A" "B" "r" "h" "S" "R" "W" "r'" "h'" "read" "admits"
    assumption }
  { intro
    use buffer_ready "stack" "data" "image" "p" "sp" "depth" "out" "inputs" "slot" "fence" "resume" "A" "B" "r" "h" "S" "R" "W" "r'" "h'" "read" "admits"
    unfold_at h13 [page_call_ready_def]
    apply buffer_done "depth" "inputs" "slot" "read" "effect" "r" "sp" "out" "fence" "S" "R" "W" "r'" "h'" "admits" "u" "z" "c" "q" "m" "a" "b" >> assumption }
qed
