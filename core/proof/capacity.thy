define saved_counts depth out inputs sp (r:num -> num) R W h =
  frame_space sp depth out (out + 24 + inputs * 8) /\ permits R sp depth /\ permits W sp depth /\
  (!i. i < inputs ==> load 8 h (sp + out + 24 + i * 8) = r i);

theorem counts_from_entry: !image p sp depth out inputs slot A B r g S R W h.
  slot = out + 24 + inputs * 8 ==>
  frame_inputs image p sp depth out inputs slot A B r g ==>
  entry_save depth out inputs A B r g sp S R W h ==>
  saved_counts depth out inputs sp r R W h
proof
  intro; unfold_at h2 [frame_inputs_def, scope_ok_def, h1]; unfold_at h3 [entry_save_def]
  unfold [saved_counts_def]; conjs >> { assumption | simp }
qed

theorem offer_access: !sp depth bytes ptr R W h X Y g.
  permits R sp depth ==> permits W sp depth ==> scope_offer bytes ptr R W h X Y g ==>
  permits X sp depth /\ permits Y sp depth
proof
  intro; unfold_at h3 [scope_offer_def]; cases h3
  { simp }
  { unfold_at h4 [grant_region_def]; rewrite [h8, h9]
    unfold_at h1 [permits_def]; unfold_at h2 [permits_def]
    unfold [permits_def, add_region_def]; split { intro; left; apply h1; assumption } { intro; left; apply h2; assumption } }
qed

theorem counts_after_store: !slot depth out inputs sp r R W h bytes ptr X Y g.
  out + 24 + inputs * 8 <= slot ==> slot + 8 <= depth ==>
  saved_counts depth out inputs sp r R W h ==> scope_offer bytes ptr R W h X Y g ==>
  saved_counts depth out inputs sp r X Y (store 8 g (sp + slot) ptr)
proof
  intro; unfold_at h3 [saved_counts_def]
  have room "frame_space sp depth out slot"
  { unfold_at h3 [frame_space_def]; unfold [frame_space_def]; conjs >> { assumption | arith } }
  use offer_access "sp" "depth" "bytes" "ptr" "R" "W" "h" "X" "Y" "g"
  use scope_new "sp" "out" "slot" "depth" "bytes" "ptr" "R" "W" "h" "X" "Y" "g"
  unfold [saved_counts_def]; conjs { assumption } { assumption } { assumption }
  intro
  have at "sp + out + 24 + i * 8 = sp + (out + 24 + i * 8)" { arith }
  have held "load 8 (store 8 g (sp + slot) ptr) (sp + (out + 24 + i * 8)) = load 8 h (sp + (out + 24 + i * 8))"
  { apply frame_local "sp" "out" "slot" >> { assumption | arith } }
  use h7 "i"; unfold_at h14 [at]; rewrite [at, held]; assumption
qed

define count_source stack data out inputs read =
  !sp (r:num -> num) h. (!i. i < inputs ==> load 8 h (sp + out + 24 + i * 8) = r i) ==>
    local_count stack data sp h = read r;

theorem literal_source: !data out inputs. count_source F data out inputs (\r. data)
proof simp [count_source_def, local_count_def] qed

theorem argument_source: !i data out inputs.
  i < inputs ==> data = out + 24 + i * 8 ==> count_source T data out inputs (\r. r i)
proof
  unfold [count_source_def]; intro
  have at "sp + data = sp + out + 24 + i * 8" { arith }
  use h3 "i"; rewrite [local_count_def, at]; simp
qed

define tracks_counts depth out inputs sp r entry =
  !(S:page_stack) R W h. entry sp S R W h ==> saved_counts depth out inputs sp r R W h;

theorem tracks_inside: !read stack data width cap slot depth out inputs sp r entry S R W h.
  out + 24 + inputs * 8 <= slot ==> slot + 8 <= depth ==>
  count_source stack data out inputs read ==> tracks_counts depth out inputs sp r entry ==>
  inside_page stack data width cap slot entry sp S R W h ==>
  saved_counts depth out inputs sp r R W h /\ read r < cap
proof
  intro; unfold_at h5 [inside_page_def]; unfold_at h4 [tracks_counts_def]
  have held "saved_counts depth out inputs sp r R' W' h'" { apply h4 "S'" >> assumption }
  split
  { rewrite [h10]; apply counts_after_store "slot" "depth" "out" "inputs" "sp" "r" "R'" "W'" "h'" "n * width" >> assumption }
  { unfold_at held [saved_counts_def]; unfold_at h3 [count_source_def]
    use h3 "sp" "r" "h'"; arith }
qed

define failed_result both s m =
  0 < load 8 m (s + 8) /\ (both ==> load 8 m (s + 16) = 0);

theorem failed_record: !both s h e.
  0 < e ==> e < WORD ==> failed_result both s (release_record both h s e)
proof
  intro; use recorded_error "both" "h" "s" "e"
  unfold [failed_result_def]; split { rewrite [h3]; assumption }
  intro
  have cleared "load 8 (store 8 (store 8 h (s + 8) e) (s + 16) 0) (s + 16) = 0"
  { apply store_load_same { arith } { simp [octet_limit_word, WORD_def] } }
  simp [release_record_def, cleared]
qed

theorem failed_release: !both s h bytes ptr R W e U V m.
  failed_result both s h ==>
  scope_release bytes ptr (load 8 h (s + 8)) both s R W h e U V m ==>
  failed_result both s m
proof
  intro; unfold_at h1 [failed_result_def]; unfold_at h2 [scope_release_def]
  have prior "~(load 8 h (s + 8) = 0)" { arith }
  unfold [failed_result_def]; split { simp [prior] }
  intro; use h3; use h5; cases "e = 0" >> simp [prior]
qed

define no_page_body (sp:num) (S:page_stack) (R:num -> bool) (W:num -> bool) (h:num -> num)
  (L:page_stack) (U:num -> bool) (V:num -> bool) (m:num -> num) (value:num) (status:num) = F;

define at_capacity cap count = cap <= count;

define capacity_rule depth out inputs both enter leave exceeds =
  (!sp r entry. tracks_counts depth out inputs sp r entry ==>
    (!(S:page_stack) (R:num -> bool) (W:num -> bool) (h:num -> num). enter entry sp S R W h ==> ~exceeds r /\ (?K X Y g. entry sp K X Y g))) /\
  (!sp (S:page_stack) (R:num -> bool) (W:num -> bool) (h:num -> num) (L:page_stack) (U:num -> bool) (V:num -> bool) m.
    leave (written_result both out no_page_body) sp S R W h L U V m ==>
    failed_result both (sp + out) m);

theorem capacity_alone: !depth out inputs both.
  capacity_rule depth out inputs both (\entry. entry) (\effect. effect) (\r. F)
proof
  unfold [capacity_rule_def]; intro; split
  { intro; split { simp }; exists "S" "R" "W" "h"; assumption }
  intro; unfold_at h1 [written_result_def, no_page_body_def]; absurd
qed

theorem capacity_step: !read below stack data width cap slot depth out inputs both enter leave exceeds.
  out + 24 + inputs * 8 <= slot ==> slot + 8 <= depth ==>
  count_source stack data out inputs read ==>
  (!r. exceeds r <=> cap <= read r \/ below r) ==>
  capacity_rule depth out inputs both enter leave below ==>
  capacity_rule depth out inputs both (scope_inputs stack data width cap slot enter)
    (scope_outputs both stack data width cap slot out leave) exceeds
proof
  intro; unfold_at h5 [capacity_rule_def]; unfold [capacity_rule_def]; split
  { intro; unfold_at h8 [scope_inputs_def]
    have tracked "tracks_counts depth out inputs sp r (inside_page stack data width cap slot entry)"
    { unfold [tracks_counts_def]; intro
      use tracks_inside "read" "stack" "data" "width" "cap" "slot" "depth" "out" "inputs" "sp" "r" "entry" "S'" "R'" "W'" "h'"
      assumption }
    use h5 "sp" "r" "inside_page stack data width cap slot entry"
    use h9 "S" "R" "W" "h"
    use tracks_inside "read" "stack" "data" "width" "cap" "slot" "depth" "out" "inputs" "sp" "r" "entry" "K" "X" "Y" "g"
    split { rewrite [h4]; intro; cases h14 >> { absurd | arith } }
    unfold_at h11 [inside_page_def]; exists "S'" "R'" "W'" "h'"; assumption }
  { intro; unfold_at h7 [scope_outputs_def, around_page_def]; cases h8
    { rewrite [h15]; apply failed_record >> assumption }
    { have failed "failed_result both (sp + out) f"
      { apply h6 "sp" "page_pending ptr n width S" "X" "Y" "store 8 g (sp + slot) ptr" "K" "D" "E" "f"; assumption }
      apply failed_release "both" "sp + out" "f" "n * width" "ptr" "D" "E" "e" "U" "V" >> assumption } }
qed

define rejected_count both t =
  ?u z c pc m a b. t = Mach u z c pc m a b /\ 0 < u (if both then 1 else 0) /\ (both ==> u 0 = 0);

theorem capacity_exit: !enter exceeds depth out inputs both leave sp A B r h U V t.
  capacity_rule depth out inputs both enter leave exceeds ==>
  frame_exit depth out inputs both sp A B r h
    (leave (written_result both out no_page_body)) U V t ==>
  rejected_count both t
proof
  intro; unfold_at h1 [capacity_rule_def]; unfold_at h2 [frame_exit_def]
  use h3 "sp" "NoPages" "A" "B" "g" "L" "U" "V" "m"
  unfold_at h14 [failed_result_def]
  unfold [rejected_count_def]; exists "u" "z" "c" "r 30" "m" "a" "b"
  split { assumption }; split { rewrite [h10]; assumption }
  intro; use h11; use h15; simp
qed

theorem capacity_body: !leave exceeds slot image p sp depth out inputs both fence dest resume A B ring request change reply enter r h.
  slot = out + 24 + inputs * 8 ==>
  capacity_rule depth out inputs both enter leave exceeds ==>
  frame_inputs image p sp depth out inputs slot A B r h ==> exceeds r ==>
  body_effect image p sp depth out inputs both fence dest resume A B ring request change reply
    (enter (entry_save depth out inputs A B r h)) no_page_body
proof
  intro; unfold_at h2 [capacity_rule_def]
  have held "tracks_counts depth out inputs sp r (entry_save depth out inputs A B r h)"
  { unfold [tracks_counts_def]; intro
    apply counts_from_entry "image" "p" "sp" "depth" "out" "inputs" "slot" "A" "B" "r" "h" "S" >> assumption }
  use h2 "sp" "r" "entry_save depth out inputs A B r h"
  unfold [body_effect_def]; intro; use h6 "S" "R" "W" "h'"; absurd
qed

define page_capacity selector create flags remove ring answer depth out inputs both slot leave exceeds image =
  !p sp A B r z c h a b.
    frame_inputs image p sp depth out inputs slot A B r h ==> exceeds r ==>
    executes ring (page_request selector create flags remove (owned_after A B))
      (page_change selector create p (extent image)) answer A B (Mach r z c p h a b)
      (\U V t. frame_exit depth out inputs both sp A B r h
        (leave (written_result both out no_page_body)) U V t /\
        rejected_count both t);

theorem capacity_wrap: !fence dest resume enter selector create flags remove ring answer depth out inputs both slot leave exceeds image.
  slot = out + 24 + inputs * 8 ==>
  capacity_rule depth out inputs both enter leave exceeds ==>
  page_wrapper selector create flags remove ring answer depth out inputs both slot fence dest resume enter leave image ==>
  page_capacity selector create flags remove ring answer depth out inputs both slot leave exceeds image
proof
  intro; unfold [page_capacity_def]; intro
  apply executes_intro
  apply passage_follow "frame_exit depth out inputs both sp A B r h (leave (written_result both out no_page_body))"
  { have body "body_effect image p sp depth out inputs both fence dest resume A B ring (page_request selector create flags remove (owned_after A B)) (page_change selector create p (extent image)) answer (enter (entry_save depth out inputs A B r h)) no_page_body"
    { apply capacity_body "leave" "exceeds" "slot" >> assumption }
    use page_environment "selector" "create" "flags" "remove" "ring" "answer" "A" "B" "p" "extent image"
    unfold_at h3 [page_wrapper_def]
    use h3 "p" "sp" "A" "B" "r" "z" "c" "h" "a" "b" "page_request selector create flags remove (owned_after A B)" "page_change selector create p (extent image)" "answer" "no_page_body"
    unfold_at h7 [executes_def]; assumption }
  intro; apply passage_now { assumption }
  apply capacity_exit "enter" "exceeds" "depth" "out" "inputs" "both" "leave" "sp" "A" "B" "r" "h" "U" "V" >> assumption
qed
