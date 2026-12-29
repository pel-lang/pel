define passage ring ask grant answer R W s P =
  visits ring (ready_request ask grant answer) grant answer R W s P /\ (?U V t. P U V t);

define page_possible ring ask grant answer R W s (P:(num -> bool) -> (num -> bool) -> mach -> bool) =
  !X. (!A B t. P A B t ==> X A B t) ==>
    (!A B t u. runs A B t u ==> X A B u ==> X A B t) ==>
    (!A B (r:num -> num) z c p (h:num -> num) nf vf w v e y d m a b U V.
      rings ring h p ==> ask A B r h ==> grant A B r h w v e m U V ==> answer r v e w d ==>
      X U V (Mach w y d (p + 4) m a b) ==> X A B (Mach r z c p h nf vf)) ==>
    X R W s;

theorem passage_possible: !ring ask grant answer R W s P.
  passage ring ask grant answer R W s P ==> page_possible ring ask grant answer R W s P
proof
  intro; unfold_at h1 [passage_def]; unfold_at h1 [visits_def]; unfold [page_possible_def]; intro
  apply h1 { assumption } { assumption }
  intro; unfold_at h7 [ready_request_def, responsive_def]
  apply h5 "A" "B" "r" "z" "c" "p" "h" "nf" "vf" "w" "v" "e" "F" "d" "m" "F" "F" "U'" "V'"
  { assumption } { assumption } { assumption } { assumption }
  apply h8 "w" "v" "e" >> assumption
qed

theorem passage_now: !ring ask grant answer R W s P.
  P R W s ==> passage ring ask grant answer R W s P
proof
  intro; unfold [passage_def]; apply settle_now; assumption
qed

theorem passage_at: !Q ring ask grant answer R W s P.
  at_state R W s Q ==>
  (!t. Q t ==> passage ring ask grant answer R W t P) ==>
  passage ring ask grant answer R W s P
proof
  intro; unfold_at h2 [passage_def]; unfold [passage_def]; apply settle_at "Q" >> assumption
qed

theorem passage_follow: !Q ring ask grant answer R W s P.
  passage ring ask grant answer R W s Q ==>
  (!U V t. Q U V t ==> passage ring ask grant answer U V t P) ==>
  passage ring ask grant answer R W s P
proof
  intro; unfold_at h1 [passage_def]; unfold [passage_def]; split
  { apply visits_follow "Q" { assumption }
    intro; use h2 "A" "B" "t'"; unfold_at h5 [passage_def]; assumption }
  { use h2 "U" "V" "t"; unfold_at h4 [passage_def]
    exists "U'" "V'" "t'"; assumption }
qed

define scope_ok image p sp depth out fence A B =
  frame_space sp depth out fence /\ aligned p /\ p + extent image < WORD /\
  permits A sp depth /\ permits B sp depth;

define scope_back S L A B sp out fence U V h m =
  page_book S L A B U V /\ frame_words sp out fence h m /\
  load 8 m (sp + out + 8) < WORD /\ (load 8 m (sp + out + 8) = 0 ==> L = NoPages);

define scope_end image p finish sp out fence S A B R W h effect U V t =
  stack_top t = sp /\ place_of t = p + finish /\ frame_code image p V (memory t) /\
  (?L. scope_back S L A B sp out fence U V h (memory t) /\ effect sp S R W h L U V (memory t));

define scope_run image p sp depth out fence first finish A B ring ask grant answer entry effect =
  !S R W r z c h a b.
    scope_ok image p sp depth out fence A B ==> r 31 = sp ==> frame_code image p W h ==>
    page_ledger S A B R W ==> entry sp S R W h ==>
    passage ring ask grant answer R W (Mach r z c (p + first) h a b)
      (scope_end image p finish sp out fence S A B R W h effect);

define local_count stack data sp h = if stack then load 8 h (sp + data) else data;

define scope_offer bytes ptr R W h X Y g =
  (bytes = 0 /\ ptr = 0 /\ X = R /\ Y = W /\ g = h) \/
  (0 < bytes /\ grant_region ptr bytes R W h g X Y /\ (!x. byte_in ptr bytes x ==> g x = 0));

define inside_page stack data width cap slot entry sp active X Y f =
  ?S R W h g ptr n. entry sp S R W h /\ n = local_count stack data sp h /\ n < cap /\
    scope_offer (n * width) ptr R W h X Y g /\ active = page_pending ptr n width S /\
    f = store 8 g (sp + slot) ptr;

define scope_release bytes ptr prior both s R W h e U V m =
  e < WORD /\ load 8 m (s + 8) = (if prior = 0 then e else prior) /\
  (both ==> load 8 m (s + 16) = (if e = 0 then load 8 h (s + 16) else if prior = 0 then 0 else load 8 h (s + 16))) /\
  ((bytes = 0 /\ e = 0 /\ U = R /\ V = W /\ m = h) \/
   (0 < bytes /\ ?g. page_unmap ptr bytes R W h e g U V /\ m = release_memory both g s prior e));

define around_page both stack data width cap slot out effect sp S R W h L U V m =
  ?n. n = local_count stack data sp h /\
  ((0 < n /\ L = NoPages /\ U = R /\ V = W /\
    ?e. 0 < e /\ e < WORD /\ (cap <= n ==> e = 12) /\ m = release_record both h (sp + out) e) \/
   (n < cap /\ ?ptr g X Y D E f K e.
      scope_offer (n * width) ptr R W h X Y g /\
      effect sp (page_pending ptr n width S) X Y (store 8 g (sp + slot) ptr) K D E f /\
      scope_release (n * width) ptr (load 8 f (sp + out + 8)) both (sp + out) D E f e U V m /\
      L = page_failed ptr (n * width) e K));

theorem scope_machine: !t sp pc.
  stack_top t = sp ==> place_of t = pc ==>
  ?r z c a b. t = Mach r z c pc (memory t) a b /\ r 31 = sp
proof
  intro; use mach_cases "t"
  exists "x0" "x1" "x2" "x5" "x6"
  unfold_at h1 [h3, stack_top_def]; unfold_at h2 [h3, place_of_def]
  split { rewrite [h3, h2, memory_def] } { assumption }
qed

theorem scope_mark: !stack data sp r h.
  r 31 = sp ==> count_set stack data r h 31 = sp /\
    count_set stack data r h 1 = local_count stack data sp h /\
    count_operand stack data r h = local_count stack data sp h
proof
  intro; simp [count_set_def, count_operand_def, local_count_def, UPDATE_def, h1]
qed

theorem scope_grant_code: !v n R U image p W h m V.
  frame_code image p W h ==> grant_region v n R W h m U V ==>
  separate p (extent image) v n ==> frame_code image p V m
proof
  intro; unfold_at h1 [frame_code_def]
  use grant_region_protected "v" "n" "R" "W" "h" "m" "U" "V" "p" "extent image"
  unfold [frame_code_def]; split { apply loaded_same_bytes "image" "h" >> assumption } { assumption }
qed

theorem scope_new: !sp out slot depth n ptr R W h U V m.
  frame_space sp depth out slot ==> slot + 8 <= depth ==>
  permits R sp depth ==> permits V sp depth ==> scope_offer n ptr R W h U V m ==>
  frame_words sp out slot h (store 8 m (sp + slot) ptr) /\
  load 8 (store 8 m (sp + slot) ptr) (sp + slot) = ptr /\
  framed V m (store 8 m (sp + slot) ptr)
proof
  intro
  have facts "ptr < WORD /\ frame_words sp out slot h m"
  { unfold_at h5 [scope_offer_def]; cases h5
    { split { rewrite [h6]; simp [WORD_def] } { rewrite [h9]; apply frame_identical } }
    { split
      { unfold_at h6 [grant_region_def]; unfold_at h9 [ordinary_def]; arith }
      { apply frame_pages "sp" "out" "slot" "depth" "R" "h" "ptr" "n" "W" "m" "U" "V" >> assumption } } }
  cases facts
  use frame_write "sp" "out" "slot" "depth" "V" "m" "ptr"
  conjs { apply frame_before "m" >> assumption } { assumption } { assumption }
qed

theorem scope_prefix: !sp out slot g f h ptr.
  frame_words sp out slot h (store 8 g (sp + slot) ptr) ==>
  load 8 (store 8 g (sp + slot) ptr) (sp + slot) = ptr ==>
  frame_words sp out (slot + 8) (store 8 g (sp + slot) ptr) f ==>
  out + 24 <= slot ==> frame_words sp out slot h f /\ load 8 f (sp + slot) = ptr
proof
  intro; split
  { apply frame_before "store 8 g (sp + slot) ptr"
    { assumption } { apply frame_shorten "slot + 8" >> { assumption | arith } } }
  { have fit "slot + 8 <= slot + 8" { arith }
    use frame_local "sp" "out" "slot + 8" "store 8 g (sp + slot) ptr" "f" "slot"
    rewrite [h5, h2] }
qed

theorem scope_close: !n width.
  0 < n ==> 0 < width ==> 0 < n * width
proof
  intro; have big "n * 1 <= n * width" { apply arith_le_mul; arith }
  simp_at big []; arith
qed

theorem scope_guard: !S L A B R W sp depth out slot both h ptr n.
  frame_space sp depth out slot ==> slot + 8 <= depth ==> permits A sp depth ==> permits B sp depth ==>
  page_book (PageBlock ptr n S) L A B R W ==>
  load 8 h (sp + slot) = ptr ==> load 8 h (sp + out + 8) < WORD ==>
  unmap_frame both R W h sp (sp + out) slot ptr n (load 8 h (sp + out + 8))
proof
  intro
  use frame_permissions "PageBlock ptr n S" "L" "A" "B" "R" "W" "sp" "depth"
  have write "unmap_write both W sp (sp + out)" { apply frame_status_write "sp" "depth" "out" "slot" >> assumption }
  unfold_at h1 [frame_space_def]
  unfold [unmap_frame_def, unmap_stack_def]; conjs
  { assumption }
  { have together "sp + out + 8 = sp + (out + 8)" { arith }
    rewrite [together]; apply permits_view "sp" "depth" >> { assumption | arith } }
  { simp } { assumption } { arith } { arith } { arith }
  { apply permits_view "sp" "depth" >> assumption }
  { assumption }
  { apply page_frame_apart "S" "L" "A" "B" "R" "W" { assumption }
    unfold_at h3 [permits_def]; unfold [permits_def]; intro; apply h3; arith }
qed

theorem scope_value: !sp slot R W h U V g out prior e both.
  unmap_saved sp slot R W h U V g ==> out + 24 <= slot ==> both ==>
  load 8 (release_memory both g (sp + out) prior e) (sp + out + 16) =
    (if e = 0 then load 8 h (sp + out + 16) else if prior = 0 then 0 else load 8 h (sp + out + 16))
proof
  intro
  have same "load 8 g (sp + out + 16) = load 8 h (sp + out + 16)"
  { apply load_same; intro; unfold_at h1 [unmap_saved_def]
    have member "byte_in sp (slot + 8) j" { unfold [byte_in_def]; split >> arith }
    use h1 "j"; assumption }
  simp [h3, release_value_load, same]
qed

theorem scope_shut: !both sp out slot depth image p R W h n width ptr prior e U V m.
  frame_space sp depth out slot ==> frame_code image p W h ==> permits V sp depth ==> 0 < width ==>
  ((n = 0 /\ e = 0 /\ U = R /\ V = W /\ m = h) \/
    (0 < n /\ ?g. page_unmap ptr (n * width) R W h e g U V /\
      unmap_saved sp slot R W h U V g /\ m = release_memory both g (sp + out) prior e)) ==>
  e < WORD ==> load 8 m (sp + out + 8) = (if prior = 0 then e else prior) ==>
  scope_release (n * width) ptr prior both (sp + out) R W h e U V m /\
  frame_words sp out slot h m /\ frame_code image p V m
proof
  intro; cases h5
  { split
    { unfold [scope_release_def]; conjs { assumption } { assumption } { simp [h8, h11] }
      left; conjs >> { assumption | simp [h5, arith_mult_0l] } }
    { rewrite [h10, h11]; split { apply frame_identical } { assumption } } }
  have store "unmap_write both V sp (sp + out)" { apply frame_status_write "sp" "depth" "out" "slot" >> assumption }
  have gap "out + 24 <= slot" { unfold_at h1 [frame_space_def]; assumption }
  conjs
  { unfold [scope_release_def]; conjs { assumption } { assumption }
    { rewrite [h10]; apply scope_value "sp" "slot" "R" "W" "h" "U" "V" >> assumption }
    right; split { apply scope_close >> assumption }
    exists "g"; split >> assumption }
  { rewrite [h10]; apply frame_before "g"
    { apply frame_unmap "sp" "out" "slot" "R" "W" "h" "U" "V" >> assumption }
    { apply frame_release } }
  { rewrite [h10]; apply frame_release_code "both" "sp" { apply frame_unmap_code "ptr" "n * width" "R" "U" "e" "image" "p" "W" "h" >> assumption } { assumption } }
qed

theorem scope_status: !prior e ptr n L k.
  prior < WORD ==> e < WORD ==> (prior = 0 ==> L = NoPages) ==>
  k = (if prior = 0 then e else prior) ==>
  k < WORD /\ (k = 0 ==> page_failed ptr n e L = NoPages)
proof
  intro; by_cases "prior = 0"
  { use h3; simp_at h4 [h5]; split { rewrite [h4]; assumption }
    intro
    have ok "e = 0" { arith }
    simp [page_failed_def, ok, h6] }
  { simp_at h4 [h5]; split { rewrite [h4]; assumption }
    intro; have no "prior = 0" { arith }; absurd }
qed

theorem scope_released: !both sp depth out slot image p selector remove answer S L A B R W r z c h a b ptr width finish U V t.
  (selector = 8 \/ selector = 16) ==> 0 < width ==>
  scope_ok image p sp depth out slot A B ==> frame_code image p W h ==> r 31 = sp ==>
  load 8 h (sp + out + 8) < WORD ==> (load 8 h (sp + out + 8) = 0 ==> L = NoPages) ==>
  unmap_settled both slot (sp + out) ptr (load 8 h (sp + out + 8)) selector remove answer S L A B R W
    r z c h a b width (p + finish) U V t ==>
  stack_top t = sp /\ place_of t = p + finish /\ frame_code image p V (memory t) /\
  (?e. scope_back S (page_failed ptr (r 1 * width) e L) A B sp out slot U V h (memory t) /\
       scope_release (r 1 * width) ptr (load 8 h (sp + out + 8)) both (sp + out) R W h e U V (memory t))
proof
  intro
  have same "load 8 h (sp + out + 8) = load 8 h (sp + out + 8)" { simp }
  use unmap_summary "both" "slot" "sp + out" "ptr" "load 8 h (sp + out + 8)" "selector" "remove" "answer" "S" "L" "A" "B" "R" "W" "r" "z" "c" "h" "a" "b" "width" "p + finish" "U" "V" "t"
  unfold_at h9 [h5]; unfold_at h14 [h5]
  unfold_at h3 [scope_ok_def]
  use frame_permissions "S" "page_failed ptr (r 1 * width) e L" "A" "B" "U" "V" "sp" "depth"
  use scope_shut "both" "sp" "out" "slot" "depth" "image" "p" "R" "W" "h" "r 1" "width" "ptr" "load 8 h (sp + out + 8)" "e" "U" "V" "memory t"
  use scope_status "load 8 h (sp + out + 8)" "e" "ptr" "r 1 * width" "L" "load 8 (memory t) (sp + out + 8)"
  conjs { assumption } { assumption } { assumption }
  exists "e"; unfold [scope_back_def]; conjs >> assumption
qed

theorem scope_failed: !image p sp depth out slot S A B R W h both stack data width cap effect finish e U V t.
  scope_ok image p sp depth out slot A B ==> frame_code image p W h ==>
  stack_top t = sp ==> 0 < local_count stack data sp h ==> place_of t = p + finish ==>
  U = R ==> V = W ==> page_ledger S A B U V ==>
  0 < e ==> e < WORD ==> (cap <= local_count stack data sp h ==> e = 12) ==>
  load 8 (memory t) (sp + out + 8) = e ==> memory t = release_record both h (sp + out) e ==>
  scope_end image p finish sp out slot S A B R W h
    (around_page both stack data width cap slot out effect) U V t
proof
  intro; unfold_at h1 [scope_ok_def]
  use frame_open_permissions "S" "A" "B" "U" "V" "sp" "depth"
  have safe "unmap_write both V sp (sp + out)" { apply frame_status_write "sp" "depth" "out" "slot" >> assumption }
  unfold [scope_end_def]; conjs { assumption } { assumption }
  { rewrite [h13]; apply frame_record_code "both" "sp" { rewrite [h7]; assumption } { assumption } }
  exists "NoPages"; split
  { unfold [scope_back_def]; conjs
    { apply page_begin; assumption }
    { rewrite [h13]; apply frame_record }
    { rewrite [h12]; assumption }
    { simp } }
  unfold [around_page_def]; exists "local_count stack data sp h"; split { simp }; left
  conjs { assumption } { simp } { assumption } { assumption }
  exists "e"; conjs >> assumption
qed

define owned_after A B ptr n = clear A ptr n /\ clear B ptr n;

theorem scope_owned: !S L A B R W ptr n.
  page_book (PageBlock ptr n S) L A B R W ==> owned_after A B ptr n
proof
  intro; unfold_at h1 [page_book_def]; unfold_at h2 [page_ledger_def, page_valid_def]
  unfold [owned_after_def]; split >> { apply page_clear_base "L"; apply page_clear_base "S"; assumption }
qed

theorem scope_operands: !image p sp depth out slot A B both L active R W stack data r h.
  scope_ok image p sp depth out slot A B ==> page_book active L A B R W ==>
  frame_count stack data out slot ==> r 31 = sp ==> frame_code image p W h ==>
  aligned p /\ loaded image h p /\ p + extent image < WORD /\ untouched W p (p + extent image) /\
  count_access stack data R r /\ unmap_write both W sp (sp + out)
proof
  intro; unfold_at h1 [scope_ok_def]; unfold_at h5 [frame_code_def]
  use frame_permissions "active" "L" "A" "B" "R" "W" "sp" "depth"
  conjs >> { assumption | { apply frame_access "out" "slot" "sp" "depth" >> assumption } |
            { apply frame_status_write "sp" "depth" "out" "slot" >> assumption } }
qed

theorem scope_guarded: !image p sp depth out slot A B S L R W ptr n width h both.
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==>
  page_book (page_pending ptr n width S) L A B R W ==>
  load 8 h (sp + slot) = ptr ==> load 8 h (sp + out + 8) < WORD ==> 0 < n ==>
  owned_after A B ptr (n * width) /\
  unmap_frame both R W h sp (sp + out) slot ptr (n * width) (load 8 h (sp + out + 8))
proof
  intro; unfold_at h1 [scope_ok_def]
  have some "~(n = 0)" { arith }
  simp_at h3 [page_pending_def, some]; split
  { apply scope_owned "S" "L" "A" "B" "R" "W" >> assumption }
  { apply scope_guard "S" "L" "A" "B" "R" "W" "sp" "depth" >> assumption }
qed

define scope_out image p sp out slot finish S L A B R W h both n ptr width U V t =
  stack_top t = sp /\ place_of t = p + finish /\ frame_code image p V (memory t) /\
  (?e. scope_back S (page_failed ptr (n * width) e L) A B sp out slot U V h (memory t) /\
       scope_release (n * width) ptr (load 8 h (sp + out + 8)) both (sp + out) R W h e U V (memory t));

theorem scope_free: !selector create flags remove ring answer stack data width cap slot out both first start gate span drop last lift tail full image p sp depth S L A B R W r z c h a b ptr n.
  (selector = 8 \/ selector = 16) ==> 0 < width ==>
  settled_pair selector create flags remove ring answer stack data width cap slot (out + 8) both
    first start gate span drop last lift tail full image ==>
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==> frame_count stack data out slot ==>
  r 31 = sp ==> frame_code image p W h ==> page_book (page_pending ptr n width S) L A B R W ==>
  load 8 h (sp + slot) = ptr ==> count_operand stack data r h = n ==> n < cap ==>
  load 8 h (sp + out + 8) < WORD ==> (load 8 h (sp + out + 8) = 0 ==> L = NoPages) ==>
  passage ring (page_request selector create flags remove (owned_after A B))
    (page_change selector create p (extent image)) answer R W (Mach r z c (p + drop) h a b)
    (scope_out image p sp out slot (last + full) S L A B R W h both n ptr width)
proof
  intro
  use scope_operands "image" "p" "sp" "depth" "out" "slot" "A" "B" "both" "L" "page_pending ptr n width S" "R" "W" "stack" "data" "r" "h"
  unfold_at h3 [settled_pair_def]
  have lo "p <= p" { arith }
  have hi "p + extent image <= p + extent image" { arith }
  have status "DIFF (out + 8) 8 = out" { arith }
  use h3 "p" "extent image" "owned_after A B" "R" "W" "r" "z" "c" "p" "h" "a" "b"
  note close h22 "ptr" "load 8 h (sp + out + 8)" "S" "L" "A" "B"
  have sp_now "count_set stack data r h 31 = sp" { simp [count_set_def, h7, UPDATE_def] }
  have n_now "count_set stack data r h 1 = n" { simp [count_set_def, h11, UPDATE_def] }
  have end_pc "p + last + full = p + (last + full)" { arith }
  unfold_at close [status, h7, h11, end_pc]
  apply passage_follow "unmap_settled both slot (sp + out) ptr (load 8 h (sp + out + 8)) selector remove answer S L A B R W (count_set stack data r h) z c h a b width (p + (last + full))"
  { unfold [passage_def]; apply h23 { assumption } { assumption }
    intro; apply scope_guarded "image" "p" "sp" "depth" "out" "slot" "A" "B" "S" "L" >> assumption }
  intro; apply passage_now; unfold [scope_out_def]
  use scope_released "both" "sp" "depth" "out" "slot" "image" "p" "selector" "remove" "answer" "S" "L" "A" "B" "R" "W" "count_set stack data r h" "z" "c" "h" "a" "b" "ptr" "width" "last + full" "U" "V" "t"
  unfold_at h28 [n_now]; unfold_at h29 [n_now]
  conjs { assumption } { assumption } { assumption }
  exists "e"; split >> assumption
qed

theorem scope_stash: !image p sp depth out slot k R W r z c h a b.
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==>
  aligned k ==> aligned p ==> p + extent image < WORD ==> frame_code image p W h ==>
  frame_space sp depth out slot ==> slot + 8 <= depth ==> r 31 = sp ==> permits W sp depth ==>
  at_state R W (Mach r z c (p + k) h a b)
    (\t. t = Mach r z c (p + (k + 4)) (store 8 h (sp + slot) (r 0)) a b)
proof
  intro; unfold_at h1 [site_at_def]; unfold_at h5 [frame_code_def]
  have span "extent piece = 4" { unfold_at h1 [stack_block_def]; assumption }
  unfold_at h6 [frame_space_def]
  have word_ok "permits W (sp + slot) 8" { apply permits_view "sp" "depth" >> assumption }
  apply stack_follow "4" "stack_store 0 slot stack_next" "piece" "p" "extent image"
  { assumption }
  { apply shifted_address >> assumption }
  { apply h11; assumption }
  { arith } { arith } { assumption } { assumption } { arith } { arith }
  rewrite [stack_store_def, stack_next_def, h8]
  conjs { assumption } { arith } { assumption }
  intro; apply at_first; have shift "p + k + 4 = p + (k + 4)" { arith }; rewrite [shift]
qed

define scope_active image p next sp out slot S A B R W h n width U V t =
  stack_top t = sp /\ place_of t = p + next /\ frame_code image p V (memory t) /\
  frame_words sp out slot h (memory t) /\
  (?ptr g. scope_offer (n * width) ptr R W h U V g /\
     page_ledger (page_pending ptr n width S) A B U V /\
     memory t = store 8 g (sp + slot) ptr /\ load 8 (memory t) (sp + slot) = ptr);

theorem scope_ok_more: !image p sp depth out slot A B.
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==>
  scope_ok image p sp depth out (slot + 8) A B
proof
  intro; unfold_at h1 [scope_ok_def, frame_space_def]
  unfold [scope_ok_def, frame_space_def]; conjs >> { assumption | arith }
qed

theorem scope_given: !image p sp depth out slot S A B R W h n width k U V r z c g a b.
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==>
  aligned k ==> scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==>
  page_ledger S A B R W ==> frame_code image p W h ==> r 31 = sp ==>
  page_ledger (page_pending (r 0) n width S) A B U V ==>
  ((n = 0 /\ r 0 = 0 /\ U = R /\ V = W /\ g = h) \/
   (0 < n /\ grant_region (r 0) (n * width) R W h g U V /\
     separate p (extent image) (r 0) (n * width) /\ (!x. byte_in (r 0) (n * width) x ==> g x = 0))) ==>
  at_state U V (Mach r z c (p + k) g a b)
    (\t. scope_active image p (k + 4) sp out slot S A B R W h n width U V t)
proof
  intro; unfold_at h3 [scope_ok_def]
  have offered "scope_offer (n * width) (r 0) R W h U V g"
  { unfold [scope_offer_def]; cases h9
    { left; conjs >> { assumption | simp [h9, arith_mult_0l] } }
    { right; conjs { unfold_at h14 [grant_region_def]; assumption } { assumption } { assumption } } }
  have code "frame_code image p V g"
  { cases h9
    { rewrite [h16, h17]; assumption }
    { apply scope_grant_code "r 0" "n * width" "R" "U" "image" "p" "W" "h" >> assumption } }
  use frame_open_permissions "S" "A" "B" "R" "W" "sp" "depth"
  use frame_open_permissions "page_pending (r 0) n width S" "A" "B" "U" "V" "sp" "depth"
  use scope_new "sp" "out" "slot" "depth" "n * width" "r 0" "R" "W" "h" "U" "V" "g"
  apply at_follow "\t. t = Mach r z c (p + (k + 4)) (store 8 g (sp + slot) (r 0)) a b"
  { apply scope_stash "image" "p" "sp" "depth" "out" "slot" >> assumption }
  intro; apply at_first; unfold [scope_active_def]; rewrite [h21, memory_def, stack_top_def, place_of_def]
  conjs { assumption } { simp }
  { apply frame_code_step "image" "p" "V" "g" >> assumption }
  { assumption }
  exists "r 0" "g"; conjs >> { assumption | simp }
qed

define scope_started image p first finish sp out slot S A B R W h both stack data width cap effect U V t =
  scope_end image p finish sp out slot S A B R W h (around_page both stack data width cap slot out effect) U V t \/
  (local_count stack data sp h < cap /\
   scope_active image p first sp out slot S A B R W h (local_count stack data sp h) width U V t);

theorem scope_enter_at: !t u z c pc m a b.
  t = Mach u z c pc m a b ==>
  stack_top t = u 31 /\ (!U V P. at_state U V (Mach u z c pc m a b) P ==> at_state U V t P)
proof
  intro; split { rewrite [h1, stack_top_def] }
  intro; rewrite [h1]; assumption
qed

theorem scope_decide: !selector create flags ring ask answer stack data width cap slot out both image p sp depth S A B R W r h effect k bad finish U V t.
  (selector = 8 \/ selector = 16) ==> 0 < cap ==>
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==>
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==> aligned k ==>
  r 31 = sp ==> frame_code image p W h ==> page_ledger S A B R W ==>
  map_settled both (out + 8) selector create flags p (extent image) answer S A B R W
    (count_set stack data r h) h cap width (p + k) bad (p + finish) U V t ==>
  passage ring ask (page_change selector create p (extent image)) answer U V t
    (scope_started image p (k + 4) finish sp out slot S A B R W h both stack data width cap effect)
proof
  intro
  use scope_mark "stack" "data" "sp" "r" "h"
  have offset "DIFF (out + 8) 8 = out" { arith }
  use map_summary "both" "out + 8" "selector" "create" "flags" "p" "extent image" "answer" "S" "A" "B" "R" "W" "count_set stack data r h" "h" "cap" "width" "p + k" "bad" "p + finish" "U" "V" "t"
  unfold_at h14 [h11]; unfold_at h15 [h11, h12, offset]
  cases h15
  { use scope_enter_at "t" "u" "z" "c" "p + k" "memory t" "a" "b"
    unfold_at h14 [h19]
    apply passage_at "\y. scope_active image p (k + 4) sp out slot S A B R W h (local_count stack data sp h) width U V y"
    { apply h20; apply scope_given "image" "p" "sp" "depth" >> assumption }
    intro; apply passage_now; unfold [scope_started_def]; right; split >> assumption }
  { apply passage_now; unfold [scope_started_def]; left
    apply scope_failed "image" "p" "sp" "depth" "out" "slot" "S" "A" "B" "R" "W" "h" "both" "stack" "data" "width" "cap" "effect" "finish" "e" >> assumption }
qed

theorem scope_take: !selector create flags remove ring answer stack data width cap slot out both first start gate span drop last lift tail full image p sp depth S A B R W r z c h a b effect k.
  (selector = 8 \/ selector = 16) ==> 0 < cap ==> k = start + span ==>
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==> aligned k ==>
  settled_pair selector create flags remove ring answer stack data width cap slot (out + 8) both
    first start gate span drop last lift tail full image ==>
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==> frame_count stack data out slot ==>
  r 31 = sp ==> frame_code image p W h ==> page_ledger S A B R W ==>
  passage ring (page_request selector create flags remove (owned_after A B))
    (page_change selector create p (extent image)) answer R W (Mach r z c (p + first) h a b)
    (scope_started image p (k + 4) (last + full) sp out slot S A B R W h both stack data width cap effect)
proof
  intro
  have initial "page_book S NoPages A B R W" { apply page_begin; assumption }
  use scope_operands "image" "p" "sp" "depth" "out" "slot" "A" "B" "both" "NoPages" "S" "R" "W" "stack" "data" "r" "h"
  unfold_at h6 [settled_pair_def]
  have lo "p <= p" { arith }
  have hi "p + extent image <= p + extent image" { arith }
  have status "DIFF (out + 8) 8 = out" { arith }
  have mark "p + start + span = p + k" { arith }
  have end_pc "p + last + full = p + (last + full)" { arith }
  use h6 "p" "extent image" "owned_after A B" "R" "W" "r" "z" "c" "p" "h" "a" "b"
  note take h19 "S" "A" "B"
  unfold_at take [status, h10, mark, end_pc]
  apply passage_follow "map_settled both (out + 8) selector create flags p (extent image) answer S A B R W (count_set stack data r h) h cap width (p + k) (p + last + tail + 12) (p + (last + full))"
  { unfold [passage_def]; apply h21 >> assumption }
  intro; apply scope_decide "selector" "create" "flags" "ring" "page_request selector create flags remove (owned_after A B)" "answer" "stack" "data" "width" "cap" "slot" "out" "both" "image" "p" "sp" "depth" "S" "A" "B" "R" "W" "r" "h" "effect" "k" "p + last + tail + 12" >> assumption
qed

theorem scope_outcome: !image p sp out slot finish S A B R W h both stack data width cap effect n ptr g X Y K D E f U V t.
  n = local_count stack data sp h ==> n < cap ==>
  scope_offer (n * width) ptr R W h X Y g ==>
  effect sp (page_pending ptr n width S) X Y (store 8 g (sp + slot) ptr) K D E f ==>
  frame_words sp out slot h f ==>
  scope_out image p sp out slot finish S K A B D E f both n ptr width U V t ==>
  scope_end image p finish sp out slot S A B R W h (around_page both stack data width cap slot out effect) U V t
proof
  intro; unfold_at h6 [scope_out_def]
  unfold [scope_end_def]; conjs { assumption } { assumption } { assumption }
  exists "page_failed ptr (n * width) e K"; split
  { unfold_at h9 [scope_back_def]; unfold [scope_back_def]
    conjs >> { assumption | { apply frame_before "f" >> assumption } } }
  unfold [around_page_def]; exists "n"; split { assumption }; right; split { assumption }
  exists "ptr" "g" "X" "Y" "D" "E" "f" "K" "e"; conjs >> { assumption | simp }
qed

theorem passage_resume: !sp pc ring ask grant answer R W t P.
  stack_top t = sp ==> place_of t = pc ==>
  (!r z c a b. r 31 = sp ==> passage ring ask grant answer R W (Mach r z c pc (memory t) a b) P) ==>
  passage ring ask grant answer R W t P
proof
  intro; use mach_cases "t"
  unfold_at h1 [h4, stack_top_def]; unfold_at h2 [h4, place_of_def]; unfold_at h3 [h4, memory_def]
  use h3 "x0" "x1" "x2" "x5" "x6"; rewrite [h4, h2]; assumption
qed

theorem scope_again: !selector create flags remove ring answer stack data width cap slot out both first start gate span drop last lift tail full image p sp depth S A B R W h effect n ptr g X Y D E y.
  (selector = 8 \/ selector = 16) ==> 0 < width ==>
  settled_pair selector create flags remove ring answer stack data width cap slot (out + 8) both
    first start gate span drop last lift tail full image ==>
  scope_ok image p sp depth out slot A B ==> slot + 8 <= depth ==> frame_count stack data out slot ==>
  n = local_count stack data sp h ==> n < cap ==>
  scope_offer (n * width) ptr R W h X Y g ==>
  frame_words sp out slot h (store 8 g (sp + slot) ptr) ==>
  load 8 (store 8 g (sp + slot) ptr) (sp + slot) = ptr ==>
  scope_end image p drop sp out (slot + 8) (page_pending ptr n width S) A B X Y
    (store 8 g (sp + slot) ptr) effect D E y ==>
  passage ring (page_request selector create flags remove (owned_after A B)) (page_change selector create p (extent image))
    answer D E y (scope_end image p (last + full) sp out slot S A B R W h
      (around_page both stack data width cap slot out effect))
proof
  intro; unfold_at h12 [scope_end_def]; unfold_at h15 [scope_back_def]
  have room "out + 24 <= slot" { unfold_at h4 [scope_ok_def, frame_space_def]; assumption }
  use scope_prefix "sp" "out" "slot" "g" "memory y" "h" "ptr"
  apply passage_resume "sp" "p + drop" { assumption } { assumption }
  intro
  have count "count_operand stack data r (memory y) = n"
  { use frame_count_stays "out" "slot" "sp" "stack" "data" "r" "h" "r" "memory y"
    have before "count_operand stack data r h = local_count stack data sp h"
    { simp [count_operand_def, local_count_def, h22] }
    rewrite [h23, before]; simp [h7] }
  apply passage_follow "scope_out image p sp out slot (last + full) S L A B D E (memory y) both n ptr width"
  { apply scope_free "selector" "create" "flags" "remove" "ring" "answer" "stack" "data" "width" "cap" "slot" "out" "both" "first" "start" "gate" "span" "drop" "last" "lift" "tail" "full" "image" "p" "sp" "depth" >> assumption }
  intro; apply passage_now
  apply scope_outcome "image" "p" "sp" "out" "slot" "last + full" "S" "A" "B" "R" "W" "h" "both" "stack" "data" "width" "cap" "effect" "n" "ptr" "g" "X" "Y" "L" "D" "E" "memory y" >> assumption
qed

define admits_pages selector create flags remove ring answer A B p len request change reply =
  !R W s P. passage ring (page_request selector create flags remove (owned_after A B)) (page_change selector create p len)
    answer R W s P ==> passage ring request change reply R W s P;

theorem passage_extends: !ask grant answer request change reply ring R W s P.
  (!U V r h. ready_request ask grant answer U V r h ==> ready_request request change reply U V r h) ==>
  (!U V r h w v e m X Y d. ask U V r h ==> change U V r h w v e m X Y ==> reply r v e w d ==>
    grant U V r h w v e m X Y /\ answer r v e w d) ==>
  passage ring ask grant answer R W s P ==> passage ring request change reply R W s P
proof
  intro; unfold_at h3 [passage_def]; unfold [passage_def]; split
  { unfold_at h3 [visits_def]; apply h3 "\A B x. visits ring (ready_request request change reply) change reply A B x P"
    { intro; apply visits_leave; assumption }
    { intro; apply visits_runs "u" >> assumption }
    { intro; apply visits_ring { assumption } { apply h1; assumption }
      intro; unfold_at h6 [ready_request_def]; use h2 "A" "B" "r" "h" "w" "v" "e" "m" "U'" "V'" "d"
      apply h7 "w" "v" "e" >> assumption } }
  { exists "U" "V" "t"; assumption }
qed

theorem page_environment: !selector create flags remove ring answer A B p len.
  admits_pages selector create flags remove ring answer A B p len
    (page_request selector create flags remove (owned_after A B)) (page_change selector create p len) answer
proof
  unfold [admits_pages_def]; intro; assumption
qed

theorem widen_pages: !selector create flags remove answer A B p len ring request change reply R W s P.
  admits_pages selector create flags remove ring answer A B p len request change reply ==>
  passage ring (page_request selector create flags remove (owned_after A B)) (page_change selector create p len) answer R W s P ==>
  passage ring request change reply R W s P
proof
  intro; unfold_at h1 [admits_pages_def]; apply h1; assumption
qed

theorem scope_extend: !selector create flags remove ring answer stack data width cap slot out both first start gate span drop last lift tail full image p sp depth A B entry effect k request change reply.
  (selector = 8 \/ selector = 16) ==> 0 < width ==> 0 < cap ==> k = start + span ==>
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==> aligned k ==>
  settled_pair selector create flags remove ring answer stack data width cap slot (out + 8) both
    first start gate span drop last lift tail full image ==>
  slot + 8 <= depth ==> frame_count stack data out slot ==>
  admits_pages selector create flags remove ring answer A B p (extent image) request change reply ==>
  scope_run image p sp depth out (slot + 8) (k + 4) drop A B ring request change reply (inside_page stack data width cap slot entry) effect ==>
  scope_run image p sp depth out slot first (last + full) A B ring request change reply entry (around_page both stack data width cap slot out effect)
proof
  intro; unfold [scope_run_def]; intro
  apply passage_follow "scope_started image p (k + 4) (last + full) sp out slot S A B R W h both stack data width cap effect"
  { apply widen_pages "selector" "create" "flags" "remove" "answer" "A" "B" "p" "extent image" { assumption }
    apply scope_take "selector" "create" "flags" "remove" "ring" "answer" "stack" "data" "width" "cap" "slot" "out" "both" "first" "start" "gate" "span" "drop" "last" "lift" "tail" "full" "image" "p" "sp" "depth" >> assumption }
  intro; unfold_at h17 [scope_started_def]; cases h17
  { apply passage_now; assumption }
  unfold_at h18 [scope_active_def]
  unfold_at h20 [h24]; unfold_at h21 [h24]; unfold_at h25 [h24]
  have next "inside_page stack data width cap slot entry sp (page_pending ptr (local_count stack data sp h) width S) U V (store 8 g (sp + slot) ptr)"
  { unfold [inside_page_def]; exists "S" "R" "W" "h" "g" "ptr" "local_count stack data sp h"; conjs >> { assumption | simp } }
  apply passage_resume "sp" "p + (k + 4)" { assumption } { assumption }
  intro; rewrite [h24]
  apply passage_follow "scope_end image p drop sp out (slot + 8) (page_pending ptr (local_count stack data sp h) width S) A B U V (store 8 g (sp + slot) ptr) effect"
  { unfold_at h11 [scope_run_def]
    apply h11 { apply scope_ok_more >> assumption } { assumption } { assumption } { assumption } { assumption } }
  intro
  apply widen_pages "selector" "create" "flags" "remove" "answer" "A" "B" "p" "extent image" { assumption }
  apply scope_again "selector" "create" "flags" "remove" "ring" "answer" "stack" "data" "width" "cap" "slot" "out" "both" "first" "start" "gate" "span" "drop" "last" "lift" "tail" "full" "image" "p" "sp" "depth" "S" "A" "B" "R" "W" "h" "effect" "local_count stack data sp h" "ptr" "g" "U" "V" >> { assumption | simp }
qed

define scope_chain selector create flags remove ring answer depth out slot first finish fence call_at resume enter leave image =
  !p sp A B entry effect request change (reply:(num -> num) -> num -> num -> (num -> num) -> bool -> bool).
    admits_pages selector create flags remove ring answer A B p (extent image) request change reply ==>
    scope_run image p sp depth out fence call_at resume A B ring request change reply (enter entry) effect ==>
    scope_run image p sp depth out slot first finish A B ring request change reply entry (leave effect);

define scope_inputs stack data width cap slot rest entry =
  rest (inside_page stack data width cap slot entry);

define scope_outputs both stack data width cap slot out rest effect =
  around_page both stack data width cap slot out (rest effect);

theorem scope_alone: !selector create flags remove ring answer depth out fence call_at resume image.
  scope_chain selector create flags remove ring answer depth out fence call_at resume fence call_at resume
    (\entry. entry) (\effect. effect) image
proof
  unfold [scope_chain_def]; intro; assumption
qed

theorem scope_front: !start gate span last lift tail full k drop selector create flags remove ring answer
  stack data width cap slot out both first finish image depth fence call_at resume enter leave.
  (selector = 8 \/ selector = 16) ==> map_answers answer ==> 0 < width ==> 0 < cap ==>
  k = start + span ==> finish = last + full ==>
  site_at k (stack_block 4 (stack_store 0 slot stack_next)) image ==> aligned k ==>
  page_pair selector create flags remove ring answer stack data width cap slot (out + 8) both
    first start gate span drop last lift tail full image ==>
  slot + 8 <= depth ==> frame_count stack data out slot ==>
  scope_chain selector create flags remove ring answer depth out (slot + 8) (k + 4) drop fence call_at resume enter leave image ==>
  scope_chain selector create flags remove ring answer depth out slot first finish fence call_at resume
    (scope_inputs stack data width cap slot enter)
    (scope_outputs both stack data width cap slot out leave) image
proof
  intro; unfold [scope_chain_def]; intro
  unfold_at h12 [scope_chain_def]; unfold_at h14 [scope_inputs_def]
  rewrite [h6, scope_outputs_def]
  apply scope_extend "selector" "create" "flags" "remove" "ring" "answer" "stack" "data" "width" "cap" "slot" "out" "both" "first" "start" "gate" "span" "drop" "last" "lift" "tail" "full" "image" "p" "sp" "depth" "A" "B" "entry" "leave effect" "k"
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { apply settle_pair >> assumption }
  { assumption } { assumption } { assumption }
  apply h12 >> assumption
qed
