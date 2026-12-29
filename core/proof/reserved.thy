define frame_words sp out fence h m =
  !i. i = out \/ (out + 24 <= i /\ i + 8 <= fence) ==> load 8 m (sp + i) = load 8 h (sp + i);

define frame_space sp depth out fence =
  out + 24 <= fence /\ fence <= depth /\ MOD sp 16 = 0 /\ sp + depth < WORD;

define frame_code image p W h = loaded image h p /\ untouched W p (p + extent image);

theorem loaded_same_bytes: !image h m p.
  loaded image h p ==> (!x. byte_in p (extent image) x ==> m x = h x) ==> loaded image m p
proof
  apply bytes_induct
  { simp [loaded_def] }
  { intro; unfold_at h2 [loaded_def]
    unfold [loaded_def]; split
    { have here "m p = h p" { apply h3; unfold [byte_in_def, extent_def]; split >> arith }
      rewrite [here]; assumption }
    apply h1 "h" { assumption }
    intro; apply h3
    unfold_at h5 [byte_in_def]; unfold [byte_in_def, extent_def]; split >> arith }
qed

theorem frame_code_step: !image p W h m.
  frame_code image p W h ==> framed W h m ==> frame_code image p W m
proof
  intro; unfold_at h1 [frame_code_def]; unfold [frame_code_def]; split
  { apply loaded_same_bytes "image" "h" { assumption }
    intro; unfold_at h4 [byte_in_def]; unfold_at h3 [untouched_def]
    apply frame_at "W" { assumption }; apply h3 >> assumption }
  { assumption }
qed

theorem frame_identical: !sp out fence h. frame_words sp out fence h h
proof simp [frame_words_def] qed

theorem frame_before: !g sp out fence h m.
  frame_words sp out fence h g ==> frame_words sp out fence g m ==> frame_words sp out fence h m
proof
  unfold [frame_words_def]; intro; use h1 "i"; use h2 "i"; rewrite [h5, h4]
qed

theorem frame_shorten: !k sp out fence h m.
  fence <= k ==> frame_words sp out k h m ==> frame_words sp out fence h m
proof
  intro; unfold_at h2 [frame_words_def]; unfold [frame_words_def]; intro
  apply h2; cases h3 { left; assumption } { right; split >> arith }
qed

theorem frame_link: !sp out fence h m.
  frame_words sp out fence h m ==> load 8 m (sp + out) = load 8 h (sp + out)
proof
  intro; unfold_at h1 [frame_words_def]; apply h1; left; simp
qed

theorem frame_local: !sp out fence h m k.
  frame_words sp out fence h m ==> out + 24 <= k ==> k + 8 <= fence ==>
  load 8 m (sp + k) = load 8 h (sp + k)
proof
  intro; unfold_at h1 [frame_words_def]; apply h1; right; split >> assumption
qed

theorem permission_store: !W h k v.
  permits W k 8 ==> framed W h (store 8 h k v)
proof
  intro; unfold [framed_def]; intro; apply store_outside
  by_cases "x < k" { left; assumption }
  right; by_cases "k + 8 <= x" { assumption }
  have present "W x" { apply permitted "W" "k" "8" { assumption }; unfold [byte_in_def]; split >> arith }
  absurd
qed

theorem frame_narrow: !sp out fence h m.
  framed (byte_in (sp + out + 8) 16) h m ==> frame_words sp out fence h m
proof
  intro; unfold [frame_words_def]; intro; apply load_same
  intro; apply frame_at "byte_in (sp + out + 8) 16" { assumption }
  unfold [byte_in_def]; intro; cases h2 >> arith
qed

theorem frame_write: !sp out fence depth W h v.
  frame_space sp depth out fence ==> fence + 8 <= depth ==> permits W sp depth ==> v < WORD ==>
  framed W h (store 8 h (sp + fence) v) /\
  frame_words sp out fence h (store 8 h (sp + fence) v) /\
  load 8 (store 8 h (sp + fence) v) (sp + fence) = v
proof
  intro; unfold_at h1 [frame_space_def]; conjs
  { apply permission_store; apply permits_view "sp" "depth" >> assumption }
  { unfold [frame_words_def]; intro; apply store_load_below; cases h8 >> arith }
  { apply store_load_same { simp } { rewrite [octet_limit_word]; assumption } }
qed

theorem frame_pages: !sp out fence depth R h v n W m U V.
  frame_space sp depth out fence ==> permits R sp depth ==> grant_region v n R W h m U V ==>
  frame_words sp out fence h m
proof
  intro; unfold_at h1 [frame_space_def]; unfold [frame_words_def]; intro
  apply load_same; intro
  have inside "byte_in sp depth j"
  { unfold [byte_in_def]; cases h7 >> { split >> arith } }
  have can "R j" { apply permitted "R" "sp" "depth" >> assumption }
  have rw "R j \/ W j" { left; assumption }
  use grant_region_kept "v" "n" "R" "W" "h" "m" "U" "V" "j"; assumption
qed

theorem frame_unmap: !sp out fence R W h U V m.
  out + 24 <= fence ==> unmap_saved sp fence R W h U V m ==> frame_words sp out fence h m
proof
  intro; unfold_at h2 [unmap_saved_def]; unfold [frame_words_def]; intro
  apply load_same; intro
  have in_frame "byte_in sp (fence + 8) j"
  { unfold [byte_in_def]; cases h3 >> { split >> arith } }
  use h2 "j"; assumption
qed

theorem permission_pair: !W h a v b w.
  permits W a 8 ==> permits W b 8 ==> framed W h (store 8 (store 8 h a v) b w)
proof
  intro
  have first "framed W h (store 8 h a v)" { apply permission_store; assumption }
  have more "framed W (store 8 h a v) (store 8 (store 8 h a v) b w)" { apply permission_store; assumption }
  unfold [framed_def]; intro
  unfold_at first [framed_def]; unfold_at more [framed_def]
  use h5 "x"; use h4 "x"; rewrite [h6, h7]
qed

theorem can_record: !W h both s e.
  permits W (s + 8) 8 ==> (both ==> permits W (s + 16) 8) ==>
  framed W h (release_record both h s e)
proof
  intro
  by_cases "both"
  { simp [release_record_def]; apply permission_pair { assumption } { apply h2; assumption } }
  { simp [release_record_def]; apply permission_store; assumption }
qed

theorem frame_record: !both sp out fence h e.
  frame_words sp out fence h (release_record both h (sp + out) e)
proof
  intro; apply frame_narrow; apply can_record
  { unfold [permits_def, byte_in_def]; intro; split >> arith }
  { unfold [permits_def, byte_in_def]; intro; split >> arith }
qed

theorem frame_release: !both sp out fence h prior e.
  frame_words sp out fence h (release_memory both h (sp + out) prior e)
proof
  intro
  by_cases "e = 0" { simp [release_memory_def]; apply frame_identical }
  by_cases "prior = 0" >> { simp [release_memory_def]; { apply frame_record | apply frame_identical } }
qed

theorem frame_grant_code: !selector create r w v e R U image p W h m V.
  frame_code image p W h ==>
  page_change selector create p (extent image) R W r h w v e m U V ==>
  frame_code image p V m
proof
  intro; unfold_at h1 [frame_code_def]
  use page_change_protected "selector" "create" "p" "extent image" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"
  unfold [frame_code_def]; split { apply loaded_same_bytes "image" "h" >> assumption } { assumption }
qed

theorem frame_unmap_code: !ptr bytes R U e image p W h m V.
  frame_code image p W h ==> page_unmap ptr bytes R W h e m U V ==>
  frame_code image p V m
proof
  intro; unfold_at h2 [page_unmap_def]; cases h2
  { unfold_at h1 [frame_code_def]
    use release_protected "ptr" "bytes" "R" "W" "h" "m" "U" "V" "p" "extent image"
    unfold [frame_code_def]; split { apply loaded_same_bytes "image" "h" >> assumption } { assumption } }
  { rewrite [h4, h5]; assumption }
qed

theorem frame_status_write: !sp depth out fence W both.
  frame_space sp depth out fence ==> permits W sp depth ==> unmap_write both W sp (sp + out)
proof
  intro; unfold_at h1 [frame_space_def]
  unfold [unmap_write_def]; conjs
  { assumption } { arith }
  { have sum "sp + out + 8 = sp + (out + 8)" { arith }
    rewrite [sum]; apply permits_view "sp" "depth" >> { assumption | arith } }
  { intro; have sum "sp + out + 16 = sp + (out + 16)" { arith }
    rewrite [sum]; apply permits_view "sp" "depth" >> { assumption | arith } }
qed

theorem frame_record_code: !both sp s image p W h e.
  frame_code image p W h ==> unmap_write both W sp s ==>
  frame_code image p W (release_record both h s e)
proof
  intro; unfold_at h2 [unmap_write_def]
  apply frame_code_step "image" "p" "W" "h" { assumption }; apply can_record >> assumption
qed

theorem frame_release_code: !both sp s image p W h prior e.
  frame_code image p W h ==> unmap_write both W sp s ==>
  frame_code image p W (release_memory both h s prior e)
proof
  intro
  by_cases "e = 0" { simp [release_memory_def]; assumption }
  by_cases "prior = 0"
  { simp [release_memory_def]; apply frame_record_code "both" "sp" >> assumption }
  { simp [release_memory_def]; assumption }
qed

define frame_count stack data out slot = stack ==> out + 24 <= data /\ data + 8 <= slot;

theorem frame_access: !out slot sp depth stack data R r.
  frame_count stack data out slot ==> frame_space sp depth out slot ==> permits R sp depth ==> r 31 = sp ==>
  count_access stack data R r
proof
  intro; unfold_at h1 [frame_count_def]; unfold_at h2 [frame_space_def]
  unfold [count_access_def]; intro; use h1
  have ok "permits R (sp + data) 8" { apply permits_view "sp" "depth" { assumption } { arith } }
  unfold_at ok [permits_def]; rewrite [h4]; conjs >> { assumption | arith }
qed

theorem frame_count_stays: !out slot sp stack data r h u m.
  frame_count stack data out slot ==> frame_words sp out slot h m ==> r 31 = sp ==> u 31 = sp ==>
  count_operand stack data u m = count_operand stack data r h
proof
  intro; unfold_at h1 [frame_count_def]
  by_cases "stack"
  { use h1; simp [count_operand_def, h3, h4]; apply frame_local "sp" "out" "slot" >> assumption }
  { simp [count_operand_def] }
qed

theorem frame_permissions: !S L A B R W sp depth.
  page_book S L A B R W ==> permits A sp depth ==> permits B sp depth ==>
  permits R sp depth /\ permits W sp depth
proof
  intro; unfold_at h2 [permits_def]; unfold_at h3 [permits_def]
  have local_ "!i. i < depth ==> R (sp + i) /\ W (sp + i)"
  { intro; use h2 "i"; use h3 "i"
    have active "A (sp + i) \/ B (sp + i)" { left; assumption }
    use page_book_prior "S" "L" "A" "B" "R" "W" "sp + i"
    rewrite [h7, h8]; split >> assumption }
  unfold [permits_def]; split >> { intro; use local_ "i"; assumption }
qed

theorem frame_open_permissions: !S A B R W sp depth.
  page_ledger S A B R W ==> permits A sp depth ==> permits B sp depth ==>
  permits R sp depth /\ permits W sp depth
proof
  intro; apply frame_permissions "S" "NoPages" "A" "B" { apply page_begin; assumption } { assumption } { assumption }
qed
