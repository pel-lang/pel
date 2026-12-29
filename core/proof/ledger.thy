datatype page_stack = NoPages | PageBlock num num page_stack;

primrec page_rights:
  (!(A:num -> bool). page_rights NoPages A = A) /\
  (!p n S A. page_rights (PageBlock p n S) A = add_region (page_rights S A) p n);

primrec page_valid:
  (!(A:num -> bool) (B:num -> bool). page_valid NoPages A B <=> T) /\
  (!p n S A B. page_valid (PageBlock p n S) A B <=>
    page_valid S A B /\ 0 < n /\ p + n < WORD /\
    clear (page_rights S A) p n /\ clear (page_rights S B) p n);

primrec page_has:
  (!(x:num) (k:num). page_has NoPages x k <=> F) /\
  (!p n S x k. page_has (PageBlock p n S) x k <=> (x = p /\ k = n) \/ page_has S x k);

define page_ledger S A B R W =
  page_valid S A B /\ R = page_rights S A /\ W = page_rights S B;

define page_book S L A B R W =
  page_valid L A B /\ page_ledger S (page_rights L A) (page_rights L B) R W;

theorem page_start: !A B. page_ledger NoPages A B A B
proof intro; simp [page_ledger_def, page_rights_def, page_valid_def] qed

theorem page_covers: !S A x. A x ==> page_rights S A x
proof
  apply page_stack_induct
  { intro; rewrite [page_rights_def]; assumption }
  { intro; rewrite [page_rights_def, add_region_def]; left; apply h1; assumption }
qed

theorem page_clear_base: !S A p n. clear (page_rights S A) p n ==> clear A p n
proof
  intro; unfold_at h1 [clear_def]; unfold [clear_def]; intro
  have no "~page_rights S A x" { apply h1 >> assumption }
  apply no; apply page_covers; assumption
qed

theorem page_exchange: !A p n q k.
  add_region (add_region A p n) q k = add_region (add_region A q k) p n
proof
  intro; ext; rewrite [add_region_def]; split
  { intro; cases h1
    { left; left; assumption } { right; assumption }
    { left; right; assumption } }
  { intro; cases h1
    { left; left; assumption } { right; assumption }
    { left; right; assumption } }
qed

theorem page_rights_add: !S A p n.
  page_rights S (add_region A p n) = add_region (page_rights S A) p n
proof
  apply page_stack_induct
  { intro; rewrite [page_rights_def] }
  { intro; rewrite [page_rights_def, h1]; apply page_exchange }
qed

theorem page_clear_add: !A p n q k.
  clear A q k ==> clear (add_region A q k) p n ==> clear (add_region A p n) q k
proof
  intro; unfold_at h1 [clear_def]; unfold_at h2 [clear_def]
  unfold [clear_def, add_region_def]; intro; cases h5
  { have no "~A x" { apply h1 >> assumption }; absurd }
  { unfold_at h5 [byte_in_def]
    have no "~add_region A q k x" { apply h2 >> assumption }
    apply no; unfold [add_region_def, byte_in_def]; right; split >> assumption }
qed

theorem page_clear_tail: !q k A p n. clear (add_region A q k) p n ==> clear A p n
proof
  intro; unfold_at h1 [clear_def, add_region_def]; unfold [clear_def]; intro
  have no "~(A x \/ byte_in q k x)" { apply h1 >> assumption }; apply no; left; assumption
qed

theorem page_valid_add: !S A B p n.
  page_valid S A B ==> clear (page_rights S A) p n ==> clear (page_rights S B) p n ==>
  page_valid S (add_region A p n) (add_region B p n)
proof
  apply page_stack_induct
  { intro; simp [page_valid_def] }
  { intro; unfold_at h2 [page_valid_def]; unfold_at h3 [page_rights_def]; unfold_at h4 [page_rights_def]
    rewrite [page_valid_def, page_rights_add]; conjs
    { apply h1 { assumption } { apply page_clear_tail "x0" "x1"; assumption } { apply page_clear_tail "x0" "x1"; assumption } }
    { assumption } { assumption } { apply page_clear_add >> assumption } { apply page_clear_add >> assumption } }
qed

theorem page_access: !S p n. page_has S p n ==> !A. permits (page_rights S A) p n
proof
  apply page_stack_induct
  { intro; unfold_at h1 [page_has_def]; absurd }
  { intro; unfold_at h2 [page_has_def]; rewrite [page_rights_def]; cases h2
    { rewrite [h2, h3]; apply region_permits }
    { have before "permits (page_rights x2 A) p n" { apply h1; assumption }
      unfold_at before [permits_def]; unfold [permits_def, add_region_def]; intro; left; apply h3; assumption } }
qed

theorem page_rights_kept: !S A B x. page_valid S A B ==> A x \/ B x ==>
  page_rights S A x = A x /\ page_rights S B x = B x
proof
  apply page_stack_induct
  { intro; simp [page_rights_def] }
  { intro; unfold_at h2 [page_valid_def]
    have off "~byte_in x0 x1 x"
    { intro; unfold_at h8 [byte_in_def]; unfold_at h6 [clear_def]; unfold_at h7 [clear_def]; cases h3
      { have no "~page_rights x2 A x" { apply h6 >> assumption }; apply no; apply page_covers; assumption }
      { have no "~page_rights x2 B x" { apply h7 >> assumption }; apply no; apply page_covers; assumption } }
    use h1 "A" "B" "x"; rewrite [page_rights_def, add_region_def]; simp [off] }
qed

theorem page_prior: !S A B R W x.
  page_ledger S A B R W ==> A x \/ B x ==> R x = A x /\ W x = B x
proof
  intro; unfold_at h1 [page_ledger_def]; rewrite [h3, h4]; apply page_rights_kept >> assumption
qed

theorem page_book_prior: !S L A B R W x.
  page_book S L A B R W ==> A x \/ B x ==> R x = A x /\ W x = B x
proof
  intro; unfold_at h1 [page_book_def]; use page_rights_kept "L" "A" "B" "x"
  have old "page_rights L A x \/ page_rights L B x" { rewrite [h4, h5]; assumption }
  use page_prior "S" "page_rights L A" "page_rights L B" "R" "W" "x"
  rewrite [h6, h7, h4, h5]; simp
qed

theorem page_fresh: !S A B p n. page_valid S A B ==> page_has S p n ==>
  0 < n /\ p + n < WORD /\ clear A p n /\ clear B p n
proof
  apply page_stack_induct
  { intro; unfold_at h2 [page_has_def]; absurd }
  { intro; unfold_at h2 [page_valid_def]; unfold_at h3 [page_has_def]; cases h3
    { rewrite [h3, h8]; conjs >> { assumption | { apply page_clear_base "x2"; assumption } } }
    { apply h1 >> assumption } }
qed

theorem page_apart: !S A p n q k.
  clear (page_rights S A) p n ==> page_has S q k ==> separate p n q k
proof
  intro; have before "permits (page_rights S A) q k" { apply page_access; assumption }
  apply usable_separate "page_rights S A" "page_rights S A" "page_rights S A" { assumption }
  unfold [usable_def]; intro
  have here "page_rights S A x" { apply permitted "page_rights S A" "q" "k" { assumption } { unfold [byte_in_def]; split >> assumption } }
  conjs >> assumption
qed

theorem page_push: !S A B R W p n h m U V.
  page_ledger S A B R W ==> grant_region p n R W h m U V ==>
  page_ledger (PageBlock p n S) A B U V
proof
  intro; unfold_at h1 [page_ledger_def]; unfold_at h2 [grant_region_def]
  unfold_at h7 [ordinary_def]; unfold_at h5 [h3]; unfold_at h6 [h4]
  unfold [page_ledger_def, page_valid_def, page_rights_def]; conjs >> { assumption | { rewrite [h8, h3] } | { rewrite [h9, h4] } }
qed

theorem page_pop: !S A B R W p n h m U V.
  page_ledger (PageBlock p n S) A B R W ==> revoke_region p n R W h m U V ==>
  page_ledger S A B U V
proof
  intro
  have read "U = minus R (byte_in p n)" { unfold_at h2 [revoke_region_def]; assumption }
  have write "V = minus W (byte_in p n)" { unfold_at h2 [revoke_region_def]; assumption }
  unfold_at h1 [page_ledger_def, page_valid_def, page_rights_def]
  unfold [page_ledger_def]; conjs
  { assumption }
  { rewrite [read, h7]; apply region_restore; assumption }
  { rewrite [write, h8]; apply region_restore; assumption }
qed

theorem page_begin: !S A B R W.
  page_ledger S A B R W ==> page_book S NoPages A B R W
proof
  intro; unfold [page_book_def, page_valid_def, page_rights_def]; split { simp } { assumption }
qed

theorem page_finish: !L A B R W.
  page_book NoPages L A B R W ==> page_ledger L A B R W
proof
  intro; unfold_at h1 [page_book_def, page_ledger_def, page_valid_def, page_rights_def]
  unfold [page_ledger_def]; conjs >> assumption
qed

theorem page_retain: !p n S L A B R W.
  page_book (PageBlock p n S) L A B R W ==> page_book S (PageBlock p n L) A B R W
proof
  intro; unfold_at h1 [page_book_def, page_ledger_def, page_valid_def, page_rights_def]
  rewrite [page_book_def, page_ledger_def, page_valid_def, page_rights_def, page_rights_add]
  conjs >> { assumption | { apply page_clear_base "S"; assumption } | { apply page_valid_add >> assumption } }
qed

define page_acquired p n e S = if e = 0 /\ 0 < n then PageBlock p n S else S;

define page_failed p n e L = if e = 0 then L else PageBlock p n L;

define page_unmap p n R W h e m U V =
  (e = 0 /\ revoke_region p n R W h m U V) \/ (~(e = 0) /\ U = R /\ V = W /\ m = h);

theorem page_settle: !p n S L A B R W h e m U V.
  page_book (PageBlock p n S) L A B R W ==> page_unmap p n R W h e m U V ==>
  page_book S (page_failed p n e L) A B U V
proof
  intro; unfold_at h2 [page_unmap_def]; cases h2
  { simp [page_failed_def]; unfold_at h1 [page_book_def]; unfold [page_book_def]
    split { assumption } { apply page_pop "S" "page_rights L A" "page_rights L B" "R" "W" "p" "n" "h" "m" >> assumption } }
  { simp [page_failed_def]; apply page_retain; assumption }
qed

theorem page_failed_keeps: !p n e L q k.
  page_has L q k ==> page_has (page_failed p n e L) q k
proof
  intro; unfold [page_failed_def]; cases "e = 0" >> simp [page_has_def]
qed

inductive page_rollback:
  (!(L:page_stack) (R:num -> bool) (W:num -> bool). page_rollback NoPages L R W L R W) /\
  (!h e m U V p n S L R W K X Y.
    page_unmap p n R W h e m U V ==>
    page_rollback S (page_failed p n e L) U V K X Y ==>
    page_rollback (PageBlock p n S) L R W K X Y);

theorem page_rollback_ledger: !S L R W K X Y.
  page_rollback S L R W K X Y ==> !A B. page_book S L A B R W ==> page_ledger K A B X Y
proof
  apply page_rollback_induct
  { intro; apply page_finish; assumption }
  { intro; apply h2; apply page_settle "p" "n" "S" "L" "A" "B" "R" "W" "h" "e" "m" >> assumption }
qed

theorem page_rollback_keeps: !S L R W K X Y.
  page_rollback S L R W K X Y ==> !q k. page_has L q k ==> page_has K q k
proof
  apply page_rollback_induct
  { intro; assumption }
  { intro; apply h2; apply page_failed_keeps; assumption }
qed

theorem page_live: !S A B R W p n.
  page_ledger S A B R W ==> page_has S p n ==>
  0 < n /\ p + n < WORD /\ clear A p n /\ clear B p n /\ permits R p n /\ permits W p n
proof
  intro; unfold_at h1 [page_ledger_def]; use page_fresh "S" "A" "B" "p" "n"
  rewrite [h3, h4]; conjs >> { assumption | { apply page_access; assumption } }
qed

theorem page_distinct: !S A B R W p n.
  page_ledger S A B R W ==> page_has S p n ==> ~(R = A) /\ ~(W = B)
proof
  intro; use page_live "S" "A" "B" "R" "W" "p" "n"
  have off "~A (p + 0)" { apply clear_at "A" "p" "n" >> assumption }
  have out "~B (p + 0)" { apply clear_at "B" "p" "n" >> assumption }
  unfold_at h7 [permits_def]; unfold_at h8 [permits_def]
  have read "R (p + 0)" { apply h7; assumption }
  have write "W (p + 0)" { apply h8; assumption }
  split { intro; unfold_at read [h9]; absurd } { intro; unfold_at write [h9]; absurd }
qed

theorem page_restored: !S A B R W.
  page_ledger S A B R W ==> ((R = A /\ W = B) <=> S = NoPages)
proof
  intro; split
  { intro; use page_stack_cases "S"; cases h4 { assumption }
    have found "page_has S x0 x1" { rewrite [h4, page_has_def]; left; split >> simp }
    use page_distinct "S" "A" "B" "R" "W" "x0" "x1"; absurd }
  { intro; unfold_at h1 [h2, page_ledger_def, page_rights_def]; split >> assumption }
qed

theorem page_rollback_result: !S A B R W K X Y.
  page_ledger S A B R W ==> page_rollback S NoPages R W K X Y ==>
  page_ledger K A B X Y /\ covers X A /\ covers Y B /\ ((X = A /\ Y = B) <=> K = NoPages)
proof
  intro; have start "page_book S NoPages A B R W" { apply page_begin; assumption }
  have final "page_ledger K A B X Y" { apply page_rollback_ledger "S" "NoPages" "R" "W" >> assumption }
  split { assumption }
  split { unfold_at final [page_ledger_def]; rewrite [h4, covers_def]; intro; apply page_covers; assumption }
  split { unfold_at final [page_ledger_def]; rewrite [h5, covers_def]; intro; apply page_covers; assumption }
  apply page_restored; assumption
qed

theorem page_rollback_origin: !S L R W K X Y.
  page_rollback S L R W K X Y ==> !q k. page_has K q k ==> page_has S q k \/ page_has L q k
proof
  apply page_rollback_induct
  { intro; right; assumption }
  { intro; use h2 "q" "k"; cases h4
    { left; rewrite [page_has_def]; right; assumption }
    { unfold_at h4 [page_failed_def]; by_cases "e = 0"
      { simp_at h4 []; right; assumption }
      { simp_at h4 [page_has_def]; cases h4
        { left; rewrite [page_has_def]; left; split >> assumption }
        { right; assumption } } } }
qed

theorem page_rollback_failure: !p n S L A B R W h e m U V K X Y.
  page_book (PageBlock p n S) L A B R W ==> page_unmap p n R W h e m U V ==> ~(e = 0) ==>
  page_rollback S (page_failed p n e L) U V K X Y ==>
  page_has K p n /\ permits X p n /\ permits Y p n /\ ~(X = A) /\ ~(Y = B)
proof
  intro
  have next "page_book S (page_failed p n e L) A B U V"
  { apply page_settle "p" "n" "S" "L" "A" "B" "R" "W" "h" "e" "m" >> assumption }
  have final "page_ledger K A B X Y"
  { apply page_rollback_ledger "S" "page_failed p n e L" "U" "V" >> assumption }
  have member "page_has K p n"
  { apply page_rollback_keeps "S" "page_failed p n e L" "U" "V" "K" "X" "Y" { assumption }
    simp [page_failed_def, page_has_def] }
  use page_live "K" "A" "B" "X" "Y" "p" "n"; use page_distinct "K" "A" "B" "X" "Y" "p" "n"
  conjs >> assumption
qed

theorem page_member_permits: !S L A p n.
  page_has S p n \/ page_has L p n ==> permits (page_rights S (page_rights L A)) p n
proof
  intro; cases h1 { apply page_access; assumption }
  have kept "permits (page_rights L A) p n" { apply page_access; assumption }
  unfold_at kept [permits_def]; unfold [permits_def]; intro; apply page_covers; apply h2; assumption
qed

theorem page_remaining: !p n S L A B R W h e m U V q k.
  page_book (PageBlock p n S) L A B R W ==> page_unmap p n R W h e m U V ==>
  page_has S q k \/ page_has L q k ==>
  separate p n q k /\ permits U q k /\ permits V q k /\ (!x. byte_in q k x ==> m x = h x)
proof
  intro
  have next "page_book S (page_failed p n e L) A B U V"
  { apply page_settle "p" "n" "S" "L" "A" "B" "R" "W" "h" "e" "m" >> assumption }
  have apart "separate p n q k"
  { unfold_at h1 [page_book_def, page_ledger_def, page_valid_def]; cases h3
    { apply page_apart "S" "page_rights L A" >> assumption }
    { apply page_apart "L" "A" { apply page_clear_base "S"; assumption } { assumption } } }
  have owns "page_has S q k \/ page_has (page_failed p n e L) q k"
  { cases h3 { left; assumption } { right; apply page_failed_keeps; assumption } }
  unfold_at next [page_book_def, page_ledger_def]
  rewrite [h6, h7]; conjs
  { assumption }
  { apply page_member_permits; assumption }
  { apply page_member_permits; assumption }
  { intro; unfold_at h2 [page_unmap_def]; cases h2
    { have frame "framed (byte_in p n) h m" { unfold_at h9 [revoke_region_def]; assumption }
      apply frame_at "byte_in p n" { assumption }
      unfold_at apart [separate_def]; unfold_at h8 [byte_in_def]; unfold [byte_in_def]; cases h10 >> arith }
    { simp } }
qed

primrec page_head:
  (!(x:num) (k:num). page_head NoPages x k <=> F) /\
  (!p n S x k. page_head (PageBlock p n S) x k <=> x = p /\ k = n);

theorem page_top_request: !selector create flags remove p n S L A B R W r h.
  page_book (PageBlock p n S) L A B R W ==> r selector = remove ==> r 0 = p ==> r 1 = n ==>
  page_request selector create flags remove (page_head (PageBlock p n S)) R W r h
proof
  intro; unfold_at h1 [page_book_def]
  have top "page_has (PageBlock p n S) p n" { simp [page_has_def] }
  use page_live "PageBlock p n S" "page_rights L A" "page_rights L B" "R" "W" "p" "n"
  unfold [page_request_def]; right; rewrite [release_pages_def, page_head_def, h3, h4]
  conjs >> { assumption | simp }
qed

theorem page_top_only: !selector create flags remove p n S R W r h.
  ~(r selector = create) ==>
  page_request selector create flags remove (page_head (PageBlock p n S)) R W r h ==>
  r 0 = p /\ r 1 = n
proof
  intro; unfold_at h2 [page_request_def]; cases h2
  { unfold_at h2 [request_pages_def]; absurd }
  { unfold_at h2 [release_pages_def, page_head_def]; split >> assumption }
qed

theorem page_unmap_change: !selector create base length p n R W r h w v e m U V.
  ~(r selector = create) ==> r 0 = p ==> r 1 = n ==>
  page_change selector create base length R W r h w v e m U V ==>
  page_unmap p n R W h e m U V
proof
  intro; unfold_at h4 [page_change_def, h2, h3]; unfold [page_unmap_def]; cases h4
  { right; conjs >> assumption }
  { absurd }
  { left; split >> assumption }
qed

theorem page_release_done: !selector create base length flags remove answer p n S L A B R W r0 h0 post r h w d m v e U V t.
  page_book (PageBlock p n S) L A B R W ==> ~(r0 selector = create) ==>
  page_request selector create flags remove (page_head (PageBlock p n S)) R W r0 h0 ==>
  page_done (page_change selector create base length) answer R W r0 h0 post r h w d m v e U V t ==>
  page_unmap p n R W h0 e m U V /\ page_book S (page_failed p n e L) A B U V
proof
  intro; use page_top_only "selector" "create" "flags" "remove" "p" "n" "S" "R" "W" "r0" "h0"
  unfold_at h4 [page_done_def]
  have result "page_unmap p n R W h0 e m U V"
  { apply page_unmap_change "selector" "create" "base" "length" "p" "n" "R" "W" "r0" "h0" "w" "v"
    { assumption } { assumption } { assumption }
    unfold_at h8 [h4, h7]; assumption }
  split { assumption }
  apply page_settle "p" "n" "S" "L" "A" "B" "R" "W" "h0" "e" "m" >> assumption
qed

theorem page_skipped: !p n e S. n = 0 \/ ~(e = 0) ==> page_acquired p n e S = S
proof
  intro; cases h1 >> simp [page_acquired_def]
qed

theorem page_acquire_change: !selector create base length S A B R W r h w v e m U V.
  page_ledger S A B R W ==> r selector = create ==>
  page_change selector create base length R W r h w v e m U V ==>
  page_ledger (page_acquired v (r 1) e S) A B U V
proof
  intro; unfold_at h3 [page_change_def]; cases h3
  { simp [page_acquired_def]; assumption }
  { have live "0 < r 1" { unfold_at h4 [grant_region_def]; assumption }
    simp [page_acquired_def, live]
    apply page_push "S" "A" "B" "R" "W" "v" "r 1" "h" "m" >> assumption }
  { absurd }
qed

theorem page_acquire_exit: !selector create base length answer S A B R W r cap bytes flags h0 ok bad u h w d m v e U V t.
  (selector = 8 \/ selector = 16) ==> page_ledger S A B R W ==>
  page_exit (page_change selector create base length) answer R W
    (UPDATE (map_configured r cap bytes flags) selector create) h0 ok bad u h w d m v e U V t ==>
  page_ledger (page_acquired v bytes e S) A B U V
proof
  intro; unfold_at h3 [page_exit_def, page_done_def]
  have match "u selector = create" { rewrite [h3]; simp [UPDATE_def] }
  have size "u 1 = bytes"
  { rewrite [h3]; cases h1 >> simp [UPDATE_def, map_configured_def, map_flags_def, page_ready_def] }
  have next "page_ledger (page_acquired v (u 1) e S) A B U V"
  { apply page_acquire_change "selector" "create" "base" "length" "S" "A" "B" "R" "W" "u" "h" "w" "v" "e" "m" >> assumption }
  unfold_at next [size]; assumption
qed

theorem page_error_rollback: !selector create base length S A B R W r h w v e m U V K X Y.
  page_ledger S A B R W ==> ~(e = 0) ==>
  page_change selector create base length R W r h w v e m U V ==>
  page_rollback S NoPages U V K X Y ==>
  U = R /\ V = W /\ m = h /\ page_ledger K A B X Y /\
  covers X A /\ covers Y B /\ ((X = A /\ Y = B) <=> K = NoPages)
proof
  intro; unfold_at h3 [page_change_def]; cases h3
  { split { assumption }; split { assumption }; split { assumption }
    unfold_at h4 [h3, h5]; apply page_rollback_result "S" "A" "B" "R" "W" >> assumption }
  { absurd } { absurd }
qed
