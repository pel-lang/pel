define public_unit x = sq_push SNil x;
define public_call (need:seq -> seq -> bool) (give:seq -> seq -> seq -> num -> bool) q h t r =
  need q h ==> give q h t r /\ sq_len t = sq_len h;
define public_legal s =
  (!i. i < sq_len s ==> sq_at s i < 256) /\
  (!j. 3 * j + 2 < sq_len s ==> spec_record (sq_at s (3 * j + 1)) (sq_at s (3 * j + 2)));
define public_reads need give s h r =
  !i. i < sq_len s ==> public_call need give (public_unit (sq_at s i)) (h i) (h (i + 1)) (r i);
define public_complete s = public_disk s (3 * DIV (sq_len s) 3);

theorem protocol_unit: !x. sq_len (public_unit x) = 1 /\ sq_at (public_unit x) 0 = x
proof intro; simp [public_unit_def] qed

theorem protocol_input: !h s i.
  public_scanned h (public_disk s i) /\ public_legal s /\ i < sq_len s ==>
    sq_at h 1 < 2 \/ spec_record (sq_at h 3) (sq_at (public_unit (sq_at s i)) 0)
proof
  intro; cases "sq_at h 1 < 2" { left; assumption }
  right; unfold_at h1 [public_scanned_def, spec_recovering_def]
  have eq "sq_at h 1 = 2" { arith }
  use h9
  have len "sq_len (public_disk s i) = i" { unfold [public_disk_def]; rewrite [sq_len_sub]; diffs; arith }
  have pos "3 * DIV (sq_len (public_disk s i)) 3 + 2 = i" { arith }
  unfold_at h2 [public_legal_def]
  have op "spec_record (sq_at s (3 * DIV (sq_len (public_disk s i)) 3 + 1)) (sq_at s (3 * DIV (sq_len (public_disk s i)) 3 + 2))" { apply h13; arith }
  have x "sq_at h 3 = sq_at s (3 * DIV (sq_len (public_disk s i)) 3 + 1)"
    { rewrite [h11]; unfold_at pos [public_disk_def]; unfold [public_disk_def]; rewrite [sq_at_sub]; diffs; ifs; simp [] }
  unfold_at op [pos]
  use protocol_unit "sq_at s i"; rewrite [x, h16]; assumption
qed

theorem protocol_byte: !h s i t r.
  public_scanned h (public_disk s i) /\ public_legal s /\ i < sq_len s /\
  public_call port_scan_requires port_scan_ensures (public_unit (sq_at s i)) h t r ==>
    port_scan_requires (public_unit (sq_at s i)) h /\ r = 0 /\ public_scanned t (public_disk s (i + 1))
proof
  intro
  have b "sq_at s i < 256" { unfold_at h2 [public_legal_def]; apply h2; assumption }
  have inp "0 < sq_len (public_unit (sq_at s i))" { simp [public_unit_def] }
  have value "sq_at (public_unit (sq_at s i)) 0 < 256" { simp [public_unit_def] }
  use port_scan_law "public_unit (sq_at s i)" "h" "public_disk s i"
  unfold_at h4 [public_call_def]; use h4; use h6 "t" "r"
  use protocol_input "h" "s" "i"; use h9
  conjs >> { assumption | {
    have d "public_disk s (i + 1) = sq_push (public_disk s i) (sq_at (public_unit (sq_at s i)) 0)"
      { unfold [public_disk_def]; have le "0 <= i" { arith }; use sq_sub_snoc "s" "0" "i"; simp [public_unit_def] }
    rewrite [d]; assumption } }
qed

theorem protocol_scan: !n s h r.
  public_legal s /\ n <= sq_len s /\ public_scanned (h 0) SNil /\
  public_reads port_scan_requires port_scan_ensures s h r ==>
    public_scanned (h n) (public_disk s n) /\
    (!i. i < n ==> port_scan_requires (public_unit (sq_at s i)) (h i) /\ r i = 0)
proof
  apply num_induct
  { intro; have empty "public_disk s 0 = SNil"
    { unfold [public_disk_def]; apply sq_ext >> { simp [] | { intro; simp [] } } }
    split { rewrite [empty]; assumption } { intro; arith } }
  { intro
    have lt "n < sq_len s" { unfold_at h3 [sq_suc_plus]; arith }
    have le "n <= sq_len s" { arith }
    use h1 "s" "h" "r"
    unfold_at h5 [public_reads_def]; use h5 "n"
    use protocol_byte "h n" "s" "n" "h (n + 1)" "r n"
    rewrite [sq_suc_plus]; split { assumption }
    { intro; cases "i = n"
      { have e "i = n" { assumption }; rewrite [e]; split >> assumption }
      { apply h7; arith } } }
qed

theorem protocol_prefix: !a s. public_prefix a s /\ public_legal s ==> public_legal a
proof
  unfold [public_prefix_def, public_legal_def]; intro; split
  { intro; use h2 "i"; rewrite [h6]; apply h3; arith }
  { intro
    have l "3 * j + 1 < sq_len a" { arith }; use h2 "3 * j + 1"; use h2 "3 * j + 2"
    rewrite [h6, h7]; apply h4; arith }
qed

theorem protocol_repair: !d w s.
  public_aligned d /\ public_legal w /\ public_checkpoint d w s ==>
  public_legal s /\ public_legal (public_complete s) /\ public_prefix d (public_complete s)
proof
  intro; unfold_at h3 [public_checkpoint_def]
  have valid "public_legal s" { apply protocol_prefix "s" "w" >> assumption }
  use journal_repair "s" "3 * DIV (sq_len s) 3"
  unfold [public_complete_def]
  conjs
  { assumption }
  { apply protocol_prefix "public_disk s (3 * DIV (sq_len s) 3)" "s" >> assumption }
  { unfold_at h3 [public_prefix_def]; unfold_at h5 [public_prefix_def]
    have eq "sq_len d = 3 * DIV (sq_len d) 3" { unfold_at h1 [public_aligned_def]; assumption }
    have l "sq_len d <= sq_len (public_disk s (3 * DIV (sq_len s) 3))"
      { have three "0 < 3" { arith }; use div_mod "sq_len s" "3"
        cases "DIV (sq_len s) 3 < DIV (sq_len d) 3" >> arith }
    unfold [public_prefix_def]; split { assumption }
    { intro; have le "i < sq_len (public_disk s (3 * DIV (sq_len s) 3))" { arith }
      use h9 "i"; use h10 "i"; rewrite [h12, h13] } }
qed

define public_live h d s =
  public_ready h s /\ public_aligned d /\ public_prefix d s /\ public_legal s /\ (sq_at h 5 = 1 ==> d = s);
define public_pending h d s q =
  public_writing h s q /\ public_aligned d /\ public_prefix d s /\ public_legal s /\ public_legal (sq_cat s q);

define public_boot opn opened scan scanned resume resumed = !h d w s hs rs a t b.
  public_closed h /\ public_aligned d /\ public_legal w /\ public_checkpoint d w s /\
  public_call opn opened (public_unit 0) h (hs 0) a /\
  public_reads scan scanned s hs rs /\
  public_call resume resumed (public_unit 0) (hs (sq_len s)) t b ==>
    opn (public_unit 0) h /\ a = 0 /\
    (!i. i < sq_len s ==> scan (public_unit (sq_at s i)) (hs i) /\ rs i = 0) /\
    resume (public_unit 0) (hs (sq_len s)) /\ b = 0 /\
    public_live t d (public_complete s) /\ public_map t s /\ public_prefix d (public_complete s) /\
    public_legal (public_complete s) /\ sq_len (public_complete s) + sq_at (hs (sq_len s)) 1 = sq_len s;

theorem protocol_boot: public_boot port_open_requires port_open_ensures port_scan_requires port_scan_ensures
  port_resume_requires port_resume_ensures
proof
  unfold [public_boot_def]; intro
  use protocol_repair "d" "w" "s"
  have op "port_open_requires (public_unit 0) h"
    { unfold [port_open_requires_def]; unfold_at h1 [public_closed_def]; simp [public_unit_def] }
  unfold_at h5 [public_call_def]; use h5
  use port_open_law "public_unit 0" "h" "hs 0" "a"
  have ok "a = 0" { simp [public_unit_def] }; use h15
  have l "sq_len s <= sq_len s" { arith }
  use protocol_scan "sq_len s" "s" "hs" "rs"
  have scan "public_scanned (hs (sq_len s)) s" { unfold_at h18 [public_disk_def, sq_sub_all]; assumption }
  use protocol_unit "0"; have bound "sq_at (public_unit 0) 0 <= 1" { arith }
  use port_resume_law "public_unit 0" "hs (sq_len s)" "s"
  unfold_at h7 [public_call_def]; use h7; use h23 "t" "b"
  have got "b = 0" { arith }; use h28
  unfold [public_live_def, public_complete_def]; unfold_at h9 [public_complete_def]; unfold_at h10 [public_complete_def]
  conjs >> { assumption | { intro; arith } }
qed

theorem protocol_legal: !s q.
  public_aligned s /\ public_legal s /\ public_record q ==> public_legal (sq_cat s q)
proof
  unfold [public_aligned_def, public_legal_def, public_record_def]; intro
  split
  { intro; unfold_at h8 [sq_len_cat]; rewrite [sq_at_cat]
    cases "i < sq_len s"
    { ifs; apply h2; assumption }
    { ifs; diffs
      have a "sq_at q 2 < 256" { unfold_at h7 [spec_record_def]; cases h7 >> arith }
      cases "DIFF i (sq_len s) = 0" { simp [] }
      { cases "DIFF i (sq_len s) = 1" { simp [] }
        { have e "DIFF i (sq_len s) = 2" { arith }; rewrite [e]; assumption } } } }
  { intro; unfold_at h8 [sq_len_cat]
    cases "j < DIV (sq_len s) 3"
    { rewrite [sq_at_cat]; ifs; apply h3; arith }
    { have eq "j = DIV (sq_len s) 3" { arith }
      have a "DIFF (3 * j + 1) (sq_len s) = 1" { diffs; arith }
      have b "DIFF (3 * j + 2) (sq_len s) = 2" { diffs; arith }
      rewrite [sq_at_cat]; ifs; rewrite [a, b]; assumption } }
qed

theorem protocol_append: !d s q. public_prefix d s ==> public_prefix d (sq_cat s q)
proof
  unfold [public_prefix_def]; intro; split { rewrite [sq_len_cat]; arith }
  { intro; rewrite [sq_at_cat]; ifs; apply h2; assumption }
qed

define public_begin stage staged = !h d s q t r.
  public_live h d s /\ public_record q /\ public_call stage staged q h t r ==>
    stage q h /\ r = 0 /\ public_pending t d s q /\ sq_at t 1 = 0 /\
    (!i. i < 3 ==> sq_at t (2 + i) = sq_at q i);

theorem protocol_begin: public_begin port_stage_requires port_stage_ensures
proof
  unfold [public_begin_def]; intro; unfold_at h1 [public_live_def]
  use port_stage_law "q" "h" "s"
  unfold_at h3 [public_call_def]; use h3; use h9 "t" "r"
  unfold [public_pending_def]
  conjs >> { assumption | { apply protocol_legal >> { assumption | { unfold_at h1 [public_ready_def]; assumption } } } }
qed

theorem protocol_snapshot: !d s q n.
  public_prefix d s /\ public_legal (sq_cat s q) /\ public_record q /\ n < 3 ==>
  public_legal (public_snapshot s q n) /\ public_prefix d (public_snapshot s q n)
proof
  intro; unfold_at h3 [public_record_def]
  unfold [public_snapshot_def]; split
  { apply protocol_prefix "sq_cat s (public_disk q n)" "sq_cat s q"
    { unfold [public_prefix_def, public_disk_def]; split { rewrite [sq_len_cat, sq_len_sub]; diffs; arith }
      { intro; unfold_at h8 [sq_len_cat, sq_len_sub]
        rewrite [sq_at_cat, sq_at_sub]; diffs; cases "i < sq_len s" >> { ifs; simp [] } } }
    { assumption } }
  { apply protocol_append; assumption }
qed

define public_send wr wrote = !h d s q n t r.
  public_pending h d s q /\ sq_at h 1 + n <= 3 /\ public_call wr wrote (public_unit n) h t r ==>
    wr (public_unit n) h /\
    public_legal (public_snapshot s q (sq_at h 1)) /\ public_prefix d (public_snapshot s q (sq_at h 1)) /\
    public_map h (public_snapshot s q (sq_at h 1)) /\
    (n = 0 ==> r = 2 /\ public_fault t s /\ public_map t (public_snapshot s q (sq_at h 1))) /\
    (~(n = 0) /\ sq_at h 1 + n < 3 ==>
      r = 0 /\ public_pending t d s q /\ sq_at t 1 = sq_at h 1 + n) /\
    (sq_at h 1 + n = 3 ==>
      r = 1 /\ public_live t d (sq_cat s q) /\ ~spec_closable t /\
      (!k. k < 256 ==> public_value t k =
        (if k = sq_at q 0 then public_result (sq_at q 1) (sq_at q 2) else public_value h k)));

theorem protocol_send: public_send port_written_requires port_written_ensures
proof
  unfold [public_send_def]; intro; unfold_at h1 [public_pending_def]
  have cur "sq_at h 1 < 3" { unfold_at h1 [public_writing_def, spec_appending_def]; arith }
  have rec "public_record q" { unfold_at h1 [public_writing_def]; assumption }
  use protocol_snapshot "d" "s" "q" "sq_at h 1"
  use protocol_unit "n"
  have count "sq_at h 1 + sq_at (public_unit n) 0 <= 3" { arith }
  use port_written_law "public_unit n" "h" "s" "q"
  unfold_at h3 [public_call_def]; use h3; use h15 "t" "r"; use h14 "sq_at h 1"
  conjs
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro; have z "sq_at (public_unit n) 0 = 0" { arith }; use h18
    conjs >> { assumption | {
      unfold [public_map_def]; intro
      have e "public_replay (public_snapshot s q (sq_at h 1)) k = public_replay s k"
        { apply journal_tail >> { assumption | { unfold_at h1 [public_writing_def]; assumption } } }
      rewrite [e]; unfold_at h24 [public_fault_def, public_map_def]; insts } } }
  { intro; have nz "~(sq_at (public_unit n) 0 = 0)" { arith }
    have a "sq_at h 1 + sq_at (public_unit n) 0 < 3" { arith }; use h19
    unfold [public_pending_def]; conjs >> { assumption | arith } }
  { intro; have eq "sq_at h 1 + sq_at (public_unit n) 0 = 3" { arith }; use h20
    unfold [public_live_def]
    conjs >> { assumption | { apply protocol_append; assumption } | { intro; arith } } }
qed

define public_lookup get got = !h s k t r.
  (public_ready h s \/ public_fault h s) /\ k < 256 /\ public_call get got (public_unit k) h t r ==>
  get (public_unit k) h /\ t = h /\ r = public_replay s k;

theorem protocol_lookup: public_lookup pel_main_requires pel_main_ensures
proof
  unfold [public_lookup_def]; intro; use protocol_unit "k"
  have b "sq_at (public_unit k) 0 < 256" { arith }
  use pel_public_law "public_unit k" "h" "s"
  unfold_at h3 [public_call_def]; use h3; use h7 "t" "r"
  unfold_at h11 [h5]; conjs >> assumption
qed

define public_flush sync synced = !h d s e t r.
  public_live h d s /\ e <= 1 /\ public_call sync synced (public_unit e) h t r ==>
  sync (public_unit e) h /\ r = e /\
  (r = 0 ==> public_live t s s /\ sq_at t 5 = 1 /\ spec_closable t /\
    (!u. public_checkpoint s s u ==> public_map t u)) /\
  (r = 1 ==> public_fault t s);

theorem protocol_flush: public_flush port_sync_requires port_sync_ensures
proof
  unfold [public_flush_def]; intro; unfold_at h1 [public_live_def]
  use protocol_unit "e"
  have b "sq_at (public_unit e) 0 <= 1" { arith }
  use port_sync_law "public_unit e" "h" "s"
  unfold_at h3 [public_call_def]; use h3; use h11 "t" "r"; conjs
  { assumption }
  { arith }
  { intro; use h15
    have aligned "public_aligned s" { unfold_at h1 [public_ready_def]; assumption }
    have p "public_prefix s s" { unfold [public_prefix_def]; split { arith } { intro; simp [] } }
    unfold [public_live_def]; conjs >> { assumption | { intro; simp [] } } }
  { assumption }
qed

define public_finish close closed = !h d s e t r.
  ((public_live h d s /\ sq_at h 5 = 1) \/ public_fault h s) /\ e <= 1 /\
  public_call close closed (public_unit e) h t r ==>
  close (public_unit e) h /\ public_closed t /\ ~spec_readable t /\
  (r = 0 <=> public_ready h s /\ d = s /\ e = 0) /\
  (!u. r = 0 /\ public_checkpoint d s u ==> u = s /\ public_map t u);

theorem protocol_finish: public_finish port_close_requires port_close_ensures
proof
  unfold [public_finish_def]; intro; use protocol_unit "e"
  have cl "spec_closable h"
    { cases h1
      { unfold_at h1 [public_live_def, public_ready_def, spec_available_def]
        unfold [spec_closable_def]; split { assumption } { left; left; split >> assumption } }
      { unfold_at h1 [public_fault_def]; assumption } }
  have req "port_close_requires (public_unit e) h" { unfold [port_close_requires_def]; conjs >> { assumption | arith } }
  unfold_at h3 [public_call_def]; use h3
  use port_close_law "public_unit e" "h" "t" "r"
  have e1 "r = 0 <=> public_ready h s /\ d = s /\ e = 0"
    { rewrite [h11]; cases h1
      { unfold_at h1 [public_live_def]
        have ph "sq_at h 0 = 2" { unfold_at h1 [public_ready_def, spec_available_def]; assumption }
        use h17; split >> { intro; conjs >> { assumption | arith } } }
      { unfold_at h1 [public_fault_def]
        split { intro; arith } { intro; unfold_at h16 [public_ready_def]; close } } }
  conjs
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    have eq "d = s" { unfold_at h13 [e1]; assumption }
    have m "public_map h s" { unfold_at h13 [e1, public_ready_def]; assumption }
    unfold_at h14 [eq]
    split { apply journal_durable; assumption } { apply h12 "s" "u" >> assumption } }
qed

define public_protocol opn opened scan scanned resume resumed stage staged
    wr wrote get got sync synced close closed =
  public_boot opn opened scan scanned resume resumed /\
  public_begin stage staged /\
  public_send wr wrote /\
  public_lookup get got /\
  public_flush sync synced /\
  public_finish close closed;

theorem pel_protocol:
  public_protocol port_open_requires port_open_ensures port_scan_requires port_scan_ensures
    port_resume_requires port_resume_ensures port_stage_requires port_stage_ensures
    port_written_requires port_written_ensures pel_main_requires pel_main_ensures
    port_sync_requires port_sync_ensures port_close_requires port_close_ensures
proof
  unfold [public_protocol_def]; conjs
  { apply protocol_boot }
  { apply protocol_begin }
  { apply protocol_send }
  { apply protocol_lookup }
  { apply protocol_flush }
  { apply protocol_finish }
qed
