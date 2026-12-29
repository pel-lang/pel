define page_call_ready image p sp depth out inputs fence resume A B entry S R W r h =
  scope_ok image p sp depth out fence A B /\ frame_code image p W h /\ page_ledger S A B R W /\
  entry sp S R W h /\ r 31 = sp /\ r 30 = p + resume /\
  (!i. i < inputs ==> r i = load 8 h (sp + out + 24 + i * 8)) /\
  permits R sp depth /\ permits W sp depth;

define ordinary_result law sp S R W h L U V m value status =
  L = NoPages /\ U = R /\ V = W /\ framed W h m /\ law sp S R W h m value status;

define page_call_result sp out fence both S R W (r:num -> num) h law (u:num -> num) q m =
  q = r 30 /\ u 31 = r 31 /\ u 0 < WORD /\ (both ==> u 1 < WORD) /\
  frame_words sp out fence h m /\
  law sp S R W h m (if both then u 0 else 0) (if both then u 1 else u 0);

theorem page_suffix_run: !suffix accepts_body effect dest resume image p R W r z c h a b.
  suffix_at dest suffix image ==> aligned dest ==> resume < dest ==> conforms accepts_body effect suffix ==>
  aligned p ==> p + extent image < WORD ==> frame_code image p W h ==> r 30 = p + resume ==>
  accepts_body R W r h ==>
  at_state R W (Mach r z c (p + dest) h a b) (\t. effect r h t /\ framed W h (memory t))
proof
  intro; unfold_at h1 [suffix_at_def]; unfold_at h7 [frame_code_def]
  have start "aligned (p + dest)" { apply shifted_address >> assumption }
  have loaded_body "loaded suffix h (p + dest)" { apply h10; assumption }
  have small "p + dest + extent suffix < WORD" { arith }
  have clear_body "untouched W (p + dest) (p + dest + extent suffix)"
  { unfold_at h11 [untouched_def]; unfold [untouched_def]; intro; apply h11 "q" >> { assumption | arith } }
  have back "r 30 < p + dest \/ p + dest + extent suffix <= r 30" { left; arith }
  unfold_at h4 [conforms_def]; use h4 "R" "W" "r" "z" "c" "p + dest" "h" "a" "b"
  unfold [at_state_def]; exists "t"; split { assumption }; split { assumption }
  use runs_frame "R" "W" "Mach r z c (p + dest) h a b" "t"; unfold_at h15 [memory_def]; assumption
qed

theorem page_body_end: !image p sp depth out inputs both fence resume A B entry S R W r h law u z c q m a b.
  page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==>
  page_call_result sp out fence both S R W r h law u q m ==> framed W h m ==>
  body_end image p sp out fence S A B R W h both resume (ordinary_result law) R W (Mach u z c q m a b)
proof
  intro; unfold_at h1 [page_call_ready_def]; unfold_at h2 [page_call_result_def]
  unfold [body_end_def, memory_def]; exists "NoPages"; split { apply page_begin; assumption }
  split { apply frame_code_step "image" "p" "W" "h" >> assumption }; split { assumption }
  exists "u" "z" "c" "a" "b"; conjs >> { assumption | simp | { unfold [ordinary_result_def]; conjs >> { assumption | simp } } }
qed

theorem page_call: !suffix accepts_body effect image p sp depth out inputs both fence dest resume A B ring request change reply entry law.
  suffix_at dest suffix image ==> aligned dest ==> resume < dest ==> conforms accepts_body effect suffix ==>
  (!S R W r h. page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==> accepts_body R W r h) ==>
  (!S R W r h u z c q m a b.
    page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==>
    accepts_body R W r h ==> effect r h (Mach u z c q m a b) ==>
    page_call_result sp out fence both S R W r h law u q m) ==>
  body_effect image p sp depth out inputs both fence dest resume A B ring request change reply entry (ordinary_result law)
proof
  intro; unfold [body_effect_def]; intro
  have ready "page_call_ready image p sp depth out inputs fence resume A B entry S R W r h"
  { have held "permits R sp depth /\ permits W sp depth"
    { unfold_at h7 [scope_ok_def]; apply frame_open_permissions "S" "A" "B" >> assumption }
    cases held; unfold [page_call_ready_def]; conjs >> assumption }
  use h5 "S" "R" "W" "r" "h"
  apply passage_at "\t. effect r h t /\ framed W h (memory t)"
  { unfold_at h7 [scope_ok_def]
    apply page_suffix_run "suffix" "accepts_body" "effect" "dest" "resume" "image" >> assumption }
  intro; use mach_cases "t"
  unfold_at h15 [h17]; unfold_at h16 [h17, memory_def]
  apply passage_now; rewrite [h17]
  apply page_body_end "image" "p" "sp" "depth" "out" "inputs" "both" "fence" "resume" "A" "B" "entry" "S" "R" "W" "r"
  { assumption } { apply h6 "S" "R" "W" "r" "h" "x0" "x1" "x2" "x3" "x4" "x5" "x6" >> assumption } { assumption }
qed

theorem page_call_words: !sp out fence h m.
  (!x. sp <= x ==> m x = h x) ==> frame_words sp out fence h m
proof
  intro; unfold [frame_words_def]; intro
  apply load_same; intro; apply h1; arith
qed

theorem page_observed_regs: !keep r v h u z c q m a b.
  keep <= 31 ==> observed (Mach u z c q m a b) keep r v h ==>
  q = r 30 /\ u 31 = r 31 /\ u 0 = v /\ m = h
proof
  intro; unfold_at h2 [observed_def]; conjs >> { assumption | { apply h5 { assumption } { simp [scratch_def] } } }
qed

theorem page_call_observed: !suffix accepts_body effect keep image p sp depth out inputs fence dest resume A B ring request change reply entry law.
  suffix_at dest suffix image ==> aligned dest ==> resume < dest ==> conforms accepts_body effect suffix ==>
  keep <= 31 ==>
  (!S R W r h. page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==> accepts_body R W r h) ==>
  (!S R W r h t.
    page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==>
    accepts_body R W r h ==> effect r h t ==>
    ?v. observed t keep r v h /\ v < WORD /\ law sp S R W h h 0 v) ==>
  body_effect image p sp depth out inputs F fence dest resume A B ring request change reply entry (ordinary_result law)
proof
  intro; apply page_call "suffix" "accepts_body" "effect"
  { assumption } { assumption } { assumption } { assumption } { assumption }
  intro; use h7 "S" "R" "W" "r" "h" "Mach u z c q m a b"
  use page_observed_regs "keep" "r" "v" "h" "u" "z" "c" "q" "m" "a" "b"
  simp [page_call_result_def, frame_identical]
qed

theorem page_call_paired: !suffix accepts_body effect keep image p sp depth out inputs fence dest resume A B ring request change reply entry law.
  suffix_at dest suffix image ==> aligned dest ==> resume < dest ==> conforms accepts_body effect suffix ==>
  keep <= 31 ==>
  (!S R W r h. page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==> accepts_body R W r h) ==>
  (!S R W r h u z c q m a b.
    page_call_ready image p sp depth out inputs fence resume A B entry S R W r h ==>
    accepts_body R W r h ==> effect r h (Mach u z c q m a b) ==>
    ?v. observed (Mach u z c q m a b) keep r v h /\ v < WORD /\ u 1 < WORD /\ law sp S R W h h v (u 1)) ==>
  body_effect image p sp depth out inputs T fence dest resume A B ring request change reply entry (ordinary_result law)
proof
  intro; apply page_call "suffix" "accepts_body" "effect"
  { assumption } { assumption } { assumption } { assumption } { assumption }
  intro; use h7 "S" "R" "W" "r" "h" "u" "z" "c" "q" "m" "a" "b"
  use page_observed_regs "keep" "r" "v" "h" "u" "z" "c" "q" "m" "a" "b"
  simp [page_call_result_def, frame_identical]
qed

define page_inputs_kept depth out inputs enter =
  !sp r entry. tracks_counts depth out inputs sp r entry ==>
    tracks_counts depth out inputs sp r (enter entry);

theorem page_inputs_first: !depth out inputs.
  page_inputs_kept depth out inputs (\entry. entry)
proof unfold [page_inputs_kept_def]; intro; assumption qed

theorem page_inputs_step: !depth out inputs stack data width cap slot enter.
  out + 24 + inputs * 8 <= slot ==> slot + 8 <= depth ==>
  page_inputs_kept depth out inputs enter ==>
  page_inputs_kept depth out inputs (scope_inputs stack data width cap slot enter)
proof
  intro; unfold_at h3 [page_inputs_kept_def]; unfold [page_inputs_kept_def, scope_inputs_def]; intro
  apply h3; unfold_at h4 [tracks_counts_def]; unfold [tracks_counts_def]; intro
  unfold_at h5 [inside_page_def]; use h4 "S'" "R'" "W'" "h'"
  rewrite [h10]
  apply counts_after_store "slot" "depth" "out" "inputs" "sp" "r" "R'" "W'" "h'" "n * width" >> assumption
qed

theorem page_input_words: !slot enter image p sp depth out inputs fence resume A B r h S R W u m.
  slot = out + 24 + inputs * 8 ==> page_inputs_kept depth out inputs enter ==>
  frame_inputs image p sp depth out inputs slot A B r h ==>
  page_call_ready image p sp depth out inputs fence resume A B
    (enter (entry_save depth out inputs A B r h)) S R W u m ==>
  !i. i < inputs ==> u i = r i /\ u i < WORD
proof
  intro; unfold_at h2 [page_inputs_kept_def]
  have incoming "tracks_counts depth out inputs sp r (entry_save depth out inputs A B r h)"
  { unfold [tracks_counts_def]; intro
    apply counts_from_entry "image" "p" "sp" "depth" "out" "inputs" "slot" "A" "B" "r" "h" "S'" >> assumption }
  use h2 "sp" "r" "entry_save depth out inputs A B r h"
  unfold_at h4 [page_call_ready_def]; unfold_at h6 [tracks_counts_def]
  have saved "saved_counts depth out inputs sp r R W m" { apply h6 "S"; assumption }
  unfold_at saved [saved_counts_def]; unfold_at h3 [frame_inputs_def]
  use h12 "i"; use h16 "i"; use h21 "i"; split >> arith
qed

define scalar_match r h x s g t first second =
  first ==> ?v. observed x 16 r v h /\ v < WORD /\ (second <=> observed t 16 s v g);

theorem scalar_same: !r h x s g t v.
  v < WORD ==> scalar_match r h x s g t (observed x 16 r v h) (observed t 16 s v g)
proof
  intro; unfold [scalar_match_def]; intro; exists "v"; simp
qed

theorem scalar_value: !first r h u z c q m a b s g t second.
  scalar_match r h (Mach u z c q m a b) s g t first second ==> first ==>
  observed (Mach u z c q m a b) 16 r (u 0) h /\ u 0 < WORD /\
    (second <=> observed t 16 s (u 0) g)
proof
  intro; unfold_at h1 [scalar_match_def]; use h1
  have same "u 0 = v" { unfold_at h3 [observed_def]; assumption }
  rewrite [same]; conjs >> assumption
qed

define scalar_contract inputs accepts_body effect =
  (!R W r h. (!i. i < inputs ==> r i < WORD) ==> accepts_body R W r h) /\
  (!r h x s g t. (!i. i < inputs ==> s i = r i /\ r i < WORD) ==>
    scalar_match r h x s g t (effect r h x) (effect s g t));

define scalar_reply inputs effect (original:num -> num) (sp:num) (S:page_stack)
  (R:num -> bool) (W:num -> bool) (h:num -> num) m (value:num) status =
  m = h /\ value = 0 /\
  (!s g t. (!i. i < inputs ==> s i = original i) ==> (effect s g t <=> observed t 16 s status g));

theorem scalar_observation: !accepts_body inputs effect original sp S R W r h t.
  scalar_contract inputs accepts_body effect ==>
  (!i. i < inputs ==> r i = original i /\ r i < WORD) ==> effect r h t ==>
  ?v. observed t 16 r v h /\ v < WORD /\ scalar_reply inputs effect original sp S R W h h 0 v
proof
  intro; use mach_cases "t"; unfold_at h3 [h4]; rewrite [h4]
  unfold_at h1 [scalar_contract_def]
  have all "!s g y. (!i. i < inputs ==> s i = original i) ==> observed (Mach x0 x1 x2 x3 x4 x5 x6) 16 r (x0 0) h /\ x0 0 < WORD /\ (effect s g y <=> observed y 16 s (x0 0) g)"
  { intro; have agrees "!i. i < inputs ==> s i = r i /\ r i < WORD"
    { intro; use h2 "i"; use h6 "i"; split >> arith }
    apply scalar_value "effect r h (Mach x0 x1 x2 x3 x4 x5 x6)" { apply h5; assumption } { assumption } }
  have own "!i. i < inputs ==> original i = original i" { simp }
  use all "original" "h" "t"
  exists "x0 0"; split { assumption }; split { assumption }
  unfold [scalar_reply_def]; split { simp }; split { simp }
  intro; use all "s" "g" "t'"; assumption
qed

define scalar_page selector create flags remove ring answer depth out inputs slot leave effect image =
  !p sp A B r z c h a b.
    frame_inputs image p sp depth out inputs slot A B r h ==>
    executes ring (page_request selector create flags remove (owned_after A B))
      (page_change selector create p (extent image)) answer A B (Mach r z c p h a b)
      (frame_exit depth out inputs F sp A B r h
        (leave (written_result F out (ordinary_result (scalar_reply inputs effect r)))));

theorem scalar_page_wrap: !suffix accepts_body fence dest resume enter selector create flags remove ring answer depth out inputs slot leave effect image.
  suffix_at dest (join suffix End) image ==> aligned dest ==> resume < dest ==>
  conforms accepts_body effect suffix ==> slot = out + 24 + inputs * 8 ==>
  page_inputs_kept depth out inputs enter ==> scalar_contract inputs accepts_body effect ==>
  page_wrapper selector create flags remove ring answer depth out inputs F slot fence dest resume enter leave image ==>
  scalar_page selector create flags remove ring answer depth out inputs slot leave effect image
proof
  intro
  have actual "suffix_at dest suffix image"
  { unfold_at h1 [suffix_at_def, grouped_size, extent_def]; unfold [suffix_at_def]; split { arith }
    intro; use h9 "h" "p"; use grouped_load "suffix" "End" "h" "p + dest"; assumption }
  unfold_at h8 [page_wrapper_def]; unfold [scalar_page_def]; intro
  apply h8 { assumption } { apply page_environment }
  apply page_call_observed "suffix" "accepts_body" "effect" "16"
  { assumption } { assumption } { assumption } { assumption } { arith }
  { intro; unfold_at h7 [scalar_contract_def]; apply h7; intro
    use page_input_words "slot" "enter" "image" "p" "sp" "depth" "out" "inputs" "fence" "resume" "A" "B" "r" "h" "S" "R" "W" "r'" "h'"
    use h13 "i"; assumption }
  { intro; apply scalar_observation "accepts_body" { assumption }
    { apply page_input_words "slot" "enter" "image" "p" "sp" "depth" "out" "inputs" "fence" "resume" "A" "B" "r" "h" "S" "R" "W" "r'" "h'" >> assumption }
    { assumption } }
qed
