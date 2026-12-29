define body_end image p sp out fence S A B R W h both resume meaning U V t =
  ?L. page_book S L A B U V /\ frame_code image p V (memory t) /\
  frame_words sp out fence h (memory t) /\
  (?r z c a b. t = Mach r z c (p + resume) (memory t) a b /\ r 31 = sp /\
    r 0 < WORD /\ (both ==> r 1 < WORD) /\
    ((if both then r 1 else r 0) = 0 ==> L = NoPages) /\
    meaning sp S R W h L U V (memory t) (if both then r 0 else 0) (if both then r 1 else r 0));

define body_effect image p sp depth out inputs both fence dest resume A B ring request change reply entry meaning =
  !S R W r z c h a b.
    scope_ok image p sp depth out fence A B ==> frame_code image p W h ==> page_ledger S A B R W ==>
    entry sp S R W h ==> r 31 = sp ==> r 30 = p + resume ==>
    (!i. i < inputs ==> r i = load 8 h (sp + out + 24 + i * 8)) ==>
    passage ring request change reply R W (Mach r z c (p + dest) h a b)
      (body_end image p sp out fence S A B R W h both resume meaning);

define written_result both out meaning sp S R W h L U V m =
  (?g. framed (byte_in (sp + out + 8) 16) g m /\
     meaning sp S R W h L U V g (if both then load 8 m (sp + out + 16) else 0) (load 8 m (sp + out + 8)));

theorem frame_region: !W sp depth k n h m.
  k + n <= depth ==> permits W sp depth ==> framed (byte_in (sp + k) n) h m ==> framed W h m
proof
  intro; apply frame_widen "byte_in (sp + k) n" { assumption }
  intro; apply permitted "W" "sp" "depth" { assumption }
  unfold_at h4 [byte_in_def]; unfold [byte_in_def]; split >> arith
qed

theorem written_code: !image p sp depth out fence A B S L R W h m.
  scope_ok image p sp depth out fence A B ==> page_book S L A B R W ==>
  frame_code image p W h ==> framed (byte_in (sp + out + 8) 16) h m ==>
  frame_code image p W m
proof
  intro; unfold_at h1 [scope_ok_def, frame_space_def]
  use frame_permissions "S" "L" "A" "B" "R" "W" "sp" "depth"
  have shift "sp + out + 8 = sp + (out + 8)" { arith }
  unfold_at h4 [shift]; apply frame_code_step "image" "p" "W" "h" { assumption }
  apply frame_region "W" "sp" "depth" "out + 8" "16" >> { assumption | arith }
qed

theorem written_end: !image p sp depth out fence A B S L R W U V h g m both resume meaning r z c a b.
  scope_ok image p sp depth out fence A B ==> page_book S L A B U V ==> frame_code image p V g ==>
  frame_words sp out fence h g ==> framed (byte_in (sp + out + 8) 16) g m ==>
  r 31 = sp ==> r 0 < WORD ==> (both ==> r 1 < WORD) ==>
  meaning sp S R W h L U V g (if both then r 0 else 0) (if both then r 1 else r 0) ==>
  load 8 m (sp + out + 8) = (if both then r 1 else r 0) ==>
  (both ==> load 8 m (sp + out + 16) = r 0) ==>
  ((if both then r 1 else r 0) = 0 ==> L = NoPages) ==>
  scope_end image p resume sp out fence S A B R W h (written_result both out meaning)
    U V (Mach r z c (p + resume) m a b)
proof
  intro; unfold [scope_end_def]; rewrite [stack_top_def, place_of_def, memory_def]
  conjs { assumption } { simp }
  { apply written_code "image" "p" "sp" "depth" "out" "fence" "A" "B" "S" "L" "U" "V" "g" >> assumption }
  exists "L"; split
  { unfold [scope_back_def]; conjs
    { assumption }
    { apply frame_before "g" { assumption }; apply frame_narrow; assumption }
    { rewrite [h10]; by_cases "both" { use h8; simp; assumption } { simp; assumption } }
    { rewrite [h10]; assumption } }
  unfold [written_result_def]
  exists "g"; split { assumption }
  have actual "(if both then load 8 m (sp + out + 16) else 0) = (if both then r 0 else 0)"
  { by_cases "both" { use h11; simp; assumption } { simp } }
  rewrite [actual, h10]; assumption
qed

theorem passage_equation: !s t ring request change reply R W P.
  s = t ==> passage ring request change reply R W t P ==> passage ring request change reply R W s P
proof intro; rewrite [h1]; assumption qed

theorem frame_receive: !image p sp depth out fence A B S R W h both resume stop meaning ring request change reply U V t.
  frame_result both depth out resume stop image ==>
  scope_ok image p sp depth out fence A B ==> page_ledger S A B R W ==>
  body_end image p sp out fence S A B R W h both resume meaning U V t ==>
  passage ring request change reply U V t
    (scope_end image p stop sp out fence S A B R W h (written_result both out meaning))
proof
  intro; unfold_at h4 [body_end_def]
  have room "aligned p /\ loaded image (memory t) p /\ p + extent image < WORD /\ untouched V p (p + extent image) /\ MOD sp 16 = 0 /\ sp + depth < WORD /\ permits V sp depth"
  { unfold_at h2 [scope_ok_def, frame_space_def]; unfold_at h5 [frame_code_def]
    use frame_permissions "S" "L" "A" "B" "U" "V" "sp" "depth"; conjs >> assumption }
  cases room
  unfold_at h1 [frame_result_def]
  apply passage_equation "t" "Mach r z c (p + resume) (memory t) a b" { assumption }
  apply passage_at "\y. ?m. y = Mach r z c (p + stop) m a b /\ framed (byte_in (sp + out + 8) 16) (memory t) m /\ load 8 m (sp + out + 8) = (if both then r 1 else r 0) /\ (both ==> load 8 m (sp + out + 16) = r 0)"
  { apply h1 >> assumption }
  intro; apply passage_now; rewrite [h20]
  apply written_end "image" "p" "sp" "depth" "out" "fence" "A" "B" "S" "L" "R" "W" "U" "V" "h" "memory t" >> assumption
qed

theorem frame_use: !inputs both image p sp depth out fence dest start resume stop A B ring request change reply entry meaning.
  frame_call inputs depth out start dest resume image ==>
  frame_result both depth out resume stop image ==>
  body_effect image p sp depth out inputs both fence dest resume A B ring request change reply entry meaning ==>
  scope_run image p sp depth out fence start stop A B ring request change reply entry (written_result both out meaning)
proof
  intro; unfold [scope_run_def]; intro
  have ready "aligned p /\ loaded image h p /\ p + extent image < WORD /\ untouched W p (p + extent image) /\ MOD sp 16 = 0 /\ sp + depth < WORD /\ permits R sp depth"
  { unfold_at h4 [scope_ok_def, frame_space_def]; unfold_at h6 [frame_code_def]
    use frame_open_permissions "S" "A" "B" "R" "W" "sp" "depth"; conjs >> assumption }
  cases ready
  unfold_at h1 [frame_call_def]
  apply passage_at "\t. ?u. t = Mach u z c (p + dest) h a b /\ u 31 = sp /\ u 30 = p + resume /\ (!i. i < inputs ==> u i = load 8 h (sp + out + 24 + i * 8))"
  { apply h1 >> assumption }
  intro; rewrite [h16]
  apply passage_follow "body_end image p sp out fence S A B R W h both resume meaning"
  { unfold_at h3 [body_effect_def]; apply h3 >> assumption }
  intro; apply frame_receive "image" "p" "sp" "depth" "out" "fence" "A" "B" "S" "R" "W" "h" "both" "resume" >> assumption
qed

define entry_save depth out inputs A B (r:num -> num) h sp S R W g =
  S = NoPages /\ R = A /\ W = B /\ framed (byte_in sp depth) h g /\
  load 8 g (sp + out) = r 30 /\ (!i. i < inputs ==> load 8 g (sp + out + 24 + i * 8) = r i);

define frame_exit depth out inputs both sp A B r h effect U V t =
  ?g L u z c m a b.
    t = Mach u z c (r 30) m a b /\ u 31 = r 31 /\ u 30 = r 30 /\
    entry_save depth out inputs A B r h sp NoPages A B g /\
    effect sp NoPages A B g L U V m /\
    page_ledger L A B U V /\ ((U = A /\ V = B) <=> L = NoPages) /\
    u (if both then 1 else 0) = load 8 m (sp + out + 8) /\
    (both ==> u 0 = load 8 m (sp + out + 16)) /\
    u (if both then 1 else 0) < WORD /\
    (u (if both then 1 else 0) = 0 ==> U = A /\ V = B);

theorem frame_done: !depth out inputs both sp A B r h effect U V g L u z c m a b.
  entry_save depth out inputs A B r h sp NoPages A B g ==>
  effect sp NoPages A B g L U V m ==> page_ledger L A B U V ==>
  load 8 m (sp + out) = r 30 ==> u 31 = r 31 ==> u 30 = load 8 m (sp + out) ==>
  u (if both then 1 else 0) = load 8 m (sp + out + 8) ==>
  (both ==> u 0 = load 8 m (sp + out + 16)) ==>
  load 8 m (sp + out + 8) < WORD ==>
  (load 8 m (sp + out + 8) = 0 ==> L = NoPages) ==>
  frame_exit depth out inputs both sp A B r h effect U V (Mach u z c (load 8 m (sp + out)) m a b)
proof
  intro; use page_restored "L" "A" "B" "U" "V"
  unfold [frame_exit_def]; exists "g" "L" "u" "z" "c" "m" "a" "b"
  conjs { rewrite [h4] } { assumption } { rewrite [h6, h4] }
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { rewrite [h7]; assumption }
  intro; unfold_at h12 [h7]; use h10
  have restored "U = A /\ V = B" { rewrite [h11]; assumption }
  assumption
qed

theorem frame_leave: !depth out inputs both sp A B r h effect image p slot leave g ring request change reply U V t.
  frame_return both depth out leave image ==> scope_ok image p sp depth out slot A B ==>
  r 31 = sp + depth ==> MOD (r 31) 16 = 0 ==> r 30 < WORD ==>
  entry_save depth out inputs A B r h sp NoPages A B g ==>
  scope_end image p leave sp out slot NoPages A B A B g effect U V t ==>
  passage ring request change reply U V t (frame_exit depth out inputs both sp A B r h effect)
proof
  intro; unfold_at h7 [scope_end_def]; unfold_at h10 [scope_back_def]
  have rest "page_ledger L A B U V" { apply page_finish; assumption }
  have original "load 8 g (sp + out) = r 30" { unfold_at h6 [entry_save_def]; assumption }
  have link "load 8 (memory t) (sp + out) = r 30"
  { use frame_link "sp" "out" "slot" "g" "memory t"; rewrite [h15, original] }
  have ok "load 8 (memory t) (sp + out) < WORD" { rewrite [link]; assumption }
  have high "MOD (sp + depth) 16 = 0" { unfold_at h4 [h3]; assumption }
  unfold_at h2 [scope_ok_def, frame_space_def]; unfold_at h9 [frame_code_def]
  use frame_open_permissions "L" "A" "B" "U" "V" "sp" "depth"
  apply passage_resume "sp" "p + leave" { assumption } { assumption }
  intro
  apply passage_at "\y. ?u. y = Mach u z c (load 8 (memory t) (sp + out)) (memory t) a b /\ u 31 = sp + depth /\ u 30 = load 8 (memory t) (sp + out) /\ u (if both then 1 else 0) = load 8 (memory t) (sp + out + 8) /\ (both ==> u 0 = load 8 (memory t) (sp + out + 16))"
  { unfold_at h1 [frame_return_def]; apply h1 >> assumption }
  intro; apply passage_now; rewrite [h26]
  apply frame_done "depth" "out" "inputs" "both" "sp" "A" "B" "r" "h" "effect" "U" "V" "g" "L" >> { assumption | arith }
qed

theorem frame_start: !image p sp depth out inputs both slot first leave A B ring request change reply r z c h a b effect.
  frame_in inputs depth out first image ==> frame_return both depth out leave image ==>
  scope_ok image p sp depth out slot A B ==> frame_code image p B h ==>
  r 31 = sp + depth ==> MOD (r 31) 16 = 0 ==> r 30 < WORD ==> (!i. i < inputs ==> r i < WORD) ==>
  scope_run image p sp depth out slot first leave A B ring request change reply
    (entry_save depth out inputs A B r h) effect ==>
  passage ring request change reply A B (Mach r z c p h a b)
    (frame_exit depth out inputs both sp A B r h effect)
proof
  intro
  apply passage_at "\t. ?u m. t = Mach u z c (p + first) m a b /\ u 31 = sp /\ framed (byte_in sp depth) h m /\ load 8 m (sp + out) = r 30 /\ (!i. i < inputs ==> load 8 m (sp + out + 24 + i * 8) = r i)"
  { unfold_at h3 [scope_ok_def, frame_space_def]; unfold_at h4 [frame_code_def]
    unfold_at h1 [frame_in_def]; apply h1 >> { assumption | arith } }
  intro; rewrite [h10]
  have saved "entry_save depth out inputs A B r h sp NoPages A B m"
  { unfold [entry_save_def]; conjs >> { assumption | simp } }
  have active "frame_code image p B m"
  { apply frame_code_step "image" "p" "B" "h" { assumption }
    unfold_at h3 [scope_ok_def]; apply frame_widen "byte_in sp depth" { assumption }
    intro; apply permitted "B" "sp" "depth" >> assumption }
  apply passage_follow "scope_end image p leave sp out slot NoPages A B A B m effect"
  { unfold_at h9 [scope_run_def]; apply h9 >> { assumption | apply page_start } }
  intro
  apply frame_leave "depth" "out" "inputs" "both" "sp" "A" "B" "r" "h" "effect" "image" "p" "slot" "leave" "m" >> assumption
qed

define frame_inputs image p sp depth out inputs slot A B (r:num -> num) h =
  scope_ok image p sp depth out slot A B /\ frame_code image p B h /\
  r 31 = sp + depth /\ MOD (r 31) 16 = 0 /\ r 30 < WORD /\ (!i. i < inputs ==> r i < WORD);

define executes ring request change reply R W t P =
  passage ring request change reply R W t P /\ page_possible ring request change reply R W t P;

theorem executes_intro: !ring request change reply R W t P.
  passage ring request change reply R W t P ==> executes ring request change reply R W t P
proof intro; unfold [executes_def]; split { assumption }; apply passage_possible; assumption qed

define page_wrapper selector create flags remove ring answer depth out inputs both slot fence dest resume enter leave image =
  !p sp A B r z c h a b request change (reply:(num -> num) -> num -> num -> (num -> num) -> bool -> bool) meaning.
    frame_inputs image p sp depth out inputs slot A B r h ==>
    admits_pages selector create flags remove ring answer A B p (extent image) request change reply ==>
    body_effect image p sp depth out inputs both fence dest resume A B ring request change reply
      (enter (entry_save depth out inputs A B r h)) meaning ==>
    executes ring request change reply A B (Mach r z c p h a b)
      (frame_exit depth out inputs both sp A B r h (leave (written_result both out meaning)));

theorem page_wrap: !first start stop end_at selector create flags remove ring answer depth out inputs both slot fence dest resume enter leave image.
  frame_in inputs depth out first image ==>
  frame_call inputs depth out start dest resume image ==>
  frame_result both depth out resume stop image ==>
  frame_return both depth out end_at image ==>
  scope_chain selector create flags remove ring answer depth out slot first end_at fence start stop enter leave image ==>
  page_wrapper selector create flags remove ring answer depth out inputs both slot fence dest resume enter leave image
proof
  intro; unfold [page_wrapper_def]; intro
  unfold_at h6 [frame_inputs_def]; apply executes_intro
  apply frame_start "image" "p" "sp" "depth" "out" "inputs" "both" "slot" "first" "end_at"
  { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  unfold_at h5 [scope_chain_def]
  apply h5 { assumption }; apply frame_use "inputs" "both" "image" "p" "sp" "depth" "out" "fence" "dest" "start" "resume" >> assumption
qed
