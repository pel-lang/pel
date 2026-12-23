theorem read_answer: !u r a m. observed u 16 r a m ==> answer_word u = a
proof
  apply mach_induct; intro
  unfold_at h1 [observed_def]; simp [answer_word_def]
qed

theorem actual_call: !R W r z c p h nf vf t.
  invocation body R W r z c p h nf vf t ==> admitted R W r h ==> expected r h t
proof
  intro; note valid delivered
  unfold_at valid [guaranteed_def, certified_def]
  have fact "runs R W (Mach r z c p h nf vf) t /\ expected r h t /\ promises 16 laws r h t"
  { apply h4 >> assumption }
  cases fact; assumption
qed

define state_ok action sent total trimmed clean durable =
  (action = 2 ==> trimmed) /\
  (action = 3 ==> clean) /\
  (action = 3 ==> sent < total) /\
  (action = 4 ==> clean) /\
  (action = 4 ==> sent = total) /\
  (action = 5 ==> durable) /\
  (action = 5 ==> sent = total);

define after_event before trimmed clean (r:num -> num) (h:num -> num) val (m:num -> num) =
  state_ok val (r 3) (r 4)
    (trimmed \/ (r 0 = 1 /\ r 1 = 1))
    (clean \/ (trimmed /\ r 0 = 2 /\ r 1 = 1))
    (clean /\ r 0 = 4 /\ r 1 = 1 /\ before = r 4);

theorem steady: !r. append_input r ==> lowered r = r
proof
  intro; unfold_at h1 [append_input_def]
  have first "MOD (r 0) 256 = r 0" { apply mod_small; arith }
  have second "MOD (r 1) 256 = r 1" { apply mod_small; arith }
  have kept0 "UPDATE r 0 (MOD (r 0) 256) = r" { apply keep_same; assumption }
  have kept1 "UPDATE r 1 (MOD (r 1) 256) = r" { apply keep_same; assumption }
  rewrite [lowered_def, kept0, kept1, reflexive]
qed

theorem step_order: !R W r h t before trimmed clean durable.
  append_input r ==> admitted R W r h ==>
  state_ok (r 0) before (r 4) trimmed clean durable ==>
  (r 2 = 0 ==> clean) ==>
  entails (expected r h t) (promises 16 (after_event before trimmed clean) r h t)
proof
  intro; have calm "lowered r = r" { apply steady; assumption }
  unfold_at h1 [append_input_def]
  unfold_at h2 [admitted_def, calm, admitted_low_def]; unfold_at h3 [state_ok_def]
  unfold [expected_def]; rewrite [calm]; unfold [expected_low_def]
  repeat { apply on_branch >> intro }
  apply on_return; simp [after_event_def, state_ok_def] >> conjs >> { { apply h4; apply affirmative; assumption } | arith | { have zero "r 3 = 0" { apply affirmative; assumption }; arith } | taut }
qed

theorem all_inputs: !R W r h.
  append_input r ==> admitted R W r h
proof
  intro; have calm "lowered r = r" { apply steady; assumption }
  unfold_at h1 [append_input_def]; unfold [admitted_def, bounded_def]; rewrite [calm]
  unfold [admitted_low_def]; conjs >> { arith | { unfold [WORD_def]; arith } }
qed

theorem callable: conforms (\R W r h. append_input r) (\r h t. ?v m. observed t 16 r v m) body
proof
  note target delivered
  unfold_at target [guaranteed_def, certified_def]
  unfold_at h1 [conforms_def]
  unfold [conforms_def]; intro
  obtain "?u. reaches (within p (p + extent body) (fetch h)) R W (Mach r z c p h nf vf) u /\ runs R W (Mach r z c p h nf vf) u /\ expected r h u /\ promises 16 laws r h u"
  { apply h1 >> { assumption | { apply all_inputs; assumption } } }
  exists "u"; split { assumption }; split { assumption }
  have val "promises 16 laws r h u" { assumption }
  unfold_at val [promises_def]; exists "v"; exists "m"; assumption
qed

theorem history_order: !image tail total action sent trimmed clean durable.
  history image tail total action sent trimmed clean durable ==> image = body ==>
  (tail = 0 ==> clean) /\ state_ok action sent total trimmed clean durable
proof
  apply history_induct
  { intro; simp [state_ok_def] }
  { intro
    have prior "(r 2 = 0 ==> clean) /\ state_ok (r 0) before (r 4) trimmed clean durable" { apply h1; assumption }
    cases prior; split { intro; left; apply h7; assumption }
    have equal "image = body" { assumption }
    unfold_at h2 [equal]
    have domain "admitted R W r h" { apply all_inputs; assumption }
    have act "expected r h t" { apply actual_call "R" "W" "r" "z" "c" "p" "h" "nf" "vf" "t" >> assumption }
    have follow "entails (expected r h t) (promises 16 (after_event before trimmed clean) r h t)"
    { apply step_order "R" "W" "r" "h" "t" "before" "trimmed" "clean" "durable" >> assumption }
    have rule "promises 16 (after_event before trimmed clean) r h t"
    { unfold_at follow [entails_def]; apply h9; assumption }
    unfold_at rule [promises_def]
    have result "answer_word t = v" { apply read_answer "t" "r" "v" "m" >> assumption }
    rewrite [result]; unfold_at h10 [after_event_def]; assumption }
qed

theorem write_requires_clean: !tail total sent trimmed clean durable.
  history body tail total 3 sent trimmed clean durable ==> clean /\ sent < total
proof
  intro
  have ready "(tail = 0 ==> clean) /\ state_ok 3 sent total trimmed clean durable" { apply history_order "body" >> { assumption | simp } }
  unfold_at ready [state_ok_def]; split { apply h4; simp } { apply h5; simp }
qed

theorem confirmed_append: !tail total sent trimmed clean durable.
  history body tail total 5 sent trimmed clean durable ==> sent = total /\ durable
proof
  intro
  have ready "(tail = 0 ==> clean) /\ state_ok 5 sent total trimmed clean durable" { apply history_order "body" >> { assumption | simp } }
  unfold_at ready [state_ok_def]; split { apply h8; simp } { apply h7; simp }
qed

theorem applies: policy body
proof
  unfold [policy_def]
  split { apply callable }
  split
  { intro; apply write_requires_clean "tail" "total" "sent" "trimmed" "clean" "durable"; assumption }
  { intro; apply confirmed_append "tail" "total" "sent" "trimmed" "clean" "durable"; assumption }
qed
