theorem pair_bytes_run: !a h Y N k. a < 256 ==> loaded pair_bytes h 4096 ==>
  ~(MOD (load 8 h 8200) WORD = 7) ==> ~(MOD (load 8 h 8208) WORD = 7) ==>
  late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k ==> counter (core (Y 0)) = 65536 ==>
  bank (core (Y 0)) 0 = result a /\ newest N h k 8192 = a /\ newest N h k 8193 = result a
proof
  intro; note t pair_text "h"; have t2 "within 4096 4156 (fetch h) = pair_code /\ text_act 4096 4156 h one_door = pair_act" { apply t; assumption }; cases t2
  have e1 "within 4096 4156 (fetch h) = pair_code" { assumption }; have e2 "text_act 4096 4156 h one_door = pair_act" { assumption }
  have l "late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k" { assumption }; unfold_at l [e1, e2]
  have c "counter (core (Y 0)) = 65536" { assumption }
  apply pair_runs "a" "h" "Y" "N" "k" >> { assumption | { rewrite [c]; simp [pair_act_def] } }
qed

theorem pair_rest: !p. pair_act p = Rest ==> p = 65536
proof
  intro; unfold_at h1 [pair_act_def]
  by_cases "p = 4100" { simp_at h1 [h2]; absurd }
  by_cases "p = 4104" { simp_at h1 [h3]; absurd }
  by_cases "p = 4124" { simp_at h1 [h4]; absurd }
  by_cases "p = 4148" { simp_at h1 [h5]; absurd }
  by_cases "p = 65536" { assumption }
  simp_at h1 [h2, h3, h4, h5, h6]; absurd
qed

theorem pair_bytes_end: !a h. a < 256 ==> loaded pair_bytes h 4096 ==>
  ?Y N k. late (within 4096 4156 (fetch h)) (text_act 4096 4156 h one_door) h 2 (pair_start a) no_notes 0 Y N k /\ counter (core (Y 0)) = 65536
proof
  intro; have t2 "within 4096 4156 (fetch h) = pair_code /\ text_act 4096 4156 h one_door = pair_act" { apply pair_text; assumption }; cases t2
  have e1 "within 4096 4156 (fetch h) = pair_code" { assumption }; have e2 "text_act 4096 4156 h one_door = pair_act" { assumption }
  have e "?Y N k. late pair_code pair_act h 2 (pair_start a) no_notes 0 Y N k /\ pair_act (counter (core (Y 0))) = Rest" { apply pair_ends; assumption }
  cases e; exists "Y"; exists "N"; exists "k"; rewrite [e1, e2]; split { assumption } { apply pair_rest; assumption }
qed
