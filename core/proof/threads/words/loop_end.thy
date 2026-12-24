theorem loop_bytes_run: !a n h Y N k. a < 256 ==> 0 < n ==> n < WORD ==> loaded loop_bytes h 4096 ==> words_new n h ==>
  late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k ==> counter (core (Y 0)) = 65536 ==>
  bank (core (Y 0)) 0 = MOD (a + n) 256 /\ newest N h k 8192 = MOD (a + n) 256
proof
  intro; have t2 "within 4096 4172 (fetch h) = loop_code /\ text_act 4096 4172 h one_door = loop_act" { apply loop_text; assumption }; cases t2
  have e1 "within 4096 4172 (fetch h) = loop_code" { assumption }; have e2 "text_act 4096 4172 h one_door = loop_act" { assumption }
  have l "late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k" { assumption }; unfold_at l [e1, e2]
  apply loop_runs "a" "n" "h" "Y" "N" "k" >> assumption
qed

theorem loop_bytes_end: !a n h. 0 < n ==> n < WORD ==> loaded loop_bytes h 4096 ==>
  ?Y N k. late (within 4096 4172 (fetch h)) (text_act 4096 4172 h one_door) h (n + 1) (loop_start a n) no_notes 0 Y N k /\ counter (core (Y 0)) = 65536
proof
  intro; have t2 "within 4096 4172 (fetch h) = loop_code /\ text_act 4096 4172 h one_door = loop_act" { apply loop_text; assumption }; cases t2
  have e1 "within 4096 4172 (fetch h) = loop_code" { assumption }; have e2 "text_act 4096 4172 h one_door = loop_act" { assumption }
  rewrite [e1, e2]; apply loop_ends >> assumption
qed
