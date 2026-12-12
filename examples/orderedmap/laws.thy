
define private_rep h v g =
  ledger_ok v g /\ 1023 <= sq_len h /\
  (!j. j < 257 ==> sq_at h j = ledger_rank j v) /\
  (!i. i < 256 ==> sq_at h (257 + i) = g i /\
    (ledger_live v i ==> sq_at h (513 + ledger_rank i v) = i /\ sq_at h (768 + ledger_rank i v) = v i));

theorem private_sound: ledger_sound private_rep
proof unfold [ledger_sound_def, private_rep_def]; intro; split >> assumption qed

theorem private_count: !h v g. private_rep h v g ==> sq_at h 256 = ledger_rank 256 v
proof unfold [private_rep_def]; intro; apply h3; arith qed

theorem ordered_pos: !h v g j. private_rep h v g /\ j < 257 ==> sq_at h j = ledger_rank j v
proof unfold [private_rep_def]; intro; apply h3; assumption qed

theorem ordered_key: !h v g i. private_rep h v g /\ i < 256 ==>
  sq_at h (257 + i) = g i /\
  (ledger_live v i ==> sq_at h (513 + ledger_rank i v) = i /\ sq_at h (768 + ledger_rank i v) = v i)
proof unfold [private_rep_def]; intro; apply h4; assumption qed

theorem ordered_bounded: !v g i. ledger_ok v g /\ i < 256 /\ ledger_live v i ==> ledger_rank i v < 255
proof
  intro; use ledger_strict "256" "i" "v"; unfold_at h1 [ledger_ok_def]; arith
qed

theorem ordered_inc: !h v g i. private_rep h v g /\ i < 256 ==>
  (~(sq_at h i = sq_at h (i + 1)) <=> ledger_live v i)
proof
  intro
  have a "sq_at h i = ledger_rank i v" { apply ordered_pos "h" "v" "g" "i" >> { assumption | arith } }
  have b "sq_at h (i + 1) = ledger_rank (i + 1) v" { apply ordered_pos "h" "v" "g" "i + 1" >> { assumption | arith } }
  rewrite [a, b, ledger_rank_step]; cases "ledger_live v i" { simp []; arith } { simp [] }
qed

theorem private_read: !q h v g. private_rep h v g /\ sq_at q 0 < 256 ==>
  (spec_present q h <=> ledger_live v (sq_at q 0)) /\
  spec_version q h = g (sq_at q 0) /\
  (spec_active q h <=> ledger_handle v g (sq_at q 0) (sq_at q 1)) /\
  (ledger_live v (sq_at q 0) ==> sq_at h (spec_cell q h) = v (sq_at q 0))
proof
  intro; use ordered_key "h" "v" "g" "sq_at q 0"; use ordered_inc "h" "v" "g" "sq_at q 0"
  have p "sq_at h (sq_at q 0) = ledger_rank (sq_at q 0) v" { apply ordered_pos "h" "v" "g" "sq_at q 0" >> { assumption | arith } }
  unfold [spec_present_def, spec_version_def, spec_active_def, spec_cell_def, spec_position_def, ledger_handle_def]
  unfold_at h5 [p]; simp [h3, h5]
qed

theorem private_ok: !h v g. private_rep h v g ==> ledger_ok v g /\ 1023 <= sq_len h
proof unfold [private_rep_def]; intro; split >> assumption qed

theorem ordered_distinct: !v i k. ledger_live v i /\ ledger_live v k /\ ~(i = k) ==>
  ~(ledger_rank i v = ledger_rank k v)
proof
  intro; cases "i < k"
  { use ledger_strict "k" "i" "v"; arith }
  { have lt "k < i" { arith }; use ledger_strict "i" "k" "v"; arith }
qed
