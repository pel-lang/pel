
define private_rep h v g =
  ledger_ok v g /\ 1023 <= sq_len h /\ sq_at h 256 = ledger_rank 256 v /\
  (!i. i < 256 ==> sq_at h (257 + i) = g i /\
    (~(sq_at h (spec_bucket i) = 0) <=> ledger_live v i) /\
    (ledger_live v i ==> sq_at h (513 + spec_bucket i) = v i));

theorem private_sound: ledger_sound private_rep
proof unfold [ledger_sound_def, private_rep_def]; intro; split >> assumption qed

theorem private_count: !h v g. private_rep h v g ==> sq_at h 256 = ledger_rank 256 v
proof unfold [private_rep_def]; intro; assumption qed

theorem bucket_small: !i. i < 256 ==> spec_bucket i < 256
proof
  intro
  have div "i = 16 * DIV i 16 + MOD i 16 /\ MOD i 16 < 16" { apply div_mod; arith }
  unfold [spec_bucket_def]; arith
qed

theorem bucket_distinct: !i j. i < 256 /\ j < 256 /\ ~(i = j) ==> ~(spec_bucket i = spec_bucket j)
proof
  unfold [spec_bucket_def]; intro
  have a "i = 16 * DIV i 16 + MOD i 16 /\ MOD i 16 < 16" { apply div_mod; arith }
  have b "j = 16 * DIV j 16 + MOD j 16 /\ MOD j 16 < 16" { apply div_mod; arith }
  cases "MOD i 16 = MOD j 16" { arith } { arith }
qed

theorem hash_key: !h v g i. private_rep h v g /\ i < 256 ==>
    sq_at h (257 + i) = g i /\
    (~(sq_at h (spec_bucket i) = 0) <=> ledger_live v i) /\
    (ledger_live v i ==> sq_at h (513 + spec_bucket i) = v i)
proof unfold [private_rep_def]; intro; apply h4; assumption qed

theorem private_read: !q h v g. private_rep h v g /\ sq_at q 0 < 256 ==>
  (spec_present q h <=> ledger_live v (sq_at q 0)) /\
  spec_version q h = g (sq_at q 0) /\
  (spec_active q h <=> ledger_handle v g (sq_at q 0) (sq_at q 1)) /\
  (ledger_live v (sq_at q 0) ==> sq_at h (spec_cell q h) = v (sq_at q 0))
proof
  intro; use hash_key "h" "v" "g" "sq_at q 0"
  simp [spec_present_def, spec_version_def, spec_active_def, spec_cell_def, ledger_handle_def, h3, h4]
  assumption
qed

theorem private_ok: !h v g. private_rep h v g ==> ledger_ok v g /\ 1023 <= sq_len h
proof unfold [private_rep_def]; intro; split >> assumption qed
