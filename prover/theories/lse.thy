define lse_save =
  Cons (Subsp 48) (Cons (Strx 0 0) (Cons (Strx 1 8) (Cons (Strx 2 16)
    (Cons (Strx 30 24) (Cons (Strx 8 32) (Cons (Mov 0 8) (Cons (Adr 9 60) (Cons (Blr 9) Nil))))))));

define lse_restore =
  Cons (Mov 9 0) (Cons (Ldrx 0 0) (Cons (Ldrx 1 8) (Cons (Ldrx 2 16)
    (Cons (Ldrx 30 24) (Cons (Ldrx 8 32) (Cons (Addsp 48) (Cons (Mov 10 8) Nil)))))));

define lse_return =
  Cons (Cmp 10 8) (Cons (Bne 18446744073709551536) (Cons (Mov 0 10) (Cons Ret Nil)));

compute lse_ldar = split_word 3370122248 End [split_word_def];
compute lse_casal = split_word 3370843145 End [split_word_def];
compute lse_prefix = assemble lse_save [lse_save_def, split_word_def];
compute lse_suffix = assemble lse_restore [lse_restore_def, split_word_def];
compute lse_leave = assemble lse_return [lse_return_def, split_word_def];

define lse_image image = join lse_ldar (join lse_prefix (join lse_suffix (join lse_casal (join lse_leave image))));

theorem lse_sizes:
  blen lse_ldar = 4 /\ blen lse_prefix = 36 /\ blen lse_suffix = 32 /\
  blen lse_casal = 4 /\ blen lse_leave = 16 /\
  size lse_save = 36 /\ size lse_restore = 32 /\ size lse_return = 16
proof
  simp [lse_ldar_def, lse_prefix_def, lse_suffix_def, lse_casal_def, lse_leave_def,
        lse_save_def, lse_restore_def, lse_return_def, size_def, blen_def]
qed

theorem lse_prefix_decode: !h p. aligned p /\ loaded lse_prefix h p ==> installed lse_save (fetch h) p
proof
  unfold [lse_prefix_def, lse_save_def]
  repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } }
  apply load_nil
qed

theorem lse_suffix_decode: !h p. aligned p /\ loaded lse_suffix h p ==> installed lse_restore (fetch h) p
proof
  unfold [lse_suffix_def, lse_restore_def]
  repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } }
  apply load_nil
qed

theorem lse_leave_decode: !h p. aligned p /\ loaded lse_leave h p ==> installed lse_return (fetch h) p
proof
  unfold [lse_leave_def, lse_return_def]
  repeat { apply load_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } }
  apply load_nil
qed

theorem lse_ldar_decode: !h p. loaded lse_ldar h p ==>
  is_ldar (lse_insn h p) /\ lse_rn (lse_insn h p) = 0 /\ lse_rt (lse_insn h p) = 8
proof
  intro; unfold_at h1 [lse_ldar_def, loaded_def, add_assoc]
  simp [lse_insn_def, is_ldar_def, lse_rn_def, lse_rt_def, word_def]
qed

theorem lse_casal_decode: !h p. loaded lse_casal h p ==>
  is_casal (lse_insn h p) /\ lse_rn (lse_insn h p) = 0 /\
  lse_rs (lse_insn h p) = 10 /\ lse_rt (lse_insn h p) = 9
proof
  intro; unfold_at h1 [lse_casal_def, loaded_def, add_assoc]
  simp [lse_insn_def, is_casal_def, lse_rn_def, lse_rs_def, lse_rt_def, word_def]
qed
