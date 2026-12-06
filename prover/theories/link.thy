theorem back_diff: !n. n <= WORD ==> BACK n = DIFF WORD n
proof
  intro
  note a back_spec "n"
  note b diff_spec "WORD" "n"
  arith
qed

theorem cond_split: !c x (y:num).
  c /\ (if c then x else y) = x \/ ~c /\ (if c then x else y) = y
proof intro; cases "c:bool" >> simp qed
