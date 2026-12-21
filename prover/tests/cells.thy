theorem indirect_cell_bound:
  !s t k (P:num -> num -> bool).
    sq_len s = 2 ==> sq_len t = sq_len s ==> (?i. P i k) ==>
      sq_at (sq_put (sq_put t 0 1) 1 k) 0 = 1 /\
      (?i. P i (sq_at (sq_put (sq_put t 0 1) 1 k) 1))
proof intro; regs; conjs >> { assumption | { exists "i"; assumption } | simp [] } qed

theorem indirect_cell_outside:
  !s t k. sq_len s = 1 ==> sq_len t = sq_len s ==>
    sq_at (sq_put (sq_put t 0 1) 1 k) 0 = 1 /\
    sq_at (sq_put (sq_put t 0 1) 1 k) 1 = sq_at t 1
proof intro; regs; conjs >> { assumption | simp [] } qed
