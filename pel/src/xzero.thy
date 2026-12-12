theorem xzero_bit: !n a. bitw xor_bit n a a = 0
proof
  apply num_induct
  { simp }
  { intro; simp [xor_bit_def]; arith }
qed

theorem xzero: !a. BXOR a a = 0
proof intro; unfold [BXOR_def]; apply xzero_bit qed
