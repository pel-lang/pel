theorem written_slice: !(h:num -> num) b n i v.
  sq_of n (\j. UPDATE h (b + i) v (b + j)) = sq_put (sq_of n (\j. h (b + j))) i v
proof
  intro
  apply sq_ext
  { simp [sq_put_def] }
  { simp [sq_put_def, UPDATE_def]; intro; auto }
qed

theorem written_div_2: !v. DIV (DIV v 256) 256 = DIV v 65536
proof
  intro
  have e "DIV v 65536 = DIV (DIV v 256) 256" {
    apply arith_div "v" "65536" "DIV (DIV v 256) 256" "256 * MOD (DIV v 256) 256 + MOD v 256" >> arith
  }
  rewrite [e]
qed

theorem written_div_3: !v. DIV (DIV v 65536) 256 = DIV v 16777216
proof
  intro
  have e "DIV v 16777216 = DIV (DIV v 65536) 256" {
    apply arith_div "v" "16777216" "DIV (DIV v 65536) 256" "65536 * MOD (DIV v 65536) 256 + MOD v 65536" >> arith
  }
  rewrite [e]
qed

theorem written_div_4: !v. DIV (DIV v 16777216) 256 = DIV v 4294967296
proof
  intro
  have e "DIV v 4294967296 = DIV (DIV v 16777216) 256" {
    apply arith_div "v" "4294967296" "DIV (DIV v 16777216) 256" "16777216 * MOD (DIV v 16777216) 256 + MOD v 16777216" >> arith
  }
  rewrite [e]
qed

theorem written_div_5: !v. DIV (DIV v 4294967296) 256 = DIV v 1099511627776
proof
  intro
  have e "DIV v 1099511627776 = DIV (DIV v 4294967296) 256" {
    apply arith_div "v" "1099511627776" "DIV (DIV v 4294967296) 256" "4294967296 * MOD (DIV v 4294967296) 256 + MOD v 4294967296" >> arith
  }
  rewrite [e]
qed

theorem written_div_6: !v. DIV (DIV v 1099511627776) 256 = DIV v 281474976710656
proof
  intro
  have e "DIV v 281474976710656 = DIV (DIV v 1099511627776) 256" {
    apply arith_div "v" "281474976710656" "DIV (DIV v 1099511627776) 256" "1099511627776 * MOD (DIV v 1099511627776) 256 + MOD v 1099511627776" >> arith
  }
  rewrite [e]
qed

theorem written_div_7: !v. DIV (DIV v 281474976710656) 256 = DIV v 72057594037927936
proof
  intro
  have e "DIV v 72057594037927936 = DIV (DIV v 281474976710656) 256" {
    apply arith_div "v" "72057594037927936" "DIV (DIV v 281474976710656) 256" "281474976710656 * MOD (DIV v 281474976710656) 256 + MOD v 281474976710656" >> arith
  }
  rewrite [e]
qed

theorem written_frame: !(h1:num -> num) (h:num -> num) b n a v.
  b <= a ==> a < b + n ==> (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p) ==>
  !p. ~(b <= p /\ p < b + n) ==> UPDATE h1 a v p = h p
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  intro1; intro1; intro1
  apply upd_inside >> assumption
qed

theorem written_first: !(h:num -> num) b n v.
  sq_of n (\j. UPDATE h b v (b + j)) = sq_put (sq_of n (\j. h (b + j))) 0 v
proof
  intro
  use written_slice "h" "b" "n" "0" "v"
  have zero "b + 0 = b" { arith }
  unfold_at h1 [zero]
  assumption
qed

theorem written_offset: !(h:num -> num) b n i k v.
  sq_of n (\j. UPDATE h (b + i + k) v (b + j)) = sq_put (sq_of n (\j. h (b + j))) (i + k) v
proof
  intro
  have address "b + i + k = b + (i + k)" { arith }
  rewrite [address, written_slice]
qed

theorem written_at: !s i v j.
  sq_at (sq_put s i v) j = (if j = i then if j < sq_len s then v else 0 else sq_at s j)
proof
  intro; unfold [sq_put_def]; rewrite [sq_at_of_if]
  cases "j < sq_len s"
  { have l "j < sq_len s" { assumption }; simp [l] }
  { have l "~(j < sq_len s)" { assumption }
    have z "sq_at s j = 0" { apply sq_at_out; arith }
    simp [l, z] }
qed
