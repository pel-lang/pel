theorem bridge_cond: COND = (\t (t1:'a) t2. @x. ((t <=> T) ==> x = t1) /\ ((t <=> F) ==> x = t2))
proof ext; ext; ext; rewrite [COND_def] qed

theorem bridge_induction: !P. P 0 /\ (!n. P n ==> P (SUC n)) ==> !n. P n
proof intro; use num_induct "P"; meson qed

theorem bridge_bit0: BIT0 0 = 0 /\ (!n. BIT0 (SUC n) = SUC (SUC (BIT0 n)))
proof split { simp [BIT0_def] } { intro; simp [BIT0_def] } qed

theorem bridge_bit1: !n. BIT1 n = SUC (BIT0 n)
proof intro; simp [BIT0_def, BIT1_def] qed

theorem bridge_mult: (!n. 0 * n = 0) /\ (!m n. SUC m * n = m * n + n)
proof split { intro; simp [mult_def] } { intro; simp [mult_def]; rewrite [add_comm] } qed

theorem bridge_le: (!m. m <= 0 <=> m = 0) /\ (!m n. m <= SUC n <=> m = SUC n \/ m <= n)
proof
  split
  { intro; split { intro; arith } { intro; arith } }
  { intro; split
    { intro; note o arith_lt_total "n" "m"; cases o { left; arith } { right; assumption } }
    { intro; cases h1 { arith } { arith } } }
qed

theorem bridge_lt: (!m. m < 0 <=> F) /\ (!m n. m < SUC n <=> m = n \/ m < n)
proof split { intro; simp } { intro; rewrite [lt_suc]; split
    { intro; cases h1 { right; assumption } { left; assumption } }
    { intro; cases h1 { right; assumption } { left; assumption } } } qed

import "prover/theories/hl/bool.art" with "prover/theories/hl/hol_light.int";
import "prover/theories/hl/arith.art" with "prover/theories/hl/hol_light.int";
