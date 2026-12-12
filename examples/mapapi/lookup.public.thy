define ledger_lookup rep need give = ledger_sound rep /\
  (!q h v g. rep h v g /\ sq_len q = 2 /\ sq_at q 0 < 256 ==>
    need q h /\ (!t r. sq_len t = sq_len h /\ give q h t r ==>
      t = h /\
      (~ledger_live v (sq_at q 0) ==> r = 0) /\
      (~(sq_at q 1 = 0) /\ ~(g (sq_at q 0) = sq_at q 1) ==> r = 0) /\
      (ledger_live v (sq_at q 0) /\ (sq_at q 1 = 0 \/ g (sq_at q 0) = sq_at q 1) ==>
        r = g (sq_at q 0) * 256 + v (sq_at q 0))));
