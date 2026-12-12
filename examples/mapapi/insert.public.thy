define ledger_insert rep need give = ledger_sound rep /\
  (!q h v g. rep h v g /\ sq_len q = 2 /\ sq_at q 0 < 256 /\ sq_at q 1 < 256 /\
    ~ledger_live v (sq_at q 0) ==>
    need q h /\ (!t r. sq_len t = sq_len h /\ give q h t r ==>
      (ledger_rank 256 v = 255 ==> r = 256 /\ t = h) /\
      (~(ledger_rank 256 v = 255) /\ g (sq_at q 0) = 255 ==> r = 257 /\ t = h) /\
      (~(ledger_rank 256 v = 255) /\ ~(g (sq_at q 0) = 255) ==>
        r = g (sq_at q 0) + 1 /\ ledger_tail h t /\
        rep t (ledger_assign v (sq_at q 0) (sq_at q 1))
          (ledger_assign g (sq_at q 0) (g (sq_at q 0) + 1)))));
