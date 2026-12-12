define ledger_change rep need give = ledger_sound rep /\
  (!q h v g. rep h v g /\ sq_len q = 3 /\ sq_at q 0 < 256 /\ sq_at q 2 < 256 ==>
    need q h /\ (!t r. sq_len t = sq_len h /\ give q h t r ==>
      (~ledger_handle v g (sq_at q 0) (sq_at q 1) ==> r = 0 /\ t = h) /\
      (ledger_handle v g (sq_at q 0) (sq_at q 1) ==>
        r = 1 /\ ledger_tail h t /\ rep t (ledger_assign v (sq_at q 0) (sq_at q 2)) g)));
