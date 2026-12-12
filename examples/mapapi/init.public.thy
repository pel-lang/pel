define ledger_init rep need give = ledger_sound rep /\
  (!q h. sq_len q = 0 /\ 1023 <= sq_len h ==>
    need q h /\ (!t r. sq_len t = sq_len h /\ give q h t r ==>
      r = 0 /\ rep t ledger_empty ledger_zero /\ ledger_tail h t));
