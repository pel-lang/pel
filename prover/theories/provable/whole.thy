theorem rules_hold: claim_rules
proof
  apply rules_from_cases; intro
  note a typed_cases; cases a
  cases "k = 16" { have e "k = 16" { assumption }; rewrite [e]; assumption } { have l16 "k < 16" { arith }
  cases "k = 15" { have e "k = 15" { assumption }; rewrite [e]; assumption } { have l15 "k < 15" { arith }
  cases "k = 14" { have e "k = 14" { assumption }; rewrite [e]; assumption } { have l14 "k < 14" { arith }
  cases "k = 13" { have e "k = 13" { assumption }; rewrite [e]; assumption } { have l13 "k < 13" { arith }
  cases "k = 12" { have e "k = 12" { assumption }; rewrite [e]; assumption } { have l12 "k < 12" { arith }
  cases "k = 11" { have e "k = 11" { assumption }; rewrite [e]; assumption } { have l11 "k < 11" { arith }
  cases "k = 10" { have e "k = 10" { assumption }; rewrite [e]; assumption } { have l10 "k < 10" { arith }
  cases "k = 9" { have e "k = 9" { assumption }; rewrite [e]; apply case_cast } { have l9 "k < 9" { arith }
  cases "k = 8" { have e "k = 8" { assumption }; rewrite [e]; apply case_inst } { have l8 "k < 8" { arith }
  cases "k = 7" { have e "k = 7" { assumption }; rewrite [e]; apply case_deduct } { have l7 "k < 7" { arith }
  cases "k = 6" { have e "k = 6" { assumption }; rewrite [e]; assumption } { have l6 "k < 6" { arith }
  cases "k = 5" { have e "k = 5" { assumption }; rewrite [e]; apply case_beta } { have l5 "k < 5" { arith }
  cases "k = 4" { have e "k = 4" { assumption }; rewrite [e]; apply case_abs } { have l4 "k < 4" { arith }
  cases "k = 3" { have e "k = 3" { assumption }; rewrite [e]; assumption } { have l3 "k < 3" { arith }
  cases "k = 2" { have e "k = 2" { assumption }; rewrite [e]; assumption } { have l2 "k < 2" { arith }
  cases "k = 1" { have e "k = 1" { assumption }; rewrite [e]; assumption } { have l1 "k < 1" { arith }
  cases "k = 0" { have e "k = 0" { assumption }; rewrite [e]; assumption } { have l0 "k < 0" { arith }
  arith } } } } } } } } } } } } } } } } }
qed

theorem claims_hold: claims
proof unfold [claims_def]; conjs { apply rules_hold } { apply same_holds } { apply copy_holds } qed

theorem derived_is_provable: !m b n i. spec_derived m b n i = 1 /\ nodes m b n (nodes m b n i 1) 0 = 8 ==>
  provable (\h. F) (tree (nodes m b n) (nodes m b n i 2))
proof apply derived_provable; apply claims_hold qed
