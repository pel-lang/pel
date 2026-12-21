theorem stackgate_trans: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

theorem stackgate_loaded: !b h g p. loaded b h p /\ (!q. p <= q /\ q < p + blen b ==> g q = h q) ==>
  loaded b g p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  { intro; unfold_at h2 [loaded_def]; unfold_at h3 [blen_def]
    have eq "g p = h p" { apply h3 >> arith }
    unfold [loaded_def]; split { rewrite [eq]; assumption }
    { apply h1 "h" { assumption } { intro; apply h3 >> arith } } }
qed

theorem stackgate_align: !s. MOD (s + 32) 16 = 0 ==> MOD s 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "s + 32" "16"
  have two "2 <= DIV (s + 32) 16" { arith }
  note e diff_spec "DIV (s + 32) 16" "2"
  apply arith_mod "s" "16" "DIFF (DIV (s + 32) 16) 2" "0" { arith } { simp }
qed
