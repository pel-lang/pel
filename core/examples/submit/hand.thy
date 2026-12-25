define body =
   Byte 65 (Byte   0 (Byte 128 (Byte 210
  (Byte  0 (Byte 124 (Byte   1 (Byte 155
  (Byte 192 (Byte  3 (Byte  95 (Byte 214 End)))))))))));

theorem instructions: !h p. aligned p /\ loaded body h p ==>
    installed (Cons (Movz 1 2) (Cons (Mul 0 0 1) (Cons Ret Nil))) (fetch h) p
proof
  unfold [body_def]
  apply load_word
  { compute [understood_def, names18_def, names18_in_def, names18_at_def, word_def, decode_def, reg_def, sext_def] }
  apply load_word
  { compute [understood_def, names18_def, names18_in_def, names18_at_def, word_def, decode_def, reg_def, sext_def] }
  apply load_word
  { compute [understood_def, names18_def, names18_in_def, names18_at_def, word_def, decode_def, reg_def, sext_def] }
  apply load_nil
qed

theorem execution: conforms asked (promises 16 wanted) body
proof
  have size "extent body = 12" { rewrite [body_def, extent_def]; decide }
  unfold [conforms_def]; intro
  have code "installed (Cons (Movz 1 2) (Cons (Mul 0 0 1) (Cons Ret Nil))) (fetch h) p"
  { apply instructions >> assumption }
  unfold_at code [installed_def]
  have input "asked R W r h" { assumption }
  unfold_at input [asked_def]
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have last "WADD (p + 4) 4 = p + 4 + 4" { apply wadd_small >> arith }
  have twice "WMUL (r 0) 2 = r 0 + r 0"
  { apply wmul_small { arith } { unfold [WORD_def]; arith } }
  apply from_returns { assumption }
  apply enter "Movz 1 2"
  { simp [within_def]; ifs >> { simp | arith } }
  rewrite [go_def, next]
  apply enter "Mul 0 0 1"
  { simp [within_def]; ifs >> { simp | arith } }
  rewrite [go_def, last]
  apply enter "Ret"
  { simp [within_def]; ifs >> { simp | arith } }
  rewrite [go_def]; apply leave
  unfold [promises_def]; exists "r 0 + r 0"; exists "h"; split
  { simp [observed_def, UPDATE_def, twice]; intro; ifs >> arith }
  { unfold [wanted_def]; conjs >> { simp | arith } }
qed

theorem applies: policy body
proof
  have ok "viable asked"
  { unfold [viable_def]; exists "\i. 0"; exists "\i. 0"; unfold [asked_def, WORD_def]; conjs >> arith }
  unfold [policy_def]; split
  { unfold [callable_def, available_def]; unfold_at ok [viable_def]; exists "r"; exists "h"; assumption }
  apply replace_contract "asked" "promises 16 wanted" "wanted"
  { apply certify { simp [entails_def] } { apply execution } }
  { assumption }
  { intro; assumption }
  { intro; assumption }
qed
