define linux_reply v e (w:num -> num) (d:bool) =
  e = 0 /\ v < 18446744073709547521 /\ w 0 = v \/
  0 < e /\ e < 4096 /\ v = 0 /\ w 0 + e = WORD;

define macos_reply v e (w:num -> num) (d:bool) =
  (d <=> F) /\ e = 0 /\ v < WORD /\ w 0 = v \/
  (d <=> T) /\ 0 < e /\ e < WORD /\ v = 0 /\ w 0 = e;

theorem linux_answer_reply: !r v e w d. linux_answer r v e w d ==> linux_reply v e w d
proof unfold [linux_answer_def, linux_reply_def]; intro; assumption qed

theorem macos_answer_reply: !r v e w d. macos_answer r v e w d ==> macos_reply v e w d
proof unfold [macos_answer_def, macos_reply_def]; intro; assumption qed

theorem linux_reply_success: !v e w d. linux_reply v e w d ==> e = 0 ==> w 0 = v
proof unfold [linux_reply_def]; intro; cases h1 >> { assumption | arith } qed

theorem macos_reply_success: !v e w d. macos_reply v e w d ==> e = 0 ==> w 0 = v
proof unfold [macos_reply_def]; intro; cases h1 >> { assumption | arith } qed

theorem linux_reply_error: !v e w d. linux_reply v e w d ==> ~(e = 0) ==> v = 0
proof unfold [linux_reply_def]; intro; cases h1 >> { assumption | arith } qed

theorem macos_reply_error: !v e w d. macos_reply v e w d ==> ~(e = 0) ==> v = 0
proof unfold [macos_reply_def]; intro; cases h1 >> { assumption | arith } qed

theorem linux_reply_bound: !v e w d. linux_reply v e w d ==> e < WORD
proof unfold [linux_reply_def, WORD_def]; intro; cases h1 >> arith qed

theorem macos_reply_bound: !v e w d. macos_reply v e w d ==> e < WORD
proof unfold [macos_reply_def, WORD_def]; intro; cases h1 >> arith qed

theorem linux_reply_step: !v e f R W w y d q m a b P.
  f q = Ext (AddI 1 0 1 31 0 4095) ==> f (q + 4) = Ext (Csel 1 1 1 7 31 0 3) ==>
  q + 8 < WORD ==> linux_reply v e w d ==>
  (!z c n o. returns f R W (Mach (UPDATE w 7 e) z c (q + 8) m n o) P) ==>
  returns f R W (Mach w y d q m a b) P
proof
  intro
  have we "MOD e WORD = e" { apply within_word; apply linux_reply_bound "v" "e" "w" "d"; assumption }
  have write "aput 1 w 7 e = UPDATE w 7 e" { simp [aput_def, alim_def, we] }
  have pc "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have next "q + 4 + 4 = q + 8" { arith }
  unfold_at h4 [linux_reply_def]
  have low "MOD (w 0) WORD = w 0" { have big "WORD = 18446744073709551616" { simp [WORD_def] }; apply within_word; cases h4 >> arith }
  have carry "(alim 1 <= asum 1 0 (agetsp 1 w 0) 4095 F) = (0 < e)"
  { have big "WORD = 18446744073709551616" { simp [WORD_def] }; rewrite [agetsp_def, asum_def, alim_def]; simp [low]; cases h4 >> { simp >> arith } }
  have none "MOD 0 WORD = 0" { apply within_word; simp [WORD_def] }
  have own "aget 1 w 0 = w 0" { simp [aget_def, alim_def, low] }
  have error "(if (0 < e) then DIFF WORD (aget 1 w 0) else aget 1 w 31) = e"
  { rewrite [own]; cases h4 >> { simp [aget_def, alim_def, none] >> { have big "WORD = 18446744073709551616" { simp [WORD_def] }; diffs; arith } } }
  apply enter "Ext (AddI 1 0 1 31 0 4095)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, carry, pc]
  simp
  apply choose_less "7" "31" "0" "e" { assumption } { arith } { assumption }
  rewrite [write, next]; apply h5
qed

theorem macos_reply_step: !v e f R W w y d q m a b P.
  f q = Ext (Csel 1 0 0 7 0 31 2) ==> q + 4 < WORD ==> macos_reply v e w d ==>
  (!z c n o. returns f R W (Mach (UPDATE w 7 e) z c (q + 4) m n o) P) ==>
  returns f R W (Mach w y d q m a b) P
proof
  intro
  have we "MOD e WORD = e" { apply within_word; apply macos_reply_bound "v" "e" "w" "d"; assumption }
  have write "aput 1 w 7 e = UPDATE w 7 e" { simp [aput_def, alim_def, we] }
  have none "MOD 0 WORD = 0" { apply within_word; simp [WORD_def] }
  have error "(if aholds 2 y d a b then aget 1 w 0 else aget 1 w 31) = e"
  { unfold_at h3 [macos_reply_def]; cases h3 >> simp [aholds_def, aget_def, alim_def, none, we] }
  apply choose "2" "0" "7" "31" "e" { assumption } { assumption } { assumption }
  rewrite [write]; apply h4
qed
