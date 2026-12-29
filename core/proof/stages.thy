theorem page_runs_trans: !R W s t. runs R W s t ==> !u. runs R W t u ==> runs R W s u
proof
  apply runs_induct
  { intro; assumption }
  { intro; apply runs_rule2; apply h1; assumption }
qed

define at_state R W s Q = ?t. runs R W s t /\ Q t;

theorem at_first: !R W s Q. Q s ==> at_state R W s Q
proof
  intro; unfold [at_state_def]; exists "s"; split { apply runs_rule1 } { assumption }
qed

theorem at_follow: !Q R W s P.
  at_state R W s Q ==> (!t. Q t ==> at_state R W t P) ==> at_state R W s P
proof
  intro; unfold_at h1 [at_state_def]
  have after "at_state R W t P" { apply h2; assumption }
  unfold_at after [at_state_def]; unfold [at_state_def]
  exists "t'"; split
  { note prefix page_runs_trans "R" "W" "s" "t"; apply prefix >> assumption }
  { assumption }
qed

theorem at_return: !base len R W r z c p h a b P.
  untouched W base (base + len) ==>
  returns (within base (base + len) (fetch h)) R W (Mach r z c p h a b) P ==>
  at_state R W (Mach r z c p h a b) P
proof intro; unfold [at_state_def]; apply page_segment "base" "len" >> assumption qed

theorem at_transaction: !Q pc ring ask grant answer R W s P.
  transacts pc ring ask grant answer R W s Q ==>
  (!r h w d m v e U V t. Q r h w d m v e U V t ==> at_state U V t (P r h w d m v e U V)) ==>
  transacts pc ring ask grant answer R W s P
proof
  intro; unfold_at h1 [transacts_def]; unfold [transacts_def]
  exists "r" "z" "c" "h" "nf" "vf"
  conjs
  { assumption }
  { assumption }
  { assumption }
  { assumption }
  { intro
    use h6 "w" "v" "e" "y" "d" "m" "a" "b" "U" "V"
    have after "at_state U V t (P r h w d m v e U V)" { apply h2; assumption }
    unfold_at after [at_state_def]; exists "t'"; split
    { note prefix page_runs_trans "U" "V" "Mach w y d (pc + 4) m a b" "t"; apply prefix >> assumption }
    { assumption } }
qed

define map_flags (r:num -> num) flags =
  UPDATE (UPDATE (UPDATE (UPDATE r 2 3) 3 flags) 4 18446744073709551615) 5 0;

theorem map_flags_step: !flags f R W r z c p h a b P.
  f p = Movz 2 3 ==> f (p + 4) = Movz 3 flags ==>
  f (p + 8) = Ext (Movw 1 0 4 0 0) ==> f (p + 12) = Movz 5 0 ==>
  p + 16 < WORD ==>
  returns f R W (Mach (map_flags r flags) z c (p + 16) h a b) P ==>
  returns f R W (Mach r z c p h a b) P
proof
  intro
  have pc1 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have pc2 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have pc3 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have pc4 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have ones "!r. aput 1 r 4 (anot 1 0) = UPDATE r 4 18446744073709551615"
  { intro; simp [aput_def, anot_def, alim_def, WORD_def, pow2_num] }
  apply enter "Movz 2 3" { assumption }; rewrite [go_def, pc1]
  apply enter "Movz 3 flags" { assumption }; rewrite [go_def, pc2]
  apply enter "Ext (Movw 1 0 4 0 0)" { assumption }; rewrite [go_def, ago_def, pc3]; simp [ones]
  apply enter "Movz 5 0" { assumption }; rewrite [go_def, pc4]
  unfold_at h6 [map_flags_def]; assumption
qed

define page_exit grant answer R W r0 h0 ok bad r h w d m v e U V t =
  page_done grant answer R W r0 h0 (if e = 0 then ok else bad) r h w d m v e U V t;

theorem page_branch: !pc ring ask selector create base length answer R W s r0 h0 p off ok bad.
  transacts pc ring ask (page_change selector create base length) answer R W s
    (page_done (page_change selector create base length) answer R W r0 h0 p) ==>
  (!r v e w d. answer r v e w d ==> e < WORD) ==>
  untouched W base (base + length) ==> base <= p ==> p + 4 <= base + length ==>
  fetch h0 p = Ext (Cbr 1 1 7 off) ==> WADD p 4 = ok ==> WADD p off = bad ==>
  transacts pc ring ask (page_change selector create base length) answer R W s
    (page_exit (page_change selector create base length) answer R W r0 h0 ok bad)
proof
  intro
  apply at_transaction "page_done (page_change selector create base length) answer R W r0 h0 p" { assumption }
  intro; unfold_at h9 [page_done_def]
  use page_change_protected "selector" "create" "base" "length" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"
  rewrite [h13]
  apply at_return "base" "length" { assumption }
  apply filled_test "7" "e" "if e = 0 then ok else bad" "off"
  { note fetched page_fetch "selector" "create" "base" "length" "R" "W" "r" "h" "w" "v" "e" "m" "U" "V"; apply fetched
      { assumption } { assumption } { assumption } { assumption } { rewrite [h10]; assumption } }
  { simp }
  { simp [UPDATE_def] }
  { apply h2 "r" "v" "e" "w" "d"; assumption }
  { rewrite [h7, h8]; simp }
  apply leave; unfold [page_exit_def, page_done_def]
  conjs { assumption } { assumption }
  exists "z" "c" "a" "b"; conjs >> { assumption | simp }
qed

define map_configured r cap bytes flags = map_flags (page_ready r cap bytes) flags;

define map_edge selector create flags ring ask grant answer R W r h cap d op ok bad t =
  (cap <= r 1 /\ ?a b. t = Mach (page_checked r cap) (r 1 = cap) T bad h a b) \/
  (r 1 = 0 /\ ?a b. t = Mach (page_ready r cap 0) F F ok h a b) \/
  (0 < r 1 /\ r 1 < cap /\ 0 < r 1 * d /\ r 1 * d < 9223372036854775808 /\
   (?a b. t = Mach (map_configured r cap (r 1 * d) flags) F F op h a b) /\
   transacts (op + 4) ring ask grant answer R W t
     (page_exit grant answer R W (UPDATE (map_configured r cap (r 1 * d) flags) selector create) h ok bad));

theorem map_request: !selector create flags remove owns R W r cap bytes h.
  (selector = 8 \/ selector = 16) ==> 0 < bytes ==> bytes < 9223372036854775808 ==>
  page_request selector create flags remove owns R W (UPDATE (map_configured r cap bytes flags) selector create) h
proof
  intro; unfold [page_request_def]; left; cases h1 >>
    { simp [request_pages_def, map_configured_def, map_flags_def, page_ready_def, UPDATE_def]; conjs >> assumption }
qed

theorem request_bound_linux: !r v e w d. linux_page_answer r v e w d ==> e < WORD
proof intro; unfold_at h1 [linux_page_answer_def]; apply linux_reply_bound "v" "e" "w" "d"; assumption qed

theorem request_bound_macos: !r v e w d. macos_page_answer r v e w d ==> e < WORD
proof intro; unfold_at h1 [macos_page_answer_def]; apply macos_reply_bound "v" "e" "w" "d"; assumption qed

theorem map_prefix: !k d cap overflow bad q empty ok op selector create flags remove ring owns grant answer f R W r z c p h a b.
  page_stride k d cap ==>
  f p = Ext (LogI 1 1 8 31 1 (k + 1) 0) ==> f (p + 4) = Cmp 1 8 ==>
  f (p + 8) = Movz 7 12 ==> f (p + 12) = Bhs overflow ==>
  p + 16 < WORD ==> WADD (p + 12) overflow = bad ==>
  page_scale f k (p + 16) q ==> f q = Movz 0 0 ==> f (q + 4) = Cbz 1 empty ==>
  q + 8 < WORD ==> WADD (q + 4) empty = ok ==>
  f (q + 8) = Movz 2 3 ==> f (q + 12) = Movz 3 flags ==>
  f (q + 16) = Ext (Movw 1 0 4 0 0) ==> f (q + 20) = Movz 5 0 ==>
  q + 24 = op ==> op < WORD ==> (selector = 8 \/ selector = 16) ==>
  (!u n o. page_request selector create flags remove owns R W (UPDATE u selector create) h ==>
    transacts (op + 4) ring (page_request selector create flags remove owns) grant answer R W (Mach u F F op h n o)
      (page_exit grant answer R W (UPDATE u selector create) h ok bad)) ==>
  returns f R W (Mach r z c p h a b)
    (map_edge selector create flags ring (page_request selector create flags remove owns) grant answer R W r h cap d op ok bad)
proof
  intro; apply page_size_step "k" "d" "cap" "r 1" "overflow" "bad" "q" "empty" "ok"
    { assumption } { simp } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; apply leave; unfold [map_edge_def]; left
    split { assumption } { exists "n" "o"; simp } }
  { intro; apply leave; unfold [map_edge_def]; right; left
    split { assumption } { exists "n" "o"; simp } }
  intro
  have a1 "q + 8 + 4 = q + 12" { arith }
  have a2 "q + 8 + 8 = q + 16" { arith }
  have a3 "q + 8 + 12 = q + 20" { arith }
  have a4 "q + 8 + 16 = op" { arith }
  apply map_flags_step "flags"
  { assumption } { rewrite [a1]; assumption } { rewrite [a2]; assumption }
  { rewrite [a3]; assumption } { arith }
  rewrite [a4]; apply leave; unfold [map_edge_def]; right; right
  conjs { assumption } { assumption } { assumption } { assumption }
  { exists "n" "o"; simp [map_configured_def] }
  unfold [map_configured_def]; apply h20
  note args map_request "selector" "create" "flags" "remove" "owns" "R" "W" "r" "cap" "r 1 * d" "h"
  unfold_at args [map_configured_def]; assumption
qed

theorem code_window: !base length h p i.
  base <= p ==> p + 4 <= base + length ==> fetch h p = i ==>
  within base (base + length) (fetch h) p = i
proof
  intro
  have inside "base <= p /\ p + 4 <= base + length" { split >> assumption }
  unfold [within_def]; simp [inside, h3]
qed

define map_block width cap gate span fail selector create flags remove ring answer image =
  extent image = span /\ (?h. loaded image h 4) /\
  (!base length owns R W r z c p h a b.
    aligned p ==> loaded image h p ==> base <= p ==> p + span <= base + length ==>
    base + length < WORD ==> p + fail < WORD ==> untouched W base (base + length) ==>
    at_state R W (Mach r z c p h a b)
      (map_edge selector create flags ring (page_request selector create flags remove owns)
        (page_change selector create base length) answer R W r h cap width (p + gate) (p + span) (p + fail)));

define linux_allocate width cap gate span fail =
  map_block width cap gate span fail 8 222 34 215 0 linux_page_answer;

define macos_allocate width cap gate span fail =
  map_block width cap gate span fail 16 197 4098 73 16 macos_page_answer;

define mapped_block k end_at test image = end_at <= extent image /\ site_at k test image;
