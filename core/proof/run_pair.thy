theorem chain_join: !a b. regions_join a b = join a b
proof
  apply bytes_induct
  { intro; simp [regions_join_def, join_def] }
  { intro; simp [regions_join_def, join_def] }
qed

theorem chain_load: !before steps after h p.
  loaded (join before (join steps after)) h p ==>
  loaded steps h (p + extent before)
proof
  intro
  use grouped_load "before" "join steps after" "h" "p"
  use grouped_load "steps" "after" "h" "p + extent before"
  assumption
qed


define pass_length h start stop base size =
  !R W r z c nf vf post.
  r 0 <= r size ==> r size < WORD ==>
  (!v z1 c1 nf1 vf1. v 0 = r base ==> v 1 = r 0 ==> call_kept r v ==>
    to_next start stop R W (Mach v z1 c1 stop h nf1 vf1) post) ==>
  to_next start stop R W (Mach r z c start h nf vf) post;

theorem run_preserves: !r u v.
  call_kept r u ==> call_kept u v ==> call_kept r v
proof
  intro; unfold_at h1 [call_kept_def]; unfold_at h2 [call_kept_def]
  unfold [call_kept_def]; intro
  have same "v i = u i" { apply h2 >> assumption }
  rewrite [same]; apply h1 >> assumption
qed

theorem kept_index: !r u i. call_kept r u ==> 16 <= i ==> i < 30 ==> u i = r i
proof
  intro; unfold_at h1 [call_kept_def]
  apply h1 >> { arith | { unfold [scratch_def]; arith } }
qed

theorem run_pair: !a b caller first output second mapped admit effect test x y start pc next d e base limit_reg R W r z c h nf vf.
  conforms first (\u m t. promises 16 output u m t) a ==>
  conforms second (\u m t. promises 16 mapped u m t) b ==>
  feeds test admit effect first output second mapped ==>
  aligned x ==> aligned y ==>
  loaded a h x ==> loaded b h y ==> loaded caller h start ==>
  untouched W x (x + extent a) ==> untouched W y (y + extent b) ==>
  untouched W start (start + extent caller) ==>
  x + extent a < WORD ==> y + extent b < WORD ==>
  pc + 4 < WORD ==> next + 4 < WORD ==>
  WADD pc d = x ==> WADD next e = y ==>
  (pc + 4 < x \/ x + extent a <= pc + 4) ==>
  (next + 4 < y \/ y + extent b <= next + 4) ==>
  16 <= base ==> base < 30 ==> 16 <= limit_reg ==> limit_reg < 30 ==>
  (!m. loaded caller m start ==>
    fetch m pc = Ext (Bl d) /\ pass_length m (pc + 4) next base limit_reg /\ fetch m next = Ext (Bl e)) ==>
  r base = r 0 ==> r limit_reg = r 1 ==> admit R W r h ==>
  traversal a x pc b y next test effect R W r z c h nf vf
proof
  intro; unfold_at h3 [feeds_def]; unfold [traversal_def]
  use h3 "R" "W" "r" "h"
  have head "fetch h pc = Ext (Bl d)" { use h24 "h"; assumption }
  apply run_call "a" "first" "output" "pc" "d" "x"
    { assumption } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { apply h29 }
  intro
  have retained "loaded caller m start" { apply run_reload "caller" "h" "start" "W" "m" >> assumption }
  have after "loaded b m y" { apply run_reload "b" "h" "y" "W" "m" >> assumption }
  use h30 "pc + 4" "u 0" "m"
  use h24 "m"
  have addr "u base = r base" { apply kept_index >> assumption }
  have len "u limit_reg = r limit_reg" { apply kept_index >> assumption }
  split { assumption }; split { assumption }
  unfold_at h38 [pass_length_def]
  apply h38 { arith } { arith }
  intro; unfold [to_next_def]
  exists "v" "z1" "c1" "m" "nf1" "vf1"
  split { apply confined_rule1 }
  conjs { arith } { assumption } { simp } { assumption }
  have ok "second R W (UPDATE v 30 (next + 4)) m /\ (!a b. mapped (UPDATE v 30 (next + 4)) m a b ==> a = u 0 /\ effect r h a b)"
  { apply h36 >> { simp [UPDATE_def] | { simp [UPDATE_def]; arith } } }
  cases ok
  apply run_call "b" "second" "mapped" "next" "e" "y"
    { assumption } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption } { assumption }
  intro; use h44 "u' 0" "m'"
  conjs { assumption }
  { apply run_preserves "r" "v" "u'"
    { apply run_preserves "r" "u" "v" >> assumption }
    { assumption } }
  { assumption }
qed
