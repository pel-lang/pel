define reg n i = if n = 31 then Undefined else i;

define sext half high n = if n < half then 4 * n else 4 * n + high;

define decode w =
  if DIV w 2097152 = 1684 then reg (MOD w 32) (Movz (MOD w 32) (MOD (DIV w 32) 65536)) else
  if DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 then reg (MOD w 32) (reg (MOD (DIV w 65536) 32) (Mov (MOD w 32) (MOD (DIV w 65536) 32))) else
  if DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Udiv (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Andx (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Orr (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Eor (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Sub (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Add (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Mul (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Cmp (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32))) else
  if DIV w 32 = 81066175 then reg (MOD w 32) (CsetEq (MOD w 32)) else
  if DIV w 32 = 81066303 then reg (MOD w 32) (CsetLo (MOD w 32)) else
  if DIV w 1024 = 3461695 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (Lsr8 (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Ldrb (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Strb (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 4194304 = 836 /\ MOD w 1024 = 1023 then Subsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 580 /\ MOD w 1024 = 1023 then Addsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 then reg (MOD w 32) (Strx (MOD w 32) (8 * MOD (DIV w 1024) 4096)) else
  if DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 then reg (MOD w 32) (Ldrx (MOD w 32) (8 * MOD (DIV w 1024) 4096)) else
  if DIV w 16777216 = 16 then reg (MOD w 32) (Adr (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if DIV w 1024 = 3510208 /\ MOD w 32 = 0 then reg (MOD (DIV w 32) 32) (Blr (MOD (DIV w 32) 32)) else
  if DIV w 4194304 = 580 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (Addi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096))) else
  if DIV w 4194304 = 836 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (Subi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096))) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 1 then Bne (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 3 then Blo (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 1 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 16 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 then Vector (Vceq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 then Vector (Vmin (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 1805418 then Vector (Vminv (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 229455 then reg (MOD w 32) (Vector (Vmov (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 16777216 = 180 then reg (MOD w 32) (Cbz (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if DIV w 67108864 = 5 then Branch (sext 33554432 18446744073441116160 (MOD w 67108864)) else
  if w = 3596551104 then Ret else
  Undefined;

define word a b c d = a + 256 * b + 65536 * c + 16777216 * d;

define aligned p = ?k. p = 4 * k;

define fetch (mem:num -> num) p =
  if aligned p then decode (word (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3)))
  else Undefined;

datatype bytes = End | Byte num bytes;

primrec loaded:
  (!(mem:num -> num) p. loaded End mem p <=> T) /\
  (!b rest mem p. loaded (Byte b rest) mem p <=> mem p = b /\ loaded rest mem (p + 1));

theorem decode_tests:
  decode 3531604008 = Movz 8 1 /\ decode 2852717544 = Mov 8 9 /\
  decode 2332623112 = Add 8 8 9 /\ decode 3943235871 = Cmp 8 9 /\
  decode 2594117608 = CsetEq 8 /\ decode 2594121704 = CsetLo 8 /\
  decode 3019899208 = Cbz 8 40 /\ decode 335544323 = Branch 12 /\
  decode 402653171 = Branch 18446744073709551564 /\ decode 3596551104 = Ret /\
  decode 3544775976 = Lsr8 8 9 /\ decode 946366472 = Ldrb 8 0 8 /\
  decode 942172169 = Strb 9 0 8 /\ decode 2601090312 = Mul 8 8 9 /\
  decode 3506537471 = Subsp 96 /\ decode 2432795647 = Addsp 96 /\
  decode 4177528819 = Strx 19 8 /\ decode 4181723123 = Ldrx 19 8 /\
  decode 268435547 = Adr 27 8 /\ decode 3594453856 = Blr 27 /\
  decode 3573751839 = Undefined /\ decode 2332623135 = Undefined
proof simp [decode_def, reg_def, sext_def] qed

primrec vencode:
  (!w t n m. vencode (Vldr w t n m) =
    (if w = 1 then 1012951040 else if w = 4 then 3160434688
     else if w = 8 then 4234176512 else 1021339648) + 65536 * m + 32 * n + t) /\
  (!d n m. vencode (Vceq d n m) = 1847626752 + 65536 * m + 32 * n + d) /\
  (!d n m. vencode (Vmin d n m) = 1847618560 + 65536 * m + 32 * n + d) /\
  (!d n. vencode (Vminv d n) = 1848748032 + 32 * n + d) /\
  (!d n. vencode (Vmov d n) = 234961920 + 32 * n + d);

primrec encode:
  (!d n. encode (Movz d n) = 3531603968 + 32 * n + d) /\
  (!d n. encode (Mov d n) = 2852127712 + 65536 * n + d) /\
  (!d n m. encode (Add d n m) = 2332033024 + 65536 * m + 32 * n + d) /\
  (!d n. encode (Lsr8 d n) = 3544775680 + 32 * n + d) /\
  (!n m. encode (Cmp n m) = 3942645791 + 65536 * m + 32 * n) /\
  (!d. encode (CsetEq d) = 2594117600 + d) /\
  (!d. encode (CsetLo d) = 2594121696 + d) /\
  (!t n m. encode (Ldrb t n m) = 945842176 + 65536 * m + 32 * n + t) /\
  (!t n m. encode (Strb t n m) = 941647872 + 65536 * m + 32 * n + t) /\
  (!n off. encode (Cbz n off) = 3019898880 + 32 * MOD (DIV off 4) 524288 + n) /\
  (!off. encode (Branch off) = 335544320 + MOD (DIV off 4) 67108864) /\
  encode Ret = 3596551104 /\
  encode Undefined = 0 /\
  (!d n i. encode (Addi d n i) = 2432696320 + 1024 * i + 32 * n + d) /\
  (!d n i. encode (Subi d n i) = 3506438144 + 1024 * i + 32 * n + d) /\
  (!off. encode (Bne off) = 1409286145 + 32 * MOD (DIV off 4) 524288) /\
  (!off. encode (Blo off) = 1409286147 + 32 * MOD (DIV off 4) 524288) /\
  (!v. encode (Vector v) = vencode v) /\
  (!d n m. encode (Mul d n m) = 2600500224 + 65536 * m + 32 * n + d) /\
  (!i. encode (Subsp i) = 3506439167 + 1024 * i) /\
  (!i. encode (Addsp i) = 2432697343 + 1024 * i) /\
  (!t i. encode (Strx t i) = 4177527776 + 128 * i + t) /\
  (!t i. encode (Ldrx t i) = 4181722080 + 128 * i + t) /\
  (!d off. encode (Adr d off) = 268435456 + 32 * MOD (DIV off 4) 524288 + d) /\
  (!n. encode (Blr n) = 3594452992 + 32 * n) /\
  (!d n m. encode (Sub d n m) = 3405774848 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Udiv d n m) = 2596276224 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Andx d n m) = 2315255808 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Orr d n m) = 2852126720 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Eor d n m) = 3388997632 + 65536 * m + 32 * n + d);

define split_word w rest =
  Byte (MOD w 256) (Byte (MOD (DIV w 256) 256)
    (Byte (MOD (DIV w 65536) 256) (Byte (DIV w 16777216) rest)));

primrec assemble:
  assemble Nil = End /\
  (!i c. assemble (Cons i c) = split_word (encode i) (assemble c));

theorem aligned_next: !p. aligned p ==> aligned (p + 4)
proof
  intro; unfold_at h1 [aligned_def]
  unfold [aligned_def]; exists "k + 1"; arith
qed

theorem load_nil: !mem p. aligned p /\ loaded End mem p ==> installed Nil (fetch mem) p
proof intro; unfold [installed_def]; simp qed

theorem load_word: !a b c d rest i code. decode (word a b c d) = i ==>
  (!mem p. aligned p /\ loaded rest mem p ==> installed code (fetch mem) p) ==>
  !mem p. aligned p /\ loaded (Byte a (Byte b (Byte c (Byte d rest)))) mem p ==>
    installed (Cons i code) (fetch mem) p
proof
  intro
  have dec "decode (word a b c d) = i" { assumption }
  have al "aligned p" { assumption }
  unfold_at h4 [loaded_def]
  have b0 "mem p = a" { assumption }
  have b1 "mem (p + 1) = b" { assumption }
  have b2 "mem (p + 2) = c" { have e "p + 2 = p + 1 + 1" { arith }; rewrite [e]; assumption }
  have b3 "mem (p + 3) = d" { have e "p + 3 = p + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  unfold [installed_def]; split
  { unfold [fetch_def]; rewrite [al, cond_true, b0, b1, b2, b3, dec] }
  { apply h2 { apply aligned_next; assumption } { have e "p + 4 = p + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption } }
qed

primrec memory: (!r z c p h. memory (Mach r z c p h) = h);

primrec dstep:
  (!r z c p h R W. dstep (Mach r z c p h) R W = go (fetch h p) R W r z c p h);

inductive runs:
  (!(R:num -> bool) (W:num -> bool) (s:mach). runs R W s s) /\
  (!R W s t. runs R W (dstep s R W) t ==> runs R W s t);

define within lo hi (f:num -> instr) = \p. if lo <= p /\ p + 4 <= hi then f p else Undefined;

theorem installed_within: !c f p lo hi.
  installed c f p /\ lo <= p /\ p + size c <= hi ==> installed c (within lo hi f) p
proof
  apply code_induct
  { intro; simp }
  { intro; unfold_at h2 [installed_def]; unfold_at h4 [size_def]
    unfold [installed_def]; split
    { have a "lo <= p /\ p + 4 <= hi" { split >> arith }
      unfold [within_def]; rewrite [a]; simp }
    { apply h1 { assumption } { arith } { arith } } }
qed

theorem vgo_memory: !v R r z c p h q. memory (vgo v R r z c p h) q = h q
proof
  apply vinstr_induct
  { intro; unfold [vgo_def]
    cases "!i. i < x0 ==> (R:num -> bool) (WADD (WADD (r x2) (r x3)) i)" >> simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
qed

theorem go_memory: !i R W r z c p h q. ~W q ==> memory (go i R W r z c p h) q = h q
proof
  apply instr_induct
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; unfold [go_def]; cases "(R:num -> bool) (WADD (r x1) (r x2))" >> simp }
  { intro; unfold [go_def]; cases "(W:num -> bool) (WADD (r x1) (r x2))"
    { have ne "~(q = WADD (r x1) (r x2))"
        { intro; have t "(W:num -> bool) q" { rewrite [h3]; assumption }; absurd }
      note e update_same "h" "WADD (r x1) (r x2)" "MOD (r x0) 256" "q"
      simp }
    { simp } }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; unfold [go_def]; apply vgo_memory }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; unfold [go_def]
    cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r 31 + x1 + j))"
    { have out "q < r 31 + x1 \/ r 31 + x1 + 8 <= q"
        { cases "q < r 31 + x1"
          { left; assumption }
          { right; cases "r 31 + x1 + 8 <= q"
            { assumption }
            { have le "r 31 + x1 <= q" { arith }
              note d diff_spec "q" "r 31 + x1"
              have e "r 31 + x1 + DIFF q (r 31 + x1) = q" { arith }
              have yes "(W:num -> bool) (r 31 + x1 + DIFF q (r 31 + x1))" { apply h4; arith }
              unfold_at yes [e]; absurd } } }
      note s store_outside "8" "h" "r 31 + x1" "r x0" "q"
      simp }
    { simp } }
  { intro; unfold [go_def]
    cases "MOD (r 31) 16 = 0 /\ r 31 + x1 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 31 + x1 + j))" >> simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
qed

theorem reaches_runs: !f R W s t. reaches f R W s t ==> !h0.
  (!q. ~W q ==> memory s q = h0 q) /\
  (!p h. (!q. ~W q ==> h q = h0 q) ==> f p = Undefined \/ fetch h p = f p) ==>
  runs R W s t
proof
  apply reaches_induct
  { intro; apply runs_rule1 }
  { intro
    use mach_cases "s"
    have old "!q. ~W q ==> memory s q = h0 q" { assumption }
    unfold_at old [h4, memory_def]
    have rest "runs R W (step s f R W) t"
      { apply h1 "h0"
        { intro1; intro1
          note a go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q"
          note b h5 "q"
          rewrite [h4, step_def, a, b] }
        { assumption } }
    note d h3 "x3" "x4"
    cases d
    { have e "step s f R W = s" { rewrite [h4, step_def, h6, go_def] }
      unfold_at rest [e]; assumption }
    { apply runs_rule2
      have e "dstep s R W = step s f R W" { rewrite [h4, dstep_def, step_def, h6] }
      rewrite [e]; assumption } }
qed

define untouched W lo hi = !q. lo <= q /\ q < hi ==> ~W q;

theorem fetch_fixed: !W lo hi h0 p h.
  untouched W lo hi /\ (!q. ~W q ==> h q = h0 q) ==>
  within lo hi (fetch h0) p = Undefined \/ fetch h p = within lo hi (fetch h0) p
proof
  intro; unfold_at h1 [untouched_def]
  cases "lo <= p /\ p + 4 <= hi"
  { right
    have e "!k. k < 4 ==> h (p + k) = h0 (p + k)"
      { intro; apply h2; apply h1 >> arith }
    have e0 "h p = h0 p" { apply h2; apply h1 >> arith }
    have e1 "h (p + 1) = h0 (p + 1)" { apply e; arith }
    have e2 "h (p + 2) = h0 (p + 2)" { apply e; arith }
    have e3 "h (p + 3) = h0 (p + 3)" { apply e; arith }
    have a "(lo <= p <=> T) /\ (p + 4 <= hi <=> T)" { split >> simp }
    unfold [within_def, fetch_def]; rewrite [a, e0, e1, e2, e3]; simp }
  { left; unfold [within_def]; rewrite [h3, cond_false] }
qed

define func c v = app (ccomp c) (Cons (Mov 0 v) (Cons Ret Nil));

theorem func_correct: !P c Q S E v.
  total P c Q /\ ccheck c E /\ cfits c S /\ layout S /\ scalar S v ==>
  !R W p r z w h.
  installed (func c v) (fetch h) p /\ p + size (func c v) < WORD /\
  untouched W p (p + size (func c v)) /\
  apart E (lens r) r /\ allowed R W E (lens r) r /\ P r (lens r) (view r h) ==>
  ?k z1 w1 h1 s1 l1 a1. runs R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\
    Q s1 l1 a1 /\ k 0 = s1 v /\ saved k r /\
    (!x. ~(E x = Dead) ==> l1 x = r (x + 1)) /\
    (!x i. readable E x /\ i < r (x + 1) ==> a1 x i = h1 (r x + i)) /\
    (!q. ~owned E (lens r) r q ==> h1 q = h q)
proof
  intro
  have len "size (func c v) = size (ccomp c) + 8" { unfold [func_def, size_app, size_def]; simp }
  have inst "installed (func c v) (within p (p + size (func c v)) (fetch h)) p"
    { apply installed_within { assumption } { arith } { arith } }
  have code "installed (app (ccomp c) (Cons (Mov 0 v) (Cons Ret Nil))) (within p (p + size (func c v)) (fetch h)) p"
    { unfold_at inst [func_def]; unfold [func_def]; assumption }
  have room "p + size (ccomp c) + 8 < WORD" { arith }
  note main compiled_total "P" "c" "Q" "S" "E" "v"
  obtain "?k z1 w1 h1 s1 l1 a1. reaches (within p (p + size (func c v)) (fetch h)) R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\ Q s1 l1 a1 /\ k 0 = s1 v /\ saved k r /\ (!x. ~(E x = Dead) ==> l1 x = r (x + 1)) /\ (!x i. readable E x /\ i < r (x + 1) ==> a1 x i = h1 (r x + i)) /\ (!q. ~owned E (lens r) r q ==> h1 q = h q)"
    { apply main >> assumption }
  exists "k" "z1" "w1" "h1" "s1" "l1" "a1"; split
  { note dyn reaches_runs "within p (p + size (func c v)) (fetch h)" "R" "W" "Mach r z w p h" "Mach k z1 w1 (r 30) h1"
    apply dyn "h"
    { intro; simp }
    { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption } }
  { conjs >> assumption }
qed
