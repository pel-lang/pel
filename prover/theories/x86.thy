datatype xinstr =
    XMov num num
  | XAdd num num
  | XRet
  | XBad
  | XMovi num num
  | XCmp num num
  | XJae num
  | XJne num
  | XJmp num
  | XLoadb num num num
  | XStoreb num num num
  | XAddi num num
  | XLoadq num num num;

primrec xgo:
  (!d s R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XMov d s) R W r z c p h nf vf =
    Mach (UPDATE r d (r s)) z c (WADD p 3) h nf vf) /\
  (!d s R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XAdd d s) R W r z c p h nf vf =
    Mach (UPDATE r d (WADD (r d) (r s))) (WADD (r d) (r s) = 0) (WORD <= r d + r s) (WADD p 3) h nf vf) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf. xgo XRet R W r z c p h nf vf =
    if r 4 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r 4 + j))
    then Mach (UPDATE r 4 (r 4 + 8)) z c (load 8 h (r 4)) h nf vf
    else Mach r z c p h nf vf) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf. xgo XBad R W r z c p h nf vf = Mach r z c p h nf vf) /\
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XMovi d n) R W r z c p h nf vf =
    Mach (UPDATE r d n) z c (WADD p 5) h nf vf) /\
  (!a b R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XCmp a b) R W r z c p h nf vf =
    Mach r (r a = r b) (r a < r b) (WADD p 3) h nf vf) /\
  (!k R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XJae k) R W r z c p h nf vf =
    Mach r z c (if c then WADD p 2 else WADD p k) h nf vf) /\
  (!k R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XJne k) R W r z c p h nf vf =
    Mach r z c (if z then WADD p 2 else WADD p k) h nf vf) /\
  (!k R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XJmp k) R W r z c p h nf vf =
    Mach r z c (WADD p k) h nf vf) /\
  (!d b i R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XLoadb d b i) R W r z c p h nf vf =
    if (R:num -> bool) (WADD (r b) (r i))
    then Mach (UPDATE r d (h (WADD (r b) (r i)))) z c (WADD p 5) h nf vf
    else Mach r z c p h nf vf) /\
  (!s b i R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XStoreb s b i) R W r z c p h nf vf =
    if (W:num -> bool) (WADD (r b) (r i))
    then Mach r z c (WADD p 4) (UPDATE h (WADD (r b) (r i)) (MOD (r s) 256)) nf vf
    else Mach r z c p h nf vf) /\
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XAddi d n) R W r z c p h nf vf =
    Mach (UPDATE r d (WADD (r d) n)) (WADD (r d) n = 0) (WORD <= r d + n) (WADD p 4) h nf vf) /\
  (!d b i R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XLoadq d b i) R W r z c p h nf vf =
    if WADD (r b) (r i) + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (WADD (r b) (r i) + j))
    then Mach (UPDATE r d (load 8 h (WADD (r b) (r i)))) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf);

define xrel b = if b < 128 then b + 2 else 18446744073709551362 + b;

define xdecode b0 b1 b2 b3 b4 =
  if b0 = 195 then XRet else
  if b0 = 115 /\ b1 < 256 then XJae (xrel b1) else
  if b0 = 117 /\ b1 < 256 then XJne (xrel b1) else
  if b0 = 235 /\ b1 < 256 then XJmp (xrel b1) else
  if 184 <= b0 /\ b0 < 192 /\ b1 < 256 /\ b2 < 256 /\ b3 < 256 /\ b4 < 256 then
    XMovi (DIFF b0 184) (b1 + 256 * b2 + 65536 * b3 + 16777216 * b4) else
  if 72 <= b0 /\ b0 < 80 /\ MOD (DIV b0 2) 2 = 0 /\ 192 <= b2 /\ b2 < 256 then
    (if b1 = 137 then XMov (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 1 then XAdd (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 57 then XCmp (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 131 /\ MOD (DIV b0 4) 2 = 0 /\ MOD (DIV b2 8) 8 = 0 /\ b3 < 128 then XAddi (8 * MOD b0 2 + MOD b2 8) b3 else
     XBad) else
  if 72 <= b0 /\ b0 < 80 /\ b1 = 139 /\ b2 < 64 /\ MOD b2 8 = 4 /\ b3 < 64 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XLoadq (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  if 64 <= b0 /\ b0 < 72 /\ b1 = 15 /\ b2 = 182 /\ b3 < 64 /\ MOD b3 8 = 4 /\ b4 < 64 /\
     ~(MOD b4 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b4 8) 8 = 4) then
    XLoadb (8 * MOD (DIV b0 4) 2 + DIV b3 8) (8 * MOD b0 2 + MOD b4 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b4 8) 8) else
  if 64 <= b0 /\ b0 < 72 /\ b1 = 136 /\ b2 < 64 /\ MOD b2 8 = 4 /\ b3 < 64 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XStoreb (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  XBad;

define xfetch (mem:num -> num) p = xdecode (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3)) (mem (p + 4));

primrec xstep:
  (!r z c p h R W nf vf. xstep (Mach r z c p h nf vf) R W = xgo (xfetch h p) R W r z c p h nf vf);

inductive xreaches:
  (!(R:num -> bool) (W:num -> bool) (s:mach). xreaches R W s s) /\
  (!R W s t. xreaches R W (xstep s R W) t ==> xreaches R W s t);

theorem xreach_go: !R W r z c p h (P:mach -> bool) nf vf.
  (?u. xreaches R W (xgo (xfetch h p) R W r z c p h nf vf) u /\ P u) ==> ?u. xreaches R W (Mach r z c p h nf vf) u /\ P u
proof
  intro
  exists "u"
  split
  { apply xreaches_rule2; simp [xstep_def]; assumption }
  { assumption }
qed

theorem xreach_here: !R W s (P:mach -> bool). P s ==> ?u. xreaches R W s u /\ P u
proof intro; exists "s"; split { apply xreaches_rule1 } { assumption } qed

define xadd_bytes = Byte 72 (Byte 137 (Byte 248 (Byte 72 (Byte 1 (Byte 240 (Byte 195 End))))));

theorem xadd_code: !R W r z c p h nf vf.
  loaded xadd_bytes h p /\ p + 7 < WORD /\ r 4 + 8 < WORD /\ (!j. j < 8 ==> R (r 4 + j)) /\ r 7 + r 6 < WORD ==>
  ?u. xreaches R W (Mach r z c p h nf vf) u /\
      (?k z1 c1 nf1 vf1. u = Mach k z1 c1 (load 8 h (r 4)) h nf1 vf1 /\ k 0 = r 7 + r 6 /\ k 4 = r 4 + 8)
proof
  intro
  have ld "loaded xadd_bytes h p" { assumption }
  unfold_at ld [xadd_bytes_def, loaded_def]
  have b0 "h p = 72" { assumption }
  have b1 "h (p + 1) = 137" { assumption }
  have b2 "h (p + 2) = 248" { have e "p + 2 = p + 1 + 1" { arith }; rewrite [e]; assumption }
  have b3 "h (p + 3) = 72" { have e "p + 3 = p + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b4 "h (p + 3 + 1) = 1" { have e "p + 3 + 1 = p + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b5 "h (p + 3 + 2) = 240" { have e "p + 3 + 2 = p + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b6 "h (p + 6) = 195" { have e "p + 6 = p + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have f0 "xfetch h p = XMov 0 7" { unfold [xfetch_def, xdecode_def]; rewrite [b0, b1, b2]; simp }
  have f1 "xfetch h (p + 3) = XAdd 0 6" { unfold [xfetch_def, xdecode_def]; rewrite [b3, b4, b5]; simp }
  have f2 "xfetch h (p + 6) = XRet" { unfold [xfetch_def, xdecode_def]; rewrite [b6]; simp }
  have w0 "WADD p 3 = p + 3" { apply wadd_small >> arith }
  have w1 "WADD (p + 3) 3 = p + 6" { apply wadd_small >> arith }
  apply xreach_go; rewrite [f0]; unfold [xgo_def]; rewrite [w0]
  apply xreach_go; rewrite [f1]; unfold [xgo_def]; rewrite [w1]
  apply xreach_go; rewrite [f2]; unfold [xgo_def]
  simp [UPDATE_def]
  have ws "WADD (r 7) (r 6) = r 7 + r 6" { apply wadd_small >> arith }
  apply xreach_here
  exists "\y. if y = 4 then r 4 + 8 else if y = 0 then WADD (r 7) (r 6) else if y = 0 then r 7 else r y" "WADD (r 7) (r 6) = 0" "WORD <= r 7 + r 6"
  simp; assumption
qed

theorem xreaches_trans: !R W s t. xreaches R W s t ==> !u. xreaches R W t u ==> xreaches R W s u
proof
  apply xreaches_induct
  { intro; assumption }
  { intro; apply xreaches_rule2; apply h1; assumption }
qed

theorem xloop: !(m:mach -> num) R W (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool).
  (!t. at t A ==> ?u. xreaches R W t u /\ (at u B \/ at u A /\ m u < m t)) ==>
  !s. at s A ==> ?u. xreaches R W s u /\ at u B
proof
  intro1; intro1; intro1; intro1; intro1; intro1
  have st "!t. at t (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?u. xreaches R W t u /\ (at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) \/ at u A /\ (m:mach -> num) u < m t)" { assumption }
  apply measure_induct "m"
  intro1; intro1; intro1
  have ih "!y. (m:mach -> num) y < m x ==> at y (A:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) ==> ?u. xreaches R W y u /\ at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)" { assumption }
  obtain "?u. xreaches R W x u /\ (at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool) \/ at u A /\ (m:mach -> num) u < m x)" { apply st; assumption }
  cases "at u (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)"
  { exists "u"; split >> assumption }
  { obtain "?v. xreaches R W u v /\ at v (B:(num -> num) -> bool -> bool -> num -> (num -> num) -> bool)" { apply ih >> { assumption | auto } }
    exists "v"; split
    { apply xreaches_trans "R" "W" "x" "u" >> assumption }
    { assumption } }
qed

define xcopy_bytes = Byte 184 (Byte 0 (Byte 0 (Byte 0 (Byte 0 (Byte 72 (Byte 57 (Byte 240 (Byte 115 (Byte 15 (Byte 68 (Byte 15 (Byte 182 (Byte 4 (Byte 7 (Byte 68 (Byte 136 (Byte 4 (Byte 2 (Byte 72 (Byte 131 (Byte 192 (Byte 1 (Byte 235 (Byte 236 (Byte 195 (End))))))))))))))))))))))))));

theorem xcopy_code: !R W r z c p h nf vf.
  loaded xcopy_bytes h p /\ p + 26 < WORD /\
  r 7 + r 6 < WORD /\ r 2 + r 6 < WORD /\ r 4 + 8 < WORD /\
  (!q. h q < 256) /\
  (!j. j < 8 ==> R (r 4 + j)) /\
  (!i. i < r 6 ==> R (r 7 + i)) /\
  (!i. i < r 6 ==> W (r 2 + i)) /\
  (!q. p <= q /\ q < p + 26 ==> ~(r 2 <= q /\ q < r 2 + r 6)) /\
  (!q. r 4 <= q /\ q < r 4 + 8 ==> ~(r 2 <= q /\ q < r 2 + r 6)) /\
  (!q. r 7 <= q /\ q < r 7 + r 6 ==> ~(r 2 <= q /\ q < r 2 + r 6)) ==>
  ?u. xreaches R W (Mach r z c p h nf vf) u /\
      at u (\k z1 c1 pc g. pc = load 8 h (r 4) /\ k 0 = r 6 /\ k 4 = r 4 + 8 /\
        (!i. i < r 6 ==> g (r 2 + i) = h (r 7 + i)) /\
        (!q. ~(r 2 <= q /\ q < r 2 + r 6) ==> g q = h q))
proof
  intro
  have ld "loaded xcopy_bytes h p" { assumption }
  unfold_at ld [xcopy_bytes_def, loaded_def]
  have b0 "h p = 184" { assumption }
  have b1 "h (p + 1) = 0" { assumption }
  have b2 "h (p + 2) = 0" { have e "p + 2 = p + 1 + 1" { arith }; rewrite [e]; assumption }
  have b3 "h (p + 3) = 0" { have e "p + 3 = p + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b4 "h (p + 4) = 0" { have e "p + 4 = p + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b5 "h (p + 5) = 72" { have e "p + 5 = p + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b6 "h (p + 6) = 57" { have e "p + 6 = p + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b7 "h (p + 7) = 240" { have e "p + 7 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b8 "h (p + 8) = 115" { have e "p + 8 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b9 "h (p + 9) = 15" { have e "p + 9 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b10 "h (p + 10) = 68" { have e "p + 10 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b11 "h (p + 11) = 15" { have e "p + 11 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b12 "h (p + 12) = 182" { have e "p + 12 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b13 "h (p + 13) = 4" { have e "p + 13 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b14 "h (p + 14) = 7" { have e "p + 14 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b15 "h (p + 15) = 68" { have e "p + 15 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b16 "h (p + 16) = 136" { have e "p + 16 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b17 "h (p + 17) = 4" { have e "p + 17 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b18 "h (p + 18) = 2" { have e "p + 18 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b19 "h (p + 19) = 72" { have e "p + 19 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b20 "h (p + 20) = 131" { have e "p + 20 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b21 "h (p + 21) = 192" { have e "p + 21 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b22 "h (p + 22) = 1" { have e "p + 22 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b23 "h (p + 23) = 235" { have e "p + 23 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b24 "h (p + 24) = 236" { have e "p + 24 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b25 "h (p + 25) = 195" { have e "p + 25 = p + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have f0 "xfetch h p = XMovi 0 0" { unfold [xfetch_def, xdecode_def]; rewrite [b0, b1, b2, b3, b4]; simp }
  have f5 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 5) = XCmp 0 6"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 5) = 72" { have t "g (p + 5) = h (p + 5)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 5 + 1) = 57" { have a "p + 5 + 1 = p + 6" { arith }; rewrite [a]; have t "g (p + 6) = h (p + 6)" { apply cg; arith }; rewrite [t]; assumption }
    have e2 "g (p + 5 + 2) = 240" { have a "p + 5 + 2 = p + 7" { arith }; rewrite [a]; have t "g (p + 7) = h (p + 7)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1, e2]; simp }
  have f8 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 8) = XJae (xrel 15)"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 8) = 115" { have t "g (p + 8) = h (p + 8)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 8 + 1) = 15" { have a "p + 8 + 1 = p + 9" { arith }; rewrite [a]; have t "g (p + 9) = h (p + 9)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1]; simp }
  have f10 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 10) = XLoadb 8 7 0"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 10) = 68" { have t "g (p + 10) = h (p + 10)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 10 + 1) = 15" { have a "p + 10 + 1 = p + 11" { arith }; rewrite [a]; have t "g (p + 11) = h (p + 11)" { apply cg; arith }; rewrite [t]; assumption }
    have e2 "g (p + 10 + 2) = 182" { have a "p + 10 + 2 = p + 12" { arith }; rewrite [a]; have t "g (p + 12) = h (p + 12)" { apply cg; arith }; rewrite [t]; assumption }
    have e3 "g (p + 10 + 3) = 4" { have a "p + 10 + 3 = p + 13" { arith }; rewrite [a]; have t "g (p + 13) = h (p + 13)" { apply cg; arith }; rewrite [t]; assumption }
    have e4 "g (p + 10 + 4) = 7" { have a "p + 10 + 4 = p + 14" { arith }; rewrite [a]; have t "g (p + 14) = h (p + 14)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1, e2, e3, e4]; simp }
  have f15 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 15) = XStoreb 8 2 0"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 15) = 68" { have t "g (p + 15) = h (p + 15)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 15 + 1) = 136" { have a "p + 15 + 1 = p + 16" { arith }; rewrite [a]; have t "g (p + 16) = h (p + 16)" { apply cg; arith }; rewrite [t]; assumption }
    have e2 "g (p + 15 + 2) = 4" { have a "p + 15 + 2 = p + 17" { arith }; rewrite [a]; have t "g (p + 17) = h (p + 17)" { apply cg; arith }; rewrite [t]; assumption }
    have e3 "g (p + 15 + 3) = 2" { have a "p + 15 + 3 = p + 18" { arith }; rewrite [a]; have t "g (p + 18) = h (p + 18)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1, e2, e3]; simp }
  have f19 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 19) = XAddi 0 1"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 19) = 72" { have t "g (p + 19) = h (p + 19)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 19 + 1) = 131" { have a "p + 19 + 1 = p + 20" { arith }; rewrite [a]; have t "g (p + 20) = h (p + 20)" { apply cg; arith }; rewrite [t]; assumption }
    have e2 "g (p + 19 + 2) = 192" { have a "p + 19 + 2 = p + 21" { arith }; rewrite [a]; have t "g (p + 21) = h (p + 21)" { apply cg; arith }; rewrite [t]; assumption }
    have e3 "g (p + 19 + 3) = 1" { have a "p + 19 + 3 = p + 22" { arith }; rewrite [a]; have t "g (p + 22) = h (p + 22)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1, e2, e3]; simp }
  have f23 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 23) = XJmp (xrel 236)"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 23) = 235" { have t "g (p + 23) = h (p + 23)" { apply cg; arith }; rewrite [t]; assumption }
    have e1 "g (p + 23 + 1) = 236" { have a "p + 23 + 1 = p + 24" { arith }; rewrite [a]; have t "g (p + 24) = h (p + 24)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0, e1]; simp }
  have f25 "!g. (!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q) ==> xfetch g (p + 25) = XRet"
  { intro
    have cg "!q. p <= q /\ q < p + 26 ==> (g:num -> num) q = h q" { assumption }
    have e0 "g (p + 25) = 195" { have t "g (p + 25) = h (p + 25)" { apply cg; arith }; rewrite [t]; assumption }
    unfold [xfetch_def, xdecode_def]; rewrite [e0]; simp }
  have cd "!q. p <= q /\ q < p + 26 ==> ~(r 2 <= q /\ q < r 2 + r 6)" { assumption }
  have sd "!q. r 4 <= q /\ q < r 4 + 8 ==> ~(r 2 <= q /\ q < r 2 + r 6)" { assumption }
  have rdd "!q. r 7 <= q /\ q < r 7 + r 6 ==> ~(r 2 <= q /\ q < r 2 + r 6)" { assumption }
  have rs "!j. j < 8 ==> (R:num -> bool) (r 4 + j)" { assumption }
  have rr "!i. i < r 6 ==> (R:num -> bool) (r 7 + i)" { assumption }
  have ww "!i. i < r 6 ==> (W:num -> bool) (r 2 + i)" { assumption }
  have hb "!q. (h:num -> num) q < 256" { assumption }
  have w5 "WADD p 5 = p + 5" { apply wadd_small >> arith }
  have w8 "WADD (p + 5) 3 = p + 8" { apply wadd_small >> arith }
  have w10 "WADD (p + 8) 2 = p + 10" { apply wadd_small >> arith }
  have w25 "WADD (p + 8) (xrel 15) = p + 25" { unfold [xrel_def]; simp; apply wadd_small >> arith }
  have w15 "WADD (p + 10) 5 = p + 15" { apply wadd_small >> arith }
  have w19 "WADD (p + 15) 4 = p + 19" { apply wadd_small >> arith }
  have w23 "WADD (p + 19) 4 = p + 23" { apply wadd_small >> arith }
  have wb "WADD (p + 23) (xrel 236) = p + 5" { unfold [xrel_def, WADD_def]; simp; apply arith_mod "p + 23 + 18446744073709551598" "WORD" "1" "p + 5" { arith [WORD_def] } { arith } }
  have lp "!s. at s (\k z1 c1 pc g. pc = p + 5 /\ k 0 <= r 6 /\ k 7 = r 7 /\ k 6 = r 6 /\ k 2 = r 2 /\ k 4 = r 4 /\ (!i. i < k 0 ==> g (r 2 + i) = h (r 7 + i)) /\ (!q. ~(r 2 <= q /\ q < r 2 + r 6) ==> g q = h q)) ==> ?u. xreaches R W s u /\ at u (\k z1 c1 pc g. pc = load 8 h (r 4) /\ k 0 = r 6 /\ k 4 = r 4 + 8 /\ (!i. i < r 6 ==> g (r 2 + i) = h (r 7 + i)) /\ (!q. ~(r 2 <= q /\ q < r 2 + r 6) ==> g q = h q))"
  { apply xloop "\s. DIFF (r 6) (regs s 0)"
    apply mach_induct; simp [at_def, regs_def]; intro
    have pc "x3 = p + 5" { assumption }
    have k0 "x0 0 <= r 6" { assumption }
    have k7 "x0 7 = r 7" { assumption }
    have k6 "x0 6 = r 6" { assumption }
    have k2 "x0 2 = r 2" { assumption }
    have k4 "x0 4 = r 4" { assumption }
    have cp "!i. i < x0 0 ==> x4 (r 2 + i) = h (r 7 + i)" { assumption }
    have fr "!q. ~(r 2 <= q /\ q < r 2 + r 6) ==> x4 q = h q" { assumption }
    have cg "!q. p <= q /\ q < p + 26 ==> (x4:num -> num) q = h q" { intro; apply fr; apply cd >> assumption }
    have g5 "xfetch x4 (p + 5) = XCmp 0 6" { apply f5; assumption }
    have g8 "xfetch x4 (p + 8) = XJae (xrel 15)" { apply f8; assumption }
    apply xreach_go; rewrite [g5]; unfold [xgo_def]; rewrite [w8]
    apply xreach_go; rewrite [g8]; unfold [xgo_def]
    cases "x0 0 < r 6"
    { simp
      have g10 "xfetch x4 (p + 10) = XLoadb 8 7 0" { apply f10; assumption }
      have a1 "WADD (x0 7) (x0 0) = r 7 + x0 0" { rewrite [k7]; apply wadd_small >> arith }
      have r1 "(R:num -> bool) (r 7 + x0 0)" { apply rr; assumption }
      apply xreach_go; rewrite [g10]; unfold [xgo_def]; rewrite [a1]; simp
      have sv "x4 (r 7 + x0 0) = h (r 7 + x0 0)" { apply fr; apply rdd >> arith }
      have mv "MOD (h (r 7 + x0 0)) 256 = h (r 7 + x0 0)" { apply arith_mod "h (r 7 + x0 0)" "256" "0" "h (r 7 + x0 0)" { arith } { apply hb } }
      have a2 "WADD (r 2) (x0 0) = r 2 + x0 0" { apply wadd_small >> arith }
      have w2 "(W:num -> bool) (r 2 + x0 0)" { apply ww; assumption }
      have g15 "xfetch x4 (p + 15) = XStoreb 8 2 0" { apply f15; assumption }
      apply xreach_go; rewrite [g15]; unfold [xgo_def]; simp [UPDATE_def]
      have cg1 "!q. p <= q /\ q < p + 26 ==> (if q = r 2 + x0 0 then h (r 7 + x0 0) else x4 q) = h q"
        { intro; have nq "~(q = r 2 + x0 0)" { intro; have nd "~(r 2 <= q /\ q < r 2 + r 6)" { apply cd >> assumption }; have yes "r 2 <= q /\ q < r 2 + r 6" { split >> arith }; absurd }; simp; apply cg >> assumption }
      have a3 "WADD (x0 0) 1 = x0 0 + 1" { apply wadd_small >> arith }
      have g19 "xfetch (\y. if y = r 2 + x0 0 then h (r 7 + x0 0) else x4 y) (p + 19) = XAddi 0 1" { apply f19; assumption }
      apply xreach_go; rewrite [g19]; unfold [xgo_def]; simp [UPDATE_def]
      have g23 "xfetch (\y. if y = r 2 + x0 0 then h (r 7 + x0 0) else x4 y) (p + 23) = XJmp (xrel 236)" { apply f23; assumption }
      apply xreach_go; rewrite [g23]; unfold [xgo_def]
      rewrite [wb]; apply xreach_here; right; simp [at_def, regs_def]
      split
      { conjs
        { arith }
        { intro; cases "i = x0 0" { simp } { simp; apply cp; cases "i < x0 0" { assumption } { have e "i = x0 0" { arith }; absurd } } }
        { intro; cases "q = r 2 + x0 0" { have yes "r 2 <= q /\ q < r 2 + r 6" { split >> arith }; absurd } { simp } } }
      { apply diff_down; assumption }
    }
    { simp
      have e0 "x0 0 = r 6" { arith }
      have g25 "xfetch x4 (p + 25) = XRet" { apply f25; assumption }
      have ls "load 8 x4 (r 4) = load 8 h (r 4)" { apply load_same; intro; apply fr; apply sd >> assumption }
      apply xreach_go; rewrite [g25]; unfold [xgo_def]; simp
      apply xreach_here; left; simp [at_def, UPDATE_def]
    } }
  apply xreach_go; rewrite [f0]; unfold [xgo_def]
  apply lp; simp [at_def, UPDATE_def]; arith
qed
