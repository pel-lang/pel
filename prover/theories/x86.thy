datatype xinstr =
    XMov num num
  | XAdd num num
  | XRet
  | XBad
  | XMovi num num
  | XMov64 num num
  | XCmp num num
  | XJae num
  | XJne num
  | XJmp num
  | XLoadb num num num
  | XStoreb num num num
  | XAddi num num
  | XLoadq num num num
  | XLoad8 num num num
  | XStore8 num num num
  | XSub num num
  | XByte num num
  | XHalf num num
  | XMov32 num num
  | XShl num num
  | XShr num num
  | XAnd num num
  | XOr num num
  | XXor num num
  | XNear num num;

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
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XMov64 d n) R W r z c p h nf vf =
    Mach (UPDATE r d n) z c (WADD p 10) h nf vf) /\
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
    else Mach r z c p h nf vf) /\
  (!d b i R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XLoad8 d b i) R W r z c p h nf vf =
    if WADD (r b) (8 * r i) + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (WADD (r b) (8 * r i) + j))
    then Mach (UPDATE r d (load 8 h (WADD (r b) (8 * r i)))) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf) /\
  (!s b i R W (r:num -> num) z c p (h:num -> num) nf vf. xgo (XStore8 s b i) R W r z c p h nf vf =
    if WADD (r b) (8 * r i) + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (WADD (r b) (8 * r i) + j))
    then Mach r z c (WADD p 4) (store 8 h (WADD (r b) (8 * r i)) (r s)) nf vf
    else Mach r z c p h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XSub d s) R W r z c p h nf vf =
    Mach (UPDATE r d (WSUB (r d) (r s))) (r d = r s) (r d < r s) (WADD p 3) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XByte d s) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (r s) 256)) z c (WADD p 4) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XHalf d s) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (r s) 65536)) z c (WADD p 4) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XMov32 d s) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (r s) 4294967296)) z c (WADD p 3) h nf vf) /\
  (!d k R W (r:num -> num) z c p h nf vf. xgo (XShl d k) R W r z c p h nf vf =
    Mach (UPDATE r d (WMUL (r d) (pow2 k))) (WMUL (r d) (pow2 k) = 0)
      (MOD (DIV (r d) (pow2 (DIFF 64 k))) 2 = 1) (WADD p 4) h nf vf) /\
  (!d k R W (r:num -> num) z c p h nf vf. xgo (XShr d k) R W r z c p h nf vf =
    Mach (UPDATE r d (DIV (r d) (pow2 k))) (DIV (r d) (pow2 k) = 0)
      (MOD (DIV (r d) (pow2 (DIFF k 1))) 2 = 1) (WADD p 4) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XAnd d s) R W r z c p h nf vf =
    Mach (UPDATE r d (BAND (r d) (r s))) (BAND (r d) (r s) = 0) F (WADD p 3) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XOr d s) R W r z c p h nf vf =
    Mach (UPDATE r d (BOR (r d) (r s))) (BOR (r d) (r s) = 0) F (WADD p 3) h nf vf) /\
  (!d s R W (r:num -> num) z c p h nf vf. xgo (XXor d s) R W r z c p h nf vf =
    Mach (UPDATE r d (BXOR (r d) (r s))) (BXOR (r d) (r s) = 0) F (WADD p 3) h nf vf) /\
  (!op k R W (r:num -> num) z c p h nf vf. xgo (XNear op k) R W r z c p h nf vf =
    Mach r z c (if (if op = 131 then c else z) then WADD p 6 else WADD p k) h nf vf);

define xrel b = if b < 128 then b + 2 else 18446744073709551362 + b;

define xdecode b0 b1 b2 b3 b4 =
  if b0 = 195 then XRet else
  if b0 = 115 /\ b1 < 256 then XJae (xrel b1) else
  if b0 = 117 /\ b1 < 256 then XJne (xrel b1) else
  if b0 = 235 /\ b1 < 256 then XJmp (xrel b1) else
  if 184 <= b0 /\ b0 < 192 /\ b1 < 256 /\ b2 < 256 /\ b3 < 256 /\ b4 < 256 then
    XMovi (DIFF b0 184) (b1 + 256 * b2 + 65536 * b3 + 16777216 * b4) else
  if 64 <= b0 /\ b0 < 72 /\ MOD (DIV b0 2) 2 = 0 /\ b1 = 15 /\ b2 = 182 /\ 192 <= b3 /\ b3 < 256 then
    XByte (8 * MOD (DIV b0 4) 2 + MOD (DIV b3 8) 8) (8 * MOD b0 2 + MOD b3 8) else
  if 64 <= b0 /\ b0 < 72 /\ MOD (DIV b0 2) 2 = 0 /\ b1 = 15 /\ b2 = 183 /\ 192 <= b3 /\ b3 < 256 then
    XHalf (8 * MOD (DIV b0 4) 2 + MOD (DIV b3 8) 8) (8 * MOD b0 2 + MOD b3 8) else
  if 64 <= b0 /\ b0 < 72 /\ MOD (DIV b0 2) 2 = 0 /\ b1 = 137 /\ 192 <= b2 /\ b2 < 256 then
    XMov32 (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
  if 72 <= b0 /\ b0 < 74 /\ b1 = 193 /\ 224 <= b2 /\ b2 < 240 /\ 0 < b3 /\ b3 < 64 then
    (if b2 < 232 then XShl (8 * MOD b0 2 + MOD b2 8) b3 else XShr (8 * MOD b0 2 + MOD b2 8) b3) else
  if 72 <= b0 /\ b0 < 80 /\ MOD (DIV b0 2) 2 = 0 /\ 192 <= b2 /\ b2 < 256 then
    (if b1 = 137 then XMov (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 1 then XAdd (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 41 then XSub (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 33 then XAnd (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 9 then XOr (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 49 then XXor (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 57 then XCmp (8 * MOD b0 2 + MOD b2 8) (8 * MOD (DIV b0 4) 2 + MOD (DIV b2 8) 8) else
     if b1 = 131 /\ MOD (DIV b0 4) 2 = 0 /\ MOD (DIV b2 8) 8 = 0 /\ b3 < 128 then XAddi (8 * MOD b0 2 + MOD b2 8) b3 else
     XBad) else
  if 72 <= b0 /\ b0 < 80 /\ b1 = 139 /\ b2 < 64 /\ MOD b2 8 = 4 /\ b3 < 64 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XLoadq (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  if 72 <= b0 /\ b0 < 80 /\ b1 = 139 /\ b2 < 64 /\ MOD b2 8 = 4 /\ 192 <= b3 /\ b3 < 256 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XLoad8 (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  if 72 <= b0 /\ b0 < 80 /\ b1 = 137 /\ b2 < 64 /\ MOD b2 8 = 4 /\ 192 <= b3 /\ b3 < 256 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XStore8 (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  if 64 <= b0 /\ b0 < 72 /\ b1 = 15 /\ b2 = 182 /\ b3 < 64 /\ MOD b3 8 = 4 /\ b4 < 64 /\
     ~(MOD b4 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b4 8) 8 = 4) then
    XLoadb (8 * MOD (DIV b0 4) 2 + DIV b3 8) (8 * MOD b0 2 + MOD b4 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b4 8) 8) else
  if 64 <= b0 /\ b0 < 72 /\ b1 = 136 /\ b2 < 64 /\ MOD b2 8 = 4 /\ b3 < 64 /\
     ~(MOD b3 8 = 5) /\ ~(8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8 = 4) then
    XStoreb (8 * MOD (DIV b0 4) 2 + DIV b2 8) (8 * MOD b0 2 + MOD b3 8) (8 * MOD (DIV b0 2) 2 + MOD (DIV b3 8) 8) else
  XBad;

define xfetch (mem:num -> num) p =
  if mem p = 15 /\ (mem (p + 1) = 131 \/ mem (p + 1) = 133) /\ mem (p + 2) < 256 /\
     mem (p + 3) < 256 /\ mem (p + 4) < 256 /\ mem (p + 5) < 128 then
    XNear (mem (p + 1)) (6 + mem (p + 2) + 256 * mem (p + 3) + 65536 * mem (p + 4) + 16777216 * mem (p + 5)) else
  if mem p = 233 /\ mem (p + 1) < 256 /\ mem (p + 2) < 256 /\ mem (p + 3) < 256 /\
     128 <= mem (p + 4) /\ mem (p + 4) < 256 then
    XJmp (18446744069414584325 + mem (p + 1) + 256 * mem (p + 2) + 65536 * mem (p + 3) + 16777216 * mem (p + 4)) else
  if 72 <= mem p /\ mem p < 74 /\ 184 <= mem (p + 1) /\ mem (p + 1) < 192 then
    XMov64 (8 * MOD (mem p) 2 + DIFF (mem (p + 1)) 184)
      (mem (p + 2) + 256 * mem (p + 3) + 65536 * mem (p + 4) + 16777216 * mem (p + 5) +
       4294967296 * mem (p + 6) + 1099511627776 * mem (p + 7) + 281474976710656 * mem (p + 8) +
       72057594037927936 * mem (p + 9)) else
  xdecode (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3)) (mem (p + 4));

theorem xfetch_base: !mem p.
  ~(mem p = 15) ==> ~(mem p = 233) ==>
  ~(72 <= mem p /\ mem p < 74 /\ 184 <= mem (p + 1) /\ mem (p + 1) < 192) ==>
  xfetch mem p = xdecode (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3)) (mem (p + 4))
proof intro; simp [xfetch_def] qed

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
