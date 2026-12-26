define older w =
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
  if DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Ldrq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Strq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 4194304 = 836 /\ MOD w 1024 = 1023 then Subsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 580 /\ MOD w 1024 = 1023 then Addsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 then reg (MOD w 32) (Spadd (MOD w 32) (MOD (DIV w 1024) 4096)) else
  if DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 then reg (MOD w 32) (Strx (MOD w 32) (8 * MOD (DIV w 1024) 4096)) else
  if DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 then reg (MOD w 32) (Ldrx (MOD w 32) (8 * MOD (DIV w 1024) 4096)) else
  if DIV w 16777216 = 16 then reg (MOD w 32) (Adr (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if DIV w 1024 = 3510208 /\ MOD w 32 = 0 then reg (MOD (DIV w 32) 32) (Blr (MOD (DIV w 32) 32)) else
  if DIV w 4194304 = 580 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (Addi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096))) else
  if DIV w 4194304 = 836 then reg (MOD w 32) (reg (MOD (DIV w 32) 32) (Subi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096))) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 1 then Bne (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 3 then Blo (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 2 then Bhs (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 1 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vector (Vldr 16 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)))) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 then Vector (Vceq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 then Vector (Vmin (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 then Vector (Vadd4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 then Vector (Veor (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 then Vector (Vshl4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 then Vector (Vsri4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 then Vector (Vext (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 2048) 16)) else
  if DIV w 1024 = 1805418 then Vector (Vminv (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 229455 then reg (MOD w 32) (Vector (Vmov (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 then Vector (Vfadd (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 then Vector (Vfmul (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 2595264 then reg (MOD (DIV w 32) 32) (Vector (Vfmovd (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 1024 = 2595200 then reg (MOD w 32) (Vector (Vfmovx (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 1024 = 1279495 then reg (MOD (DIV w 32) 32) (Vector (Vinsh (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 1024 = 1279503 then reg (MOD w 32) (Vector (Vmovh (MOD w 32) (MOD (DIV w 32) 32))) else
  if DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 then Vector (Vand (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 then Vector (Vhi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 246561 then Vector (Vshrn (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 16777216 = 180 then reg (MOD w 32) (Cbz (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if DIV w 67108864 = 5 then Branch (sext 33554432 18446744073441116160 (MOD w 67108864)) else
  if w = 3596551104 then Ret else
  if MOD (DIV w 8388608) 64 = 37 /\ ~(MOD (DIV w 536870912) 4 = 1) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) then Ext (Movw (DIV w 2147483648) (MOD (DIV w 536870912) 4) (MOD w 32) (MOD (DIV w 2097152) 4) (MOD (DIV w 32) 65536)) else
  if MOD (DIV w 8388608) 64 = 34 then Ext (AddI (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096 * (1 + 4095 * MOD (DIV w 4194304) 2))) else
  if MOD (DIV w 8388608) 64 = 36 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 4194304) 2 = 0) /\ ~(MOD (DIV w 1024) 64 = 63) /\ (MOD (DIV w 4194304) 2 = 1 \/ ~(MOD (DIV w 1024) 64 = 31 \/ MOD (DIV w 1024) 64 = 47 \/ MOD (DIV w 1024) 64 = 55 \/ MOD (DIV w 1024) 64 = 59 \/ MOD (DIV w 1024) 64 = 61 \/ MOD (DIV w 1024) 64 = 62)) then Ext (LogI (DIV w 2147483648) (MOD (DIV w 536870912) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 4194304) 2) (MOD (DIV w 65536) 64) (MOD (DIV w 1024) 64)) else
  if MOD (DIV w 8388608) 64 = 38 /\ ~(MOD (DIV w 536870912) 4 = 3) /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ (MOD (DIV w 65536) 64 < 32 /\ MOD (DIV w 1024) 64 < 32)) then Ext (Bfm (DIV w 2147483648) (MOD (DIV w 536870912) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 64) (MOD (DIV w 1024) 64)) else
  if MOD (DIV w 8388608) 64 = 39 /\ MOD (DIV w 536870912) 4 = 0 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 4194304) 2 = DIV w 2147483648 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) then Ext (Extr (DIV w 2147483648) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 1024) 64)) else
  if MOD (DIV w 16777216) 32 = 16 then Ext (Pcrel (DIV w 2147483648) (MOD w 32) (if DIV w 2147483648 = 0 then (if (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) < 1048576 then (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) else (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) + 18446744073707454464) else if (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) < 1048576 then (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) * 4096 else (4 * MOD (DIV w 32) 524288 + MOD (DIV w 536870912) 4) * 4096 + 18446744065119617024)) else
  if MOD (DIV w 16777216) 32 = 10 /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) then Ext (LogR (DIV w 2147483648) (MOD (DIV w 536870912) 4) (MOD (DIV w 2097152) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 1024) 64)) else
  if MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 4194304) 4 = 3) /\ (DIV w 2147483648 = 1 \/ MOD (DIV w 1024) 64 < 32) then Ext (AddR (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 1024) 64)) else
  if MOD (DIV w 16777216) 32 = 11 /\ MOD (DIV w 2097152) 8 = 1 /\ MOD (DIV w 1024) 8 <= 4 then Ext (AddX (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 8192) 8) (MOD (DIV w 1024) 8)) else
  if MOD (DIV w 2097152) 256 = 208 /\ MOD (DIV w 1024) 64 = 0 then Ext (Adc (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if MOD (DIV w 2097152) 512 = 466 /\ MOD (DIV w 1024) 2 = 0 /\ MOD (DIV w 16) 2 = 0 then Ext (Ccmp (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 2048) 2) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 4096) 16) (MOD w 16)) else
  if MOD (DIV w 2097152) 512 = 212 /\ MOD (DIV w 2048) 2 = 0 then Ext (Csel (DIV w 2147483648) (MOD (DIV w 1073741824) 2) (MOD (DIV w 1024) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 4096) 16)) else
  if MOD (DIV w 2097152) 1024 = 726 /\ MOD (DIV w 65536) 32 = 0 /\ MOD (DIV w 1024) 64 <= 5 /\ (DIV w 2147483648 = 1 \/ ~(MOD (DIV w 1024) 64 = 3)) then Ext (Dp1 (DIV w 2147483648) (MOD (DIV w 1024) 64) (MOD w 32) (MOD (DIV w 32) 32)) else
  if MOD (DIV w 2097152) 1024 = 214 /\ (MOD (DIV w 1024) 64 = 2 \/ MOD (DIV w 1024) 64 = 3 \/ (8 <= MOD (DIV w 1024) 64 /\ MOD (DIV w 1024) 64 <= 11)) then Ext (Dp2 (DIV w 2147483648) (MOD (DIV w 1024) 64) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if MOD (DIV w 16777216) 128 = 27 /\ (MOD (DIV w 2097152) 8 = 0 \/ (DIV w 2147483648 = 1 /\ (MOD (DIV w 2097152) 8 = 1 \/ MOD (DIV w 2097152) 8 = 5 \/ ((MOD (DIV w 2097152) 8 = 2 \/ MOD (DIV w 2097152) 8 = 6) /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 32 = 31)))) then Ext (Dp3 (DIV w 2147483648) (MOD (DIV w 2097152) 8) (MOD (DIV w 32768) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 1024) 32)) else
  if DIV w 16777216 = 84 /\ MOD (DIV w 16) 2 = 0 then Ext (Bcond (MOD w 16) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if DIV w 67108864 = 37 then Ext (Bl (sext 33554432 18446744073441116160 (MOD w 67108864))) else
  if (DIV w 1024 = 3508160 \/ DIV w 1024 = 3510208 \/ DIV w 1024 = 3512256) /\ MOD w 32 = 0 then Ext (Breg (MOD (DIV w 2097152) 4) (MOD (DIV w 32) 32)) else
  if MOD (DIV w 33554432) 64 = 26 then Ext (Cbr (DIV w 2147483648) (MOD (DIV w 16777216) 2) (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if MOD (DIV w 33554432) 64 = 27 then Ext (Tbr (MOD (DIV w 16777216) 2) (MOD w 32) (32 * DIV w 2147483648 + MOD (DIV w 524288) 32) (sext 8192 18446744073709486080 (MOD (DIV w 32) 16384))) else
  if MOD (DIV w 16777216) 64 = 57 /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) then Ext (Ldst (DIV w 1073741824) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) 0 (MOD (DIV w 1024) 4096 * (if DIV w 1073741824 = 0 then 1 else if DIV w 1073741824 = 1 then 2 else if DIV w 1073741824 = 2 then 4 else 8))) else
  if MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 0 /\ ~(MOD (DIV w 1024) 4 = 2) /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) /\ (MOD (DIV w 1024) 4 = 0 \/ ~(MOD (DIV w 32) 32 = MOD w 32) \/ MOD (DIV w 32) 32 = 31) then Ext (Ldst (DIV w 1073741824) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (if MOD (DIV w 1024) 4 = 0 then 0 else if MOD (DIV w 1024) 4 = 1 then 2 else 1) (if MOD (DIV w 4096) 512 < 256 then MOD (DIV w 4096) 512 else MOD (DIV w 4096) 512 + 18446744073709551104)) else
  if MOD (DIV w 16777216) 64 = 56 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 4 = 2 /\ MOD (DIV w 16384) 2 = 1 /\ (MOD (DIV w 4194304) 4 <= 1 \/ (MOD (DIV w 4194304) 4 = 2 /\ DIV w 1073741824 <= 2) \/ (MOD (DIV w 4194304) 4 = 3 /\ DIV w 1073741824 <= 1)) then Ext (Ldsr (DIV w 1073741824) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 8192) 8) (MOD (DIV w 4096) 2)) else
  if MOD (DIV w 16777216) 64 = 24 /\ DIV w 1073741824 <= 2 then Ext (Ldlit (if DIV w 1073741824 = 1 then 3 else 2) (if DIV w 1073741824 = 2 then 2 else 1) (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288))) else
  if MOD (DIV w 67108864) 16 = 10 /\ 1 <= MOD (DIV w 8388608) 8 /\ MOD (DIV w 8388608) 8 <= 3 /\ (DIV w 1073741824 = 0 \/ DIV w 1073741824 = 2 \/ (DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 2 = 1)) /\ ~(MOD (DIV w 4194304) 2 = 1 /\ MOD w 32 = MOD (DIV w 1024) 32) /\ (MOD (DIV w 8388608) 8 = 2 \/ (~(MOD w 32 = MOD (DIV w 32) 32) /\ ~(MOD (DIV w 1024) 32 = MOD (DIV w 32) 32)) \/ MOD (DIV w 32) 32 = 31) then Ext (Ldp (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 1024) 32) (MOD (DIV w 32) 32) (if MOD (DIV w 8388608) 8 = 2 then 0 else if MOD (DIV w 8388608) 8 = 3 then 1 else 2) (if DIV w 1073741824 = 2 then (if MOD (DIV w 32768) 128 < 64 then MOD (DIV w 32768) 128 * 8 else MOD (DIV w 32768) 128 * 8 + 18446744073709550592) else if MOD (DIV w 32768) 128 < 64 then MOD (DIV w 32768) 128 * 4 else MOD (DIV w 32768) 128 * 4 + 18446744073709551104)) else
  if MOD (DIV w 67108864) 4 = 3 then wdecode w else
  Undefined;

theorem keep_if: !b (x:instr) y z. (y = Undefined \/ z = y) ==> ((if b then x else y) = Undefined \/ (if b then x else z) = (if b then x else y))
proof intro; cases "b" { right; simp } { simp; assumption } qed

theorem keep_one: !b c n x y z. (c <=> b /\ ~(n = 31)) ==> (y = Undefined \/ z = y) ==>
  ((if b then reg n x else y) = Undefined \/ (if c then x else z) = (if b then reg n x else y))
proof intro; rewrite [h1]; unfold [reg_def]; cases "b:bool" { cases "n = 31" { left; simp } { right; simp } } { simp; assumption } qed

theorem keep_two: !b c n m x y z. (c <=> b /\ ~(n = 31) /\ ~(m = 31)) ==> (y = Undefined \/ z = y) ==>
  ((if b then reg n (reg m x) else y) = Undefined \/ (if c then x else z) = (if b then reg n (reg m x) else y))
proof intro; rewrite [h1]; unfold [reg_def]; cases "b:bool" { cases "n = 31" { left; simp } { cases "m = 31" { left; simp } { right; simp } } } { simp; assumption } qed

theorem keep_three: !b c n m k x y z. (c <=> b /\ ~(n = 31) /\ ~(m = 31) /\ ~(k = 31)) ==> (y = Undefined \/ z = y) ==>
  ((if b then reg n (reg m (reg k x)) else y) = Undefined \/ (if c then x else z) = (if b then reg n (reg m (reg k x)) else y))
proof intro; rewrite [h1]; unfold [reg_def]; cases "b:bool" { cases "n = 31" { left; simp } { cases "m = 31" { left; simp } { cases "k = 31" { left; simp } { right; simp } } } } { simp; assumption } qed

theorem old_words_stay: !w. older w = Undefined \/ decode w = older w
proof
  intro; unfold [older_def, decode_def]
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_two { split >> intro >> conjs >> assumption } }
  repeat { apply keep_three { split >> intro >> conjs >> assumption } }
  repeat { apply keep_two { split >> intro >> conjs >> assumption } }
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_two { split >> intro >> conjs >> assumption } }
  repeat { apply keep_three { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_two { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  repeat { apply keep_two { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  repeat { apply keep_one { split >> intro >> conjs >> assumption } }
  repeat { apply keep_if }
  left; simp
qed

define older_wide w =
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 2 = 1 /\ (((MOD (DIV w 2048) 32) = 16 \/ (MOD (DIV w 2048) 32) = 17 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 2048) 32) = 6 \/ (MOD (DIV w 2048) 32) = 7) \/ ~((MOD (DIV w 4194304) 4) = 3) /\ ((MOD (DIV w 2048) 32) = 19 /\ (MOD (DIV w 536870912) 2) = 0 \/ (MOD (DIV w 2048) 32) = 18 \/ (MOD (DIV w 2048) 32) = 12 \/ (MOD (DIV w 2048) 32) = 13)) then Wide (Wthree (MOD (DIV w 536870912) 2) (MOD (DIV w 2048) 32) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 64 = 7 then Wide (Wlogic (MOD (DIV w 536870912) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 4 = 0 /\ ~((MOD (DIV w 4194304) 4) = 3) /\ ((MOD (DIV w 4096) 16) <= 3 \/ (MOD (DIV w 4096) 16) = 8 \/ (MOD (DIV w 4096) 16) = 10 \/ (MOD (DIV w 4096) 16) = 12) then Wide (Wlong (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 16) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 4194304) 128 = 62 /\ MOD (DIV w 1024) 2 = 0 /\ ((MOD (DIV w 4096) 16) = 8 /\ (MOD (DIV w 536870912) 2) = 0 \/ (MOD (DIV w 4096) 16) = 0 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 4096) 16) = 4 /\ (MOD (DIV w 536870912) 2) = 1) then Wide (Wpart (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 16) (MOD (DIV w 2097152) 2) (MOD (DIV w 2048) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 4194304) 128 = 62 /\ MOD (DIV w 1024) 2 = 0 /\ ((MOD (DIV w 4096) 16) = 2 \/ (MOD (DIV w 4096) 16) = 6 \/ (MOD (DIV w 4096) 16) = 10) then Wide (Wpartl (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 16) (MOD (DIV w 2097152) 2) (MOD (DIV w 2048) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 1804310 then Wide (Wnot (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 1280022 then Wide (Wcnt (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 8192) 512 = 256 /\ MOD (DIV w 1024) 4 = 2 /\ (MOD (DIV w 536870912) 2) + (MOD (DIV w 4096) 2) + (MOD (DIV w 4194304) 4) <= 2 /\ ((MOD (DIV w 4096) 2) = 0 \/ (MOD (DIV w 536870912) 2) = 0 /\ (MOD (DIV w 4194304) 4) = 0) then Wide (Wrev (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 1024) 4096 = 2094 then Wide (Wsign (MOD (DIV w 536870912) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 32768) 128 = 64 /\ MOD (DIV w 1024) 16 = 10 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wpairs (MOD (DIV w 536870912) 2) (MOD (DIV w 16384) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 16777216) 64 = 14 /\ MOD (DIV w 1024) 4096 = 2122 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wcut (MOD (DIV w 1073741824) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 1024) 4096 = 3086 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wsum (MOD (DIV w 536870912) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 16777216 = 78 /\ MOD (DIV w 1024) 4096 = 3182 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wadds (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 131072) 32 = 24 /\ MOD (DIV w 1024) 64 = 42 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wmost (MOD (DIV w 536870912) 2) (MOD (DIV w 65536) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 16777216 = 78 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 4 = 2 /\ ~((MOD (DIV w 4096) 8) = 0) /\ ~((MOD (DIV w 4096) 8) = 4) then Wide (Wmix (MOD (DIV w 4096) 8) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 0 then Wide (Wtable 0 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 8388608) 64 = 30 /\ MOD (DIV w 1024) 2 = 1 /\ 8 <= (MOD (DIV w 65536) 128) /\ ((MOD (DIV w 2048) 32) = 0 \/ (MOD (DIV w 2048) 32) = 2 \/ (MOD (DIV w 2048) 32) = 8 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 2048) 32) = 10) then Wide (Wshift (MOD (DIV w 536870912) 2) (MOD (DIV w 2048) 32) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 8388608) 128 = 30 /\ MOD (DIV w 4096) 16 = 8 /\ MOD (DIV w 1024) 2 = 1 /\ 8 <= (MOD (DIV w 65536) 128) /\ (MOD (DIV w 65536) 128) < 64 then Wide (Wtake (MOD (DIV w 1073741824) 2) (MOD (DIV w 2048) 2) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 8388608) 64 = 30 /\ MOD (DIV w 1024) 64 = 41 /\ 8 <= (MOD (DIV w 65536) 128) /\ (MOD (DIV w 65536) 128) < 64 then Wide (Wgrow (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 1 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wcopy (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 3 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wdup (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 7 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wput (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 2097152) 512 = 112 /\ MOD (DIV w 1024) 64 = 15 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) /\ (MOD (MOD (DIV w 65536) 32) 8 = 0 <=> (MOD (DIV w 1073741824) 2) = 1) then Wide (Wget (MOD (DIV w 1073741824) 2) (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 4 = 2 /\ (MOD (DIV w 4096) 16) <= 5 then Wide (Wtwo (MOD (DIV w 4096) 16) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 32 = 16 /\ ((MOD (DIV w 32768) 64) <= 3 \/ 8 <= (MOD (DIV w 32768) 64) /\ (MOD (DIV w 32768) 64) <= 12) then Wide (Wone (MOD (DIV w 32768) 64) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 4194304 = 125 then Wide (Wfuse (MOD (DIV w 2097152) 2) (MOD (DIV w 32768) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 1024) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 8 /\ MOD w 32 = 0 then Wide (Wtest (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 131072 = 20273 /\ MOD (DIV w 1024) 64 = 0 then Wide (Wreal (MOD (DIV w 65536) 2) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 131072 = 20284 /\ MOD (DIV w 1024) 64 = 0 then Wide (Wwhole (MOD (DIV w 65536) 2) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 8388608 = 123 then Wide (Wq (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096)) else
  if MOD (DIV w 8388608) 128 = 122 then Wide (Ws (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096)) else
  if DIV w 8388608 = 121 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 1024) 4 = 0 then Wide (Wqnear (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 4096) 512)) else
  if MOD (DIV w 8388608) 128 = 120 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 1024) 4 = 0 then Wide (Wsnear (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 4096) 512)) else
  if DIV w 8388608 = 121 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 8192) 8 = 3 /\ MOD (DIV w 1024) 4 = 2 then Wide (Wqfar (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 4096) 2)) else
  if MOD (DIV w 8388608) 128 = 120 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 8192) 8 = 3 /\ MOD (DIV w 1024) 4 = 2 then Wide (Wsfar (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 4096) 2)) else
  if MOD (DIV w 8388608) 128 = 90 /\ ~((DIV w 1073741824) = 3) /\ ~((MOD (DIV w 4194304) 2) = 1 /\ (MOD w 32) = (MOD (DIV w 1024) 32)) then Wide (Wtwin (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD w 32) (MOD (DIV w 1024) 32) (MOD (DIV w 32) 32) (MOD (DIV w 32768) 128)) else
  if DIV w 8388608 = 152 /\ MOD (DIV w 65536) 64 = 0 /\ ((MOD (DIV w 4096) 16) = 8 \/ (MOD (DIV w 4096) 16) = 4 \/ (MOD (DIV w 4096) 16) = 0) then Wide (Wmany (MOD (DIV w 4194304) 2) (MOD (DIV w 4096) 16) (MOD (DIV w 1024) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  Undefined;

theorem keep_table: !b c (x:instr) x2 y z. (c ==> b /\ x = x2) ==> (b ==> ~c ==> y = Undefined) ==> (y = Undefined \/ z = y) ==>
  ((if c then x2 else y) = Undefined \/ (if b then x else z) = (if c then x2 else y))
proof
  intro; cases "c:bool"
  { right; have both "b /\ x = x2" { apply h1; assumption }; conjs; simp }
  { cases "b:bool" { left; have none "y = Undefined" { apply h2 >> assumption }; simp } { simp; assumption } }
qed

theorem old_wide_words_stay: !w. older_wide w = Undefined \/ wdecode w = older_wide w
proof
  intro; unfold [older_wide_def, wdecode_def]
  repeat { apply keep_if }
  apply keep_table
  { intro; conjs
    have low "MOD (DIV w 1024) 8 = 0" { arith }
    have high "MOD (DIV w 32768) 2 = 0" { arith }
    have none "MOD (DIV w 8192) 4 = 0" { arith }
    simp [low, high, none] }
  { intro; conjs
    have a "DIV w 1073741824 = 1" { arith }
    have b "DIV w 2147483648 = 0" { arith }
    have c "DIV w 8388608 = 156" { arith }
    have d "DIV w 4194304 = 312" { arith }
    have e "DIV w 131072 < 10000" { arith }
    have f "~(MOD (DIV w 1024) 64 = 1)" { arith }
    have g "~(MOD (DIV w 1024) 64 = 3)" { arith }
    have i "~(MOD (DIV w 1024) 64 = 7)" { arith }
    have j "~(MOD (DIV w 1024) 64 = 15)" { arith }
    have k "~(DIV w 131072 = 20273)" { arith }
    have l "~(DIV w 131072 = 20284)" { arith }
    simp [a, b, c, d, f, g, i, j, k, l] }
  repeat { apply keep_if }
  left; simp
qed

define halved x y d R W (r:num -> num) z c p (h:num -> num) nf vf =
  ?f. wgo y R W r z c p h nf vf = wset r d f z c p h nf vf /\ wgo x R W r z c p h nf vf = wset r d (\i. if i < 8 then f i else 0) z c p h nf vf;

theorem lower_half_0: !u o e d n m R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 0 u o e d n m) (Wthree u o e d n m) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 0 u o e (lanes r d) (lanes r n) (lanes r m)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_1: !u e d n m R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 1 u 0 e d n m) (Wlogic u e d n m) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 1 u 0 e (lanes r d) (lanes r n) (lanes r m)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_2: !d n R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 2 0 0 0 d n 0) (Wnot d n) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 2 0 0 0 (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_3: !d n R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 3 0 0 0 d n 0) (Wcnt d n) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 3 0 0 0 (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_4: !u o e d n R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 4 u o e d n 0) (Wrev u o e d n) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 4 u o e (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_5: !u e d n R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 5 u 0 e d n 0) (Wsign u e d n) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 5 u 0 e (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed

theorem lower_half_6: !u o v d n R W (r:num -> num) z c p (h:num -> num) nf vf. halved (Wlow 6 u o v d n 0) (Wshift u o v d n) d R W r z c p h nf vf
proof intro; unfold [halved_def]; rewrite [wgo_def]; exists "wgroup 6 u o v (lanes r d) (lanes r n) (lanes r 0)"; split { unfold [wgroup_def]; simp } { rewrite [] } qed
