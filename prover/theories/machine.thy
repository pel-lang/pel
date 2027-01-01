define reg n i = if n = 31 then Undefined else i;

define sext half high n = if n < half then 4 * n else 4 * n + high;

define wdecode w =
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
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 8 = 0 /\ MOD (DIV w 32768) 2 = 0 then Wide (Wtable (MOD (DIV w 8192) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1073741824 = 1 /\ MOD (DIV w 8388608) 64 = 30 /\ MOD (DIV w 1024) 2 = 1 /\ 8 <= (MOD (DIV w 65536) 128) /\ ((MOD (DIV w 2048) 32) = 0 \/ (MOD (DIV w 2048) 32) = 2 \/ (MOD (DIV w 2048) 32) = 8 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 2048) 32) = 10) then Wide (Wshift (MOD (DIV w 536870912) 2) (MOD (DIV w 2048) 32) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 8388608) 128 = 30 /\ MOD (DIV w 4096) 16 = 8 /\ MOD (DIV w 1024) 2 = 1 /\ 8 <= (MOD (DIV w 65536) 128) /\ (MOD (DIV w 65536) 128) < 64 then Wide (Wtake (MOD (DIV w 1073741824) 2) (MOD (DIV w 2048) 2) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 8388608) 64 = 30 /\ MOD (DIV w 1024) 64 = 41 /\ 8 <= (MOD (DIV w 65536) 128) /\ (MOD (DIV w 65536) 128) < 64 then Wide (Wgrow (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 1 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wcopy (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 3 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wdup (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 624 /\ MOD (DIV w 1024) 64 = 7 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) then Wide (Wput (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 2097152) 512 = 112 /\ MOD (DIV w 1024) 64 = 15 /\ ~(MOD (MOD (DIV w 65536) 32) 16 = 0) /\ (MOD (MOD (DIV w 65536) 32) 8 = 0 <=> (MOD (DIV w 1073741824) 2) = 1) then Wide (Wget (MOD (DIV w 1073741824) 2) (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 493952 then Wide (Wfmovw (MOD w 32) (MOD (DIV w 32) 32)) else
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
  if DIV w 1073741824 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 2 = 1 /\ (((MOD (DIV w 2048) 32) = 16 \/ (MOD (DIV w 2048) 32) = 17 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 2048) 32) = 6 \/ (MOD (DIV w 2048) 32) = 7) \/ ~((MOD (DIV w 4194304) 4) = 3) /\ ((MOD (DIV w 2048) 32) = 19 /\ (MOD (DIV w 536870912) 2) = 0 \/ (MOD (DIV w 2048) 32) = 18 \/ (MOD (DIV w 2048) 32) = 12 \/ (MOD (DIV w 2048) 32) = 13)) /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wlow 0 (MOD (DIV w 536870912) 2) (MOD (DIV w 2048) 32) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1073741824 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 64 = 7 then Wide (Wlow 1 (MOD (DIV w 536870912) 2) 0 (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 755734 then Wide (Wlow 2 0 0 0 (MOD w 32) (MOD (DIV w 32) 32) 0) else
  if DIV w 1024 = 231446 then Wide (Wlow 3 0 0 0 (MOD w 32) (MOD (DIV w 32) 32) 0) else
  if DIV w 1073741824 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 8192) 512 = 256 /\ MOD (DIV w 1024) 4 = 2 /\ (MOD (DIV w 536870912) 2) + (MOD (DIV w 4096) 2) + (MOD (DIV w 4194304) 4) <= 2 /\ ((MOD (DIV w 4096) 2) = 0 \/ (MOD (DIV w 536870912) 2) = 0 /\ (MOD (DIV w 4194304) 4) = 0) then Wide (Wlow 4 (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 2) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) 0) else
  if DIV w 1073741824 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 1024) 4096 = 2094 /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wlow 5 (MOD (DIV w 536870912) 2) 0 (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) 0) else
  if DIV w 1073741824 = 0 /\ MOD (DIV w 8388608) 64 = 30 /\ MOD (DIV w 1024) 2 = 1 /\ 8 <= (MOD (DIV w 65536) 128) /\ ((MOD (DIV w 2048) 32) = 0 \/ (MOD (DIV w 2048) 32) = 2 \/ (MOD (DIV w 2048) 32) = 8 /\ (MOD (DIV w 536870912) 2) = 1 \/ (MOD (DIV w 2048) 32) = 10) /\ (MOD (DIV w 65536) 128) < 64 then Wide (Wlow 6 (MOD (DIV w 536870912) 2) (MOD (DIV w 2048) 32) (MOD (DIV w 65536) 128) (MOD w 32) (MOD (DIV w 32) 32) 0) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 524288) 1024 = 480 /\ MOD (DIV w 1024) 4 = 1 /\ (MOD (MOD (DIV w 4096) 16) 2 = 0 \/ 12 < (MOD (DIV w 4096) 16)) /\ ~((MOD (DIV w 4096) 16) = 15 /\ (MOD (DIV w 536870912) 2) = 1 /\ (MOD (DIV w 1073741824) 2) = 0) then Wide (Wconst (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 16) (32 * (MOD (DIV w 65536) 8) + (MOD (DIV w 32) 32)) (MOD w 32)) else
  if DIV w 1024 = 1555566 then Wide (Whalves (MOD w 32) (MOD (DIV w 32) 32)) else
  if MOD (DIV w 16777216) 64 = 60 /\ MOD (DIV w 2097152) 2 = 0 /\ MOD (DIV w 1024) 2 = 1 /\ ((MOD (DIV w 8388608) 2) = 0 \/ DIV w 1073741824 = 0) then Wide (Wmove (if (MOD (DIV w 8388608) 2) = 1 then 4 else DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD (DIV w 2048) 2) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 4096) 512)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 2097152) 512 = 108 /\ MOD (DIV w 1024) 64 = 33 then Wide (Wstlane (DIV w 1073741824) (MOD (DIV w 65536) 32) (MOD w 32) (MOD (DIV w 32) 32)) else
  if (MOD (DIV w 8388608) 128 = 89 \/ MOD (DIV w 8388608) 128 = 91) /\ ~(DIV w 1073741824 = 3) /\ ~((MOD (DIV w 4194304) 2) = 1 /\ (MOD w 32) = (MOD (DIV w 1024) 32)) then Wide (Wtwins (DIV w 1073741824) (MOD (DIV w 4194304) 2) (MOD (DIV w 16777216) 2) (MOD w 32) (MOD (DIV w 1024) 32) (MOD (DIV w 32) 32) (MOD (DIV w 32768) 128)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 16777216) 64 = 12 /\ MOD (DIV w 2097152) 2 = 0 /\ ((MOD (DIV w 8388608) 2) = 1 \/ (MOD (DIV w 65536) 32) = 0) /\ ((MOD (DIV w 4096) 16) = 0 \/ (MOD (DIV w 4096) 16) = 4 \/ (MOD (DIV w 4096) 16) = 8 \/ (MOD (DIV w 4096) 16) = 2 \/ (MOD (DIV w 4096) 16) = 6 \/ (MOD (DIV w 4096) 16) = 7 \/ (MOD (DIV w 4096) 16) = 10) /\ ~((MOD (DIV w 1024) 4) = 3 /\ (MOD (DIV w 1073741824) 2) = 0 /\ ((MOD (DIV w 4096) 16) = 0 \/ (MOD (DIV w 4096) 16) = 4 \/ (MOD (DIV w 4096) 16) = 8)) then Wide (Wmore (MOD (DIV w 1073741824) 2) (MOD (DIV w 8388608) 2) (MOD (DIV w 4194304) 2) (MOD (DIV w 65536) 32) (MOD (DIV w 4096) 16) (MOD (DIV w 1024) 4) (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2147483648 = 0 /\ MOD (DIV w 16777216) 32 = 14 /\ MOD (DIV w 2097152) 2 = 1 /\ ((MOD (DIV w 1024) 64) = 16 \/ (MOD (DIV w 1024) 64) = 24) /\ ~((MOD (DIV w 4194304) 4) = 3) then Wide (Wnarrow (MOD (DIV w 1073741824) 2) (MOD (DIV w 536870912) 2) (MOD (DIV w 4096) 16) (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 16777216 = 78 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 64 = 47 then Wide (Waddp (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 524288 = 2528 /\ MOD (DIV w 1024) 8 = 5 /\ MOD (DIV w 4096) 16 < 12 then Wide (Worr (MOD (DIV w 4096) 16) (32 * (MOD (DIV w 65536) 8) + MOD (DIV w 32) 32) (MOD w 32)) else
  if DIV w 16777216 = 110 /\ MOD (DIV w 2097152) 2 = 1 /\ MOD (DIV w 1024) 64 = 17 then Wide (Wushl (MOD (DIV w 4194304) 4) (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  Undefined;

define decode w =
  if DIV w 2097152 = 1684 /\ ~((MOD w 32) = 31) then Movz (MOD w 32) (MOD (DIV w 32) 65536) else
  if DIV w 2097152 = 1360 /\ MOD (DIV w 32) 2048 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Mov (MOD w 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1238 /\ MOD (DIV w 1024) 64 = 2 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Udiv (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1104 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Andx (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1360 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Orr (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1616 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Eor (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1624 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Sub (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1112 /\ MOD (DIV w 1024) 64 = 0 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Add (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1240 /\ MOD (DIV w 1024) 64 = 31 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Mul (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1880 /\ MOD (DIV w 1024) 64 = 0 /\ MOD w 32 = 31 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Cmp (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 32 = 81066175 /\ ~((MOD w 32) = 31) then CsetEq (MOD w 32) else
  if DIV w 32 = 81066303 /\ ~((MOD w 32) = 31) then CsetLo (MOD w 32) else
  if DIV w 1024 = 3461695 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) then Lsr8 (MOD w 32) (MOD (DIV w 32) 32) else
  if DIV w 2097152 = 451 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Ldrb (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 449 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Strb (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1987 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Ldrq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 1985 /\ MOD (DIV w 1024) 64 = 30 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Strq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 4194304 = 836 /\ MOD w 1024 = 1023 then Subsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 580 /\ MOD w 1024 = 1023 then Addsp (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 580 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) then Spadd (MOD w 32) (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 996 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) then Strx (MOD w 32) (8 * MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 997 /\ MOD (DIV w 32) 32 = 31 /\ ~((MOD w 32) = 31) then Ldrx (MOD w 32) (8 * MOD (DIV w 1024) 4096) else
  if DIV w 16777216 = 16 /\ ~((MOD w 32) = 31) then Adr (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 1024 = 3510208 /\ MOD w 32 = 0 /\ ~((MOD (DIV w 32) 32) = 31) then Blr (MOD (DIV w 32) 32) else
  if DIV w 4194304 = 580 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) then Addi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096) else
  if DIV w 4194304 = 836 /\ ~((MOD w 32) = 31) /\ ~((MOD (DIV w 32) 32) = 31) then Subi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 1024) 4096) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 1 then Bne (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 3 then Blo (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 16777216 = 84 /\ MOD w 32 = 2 then Bhs (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
  if DIV w 2097152 = 483 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Vector (Vldr 1 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 1507 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Vector (Vldr 4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 2019 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Vector (Vldr 8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 487 /\ MOD (DIV w 1024) 64 = 26 /\ ~((MOD (DIV w 32) 32) = 31) /\ ~((MOD (DIV w 65536) 32) = 31) then Vector (Vldr 16 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 35 then Vector (Vceq (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 27 then Vector (Vmin (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 629 /\ MOD (DIV w 1024) 64 = 33 then Vector (Vadd4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 7 then Vector (Veor (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 633 /\ MOD (DIV w 1024) 64 = 21 then Vector (Vshl4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 889 /\ MOD (DIV w 1024) 64 = 17 then Vector (Vsri4 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 880 /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 0 then Vector (Vext (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) (MOD (DIV w 2048) 16)) else
  if DIV w 1024 = 1805418 then Vector (Vminv (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 229455 /\ ~((MOD w 32) = 31) then Vector (Vmov (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 10 then Vector (Vfadd (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 243 /\ MOD (DIV w 1024) 64 = 2 then Vector (Vfmul (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 2595264 /\ ~((MOD (DIV w 32) 32) = 31) then Vector (Vfmovd (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 2595200 /\ ~((MOD w 32) = 31) then Vector (Vfmovx (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 1279495 /\ ~((MOD (DIV w 32) 32) = 31) then Vector (Vinsh (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 1024 = 1279503 /\ ~((MOD w 32) = 31) then Vector (Vmovh (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 7 then Vector (Vand (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 13 then Vector (Vhi (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32)) else
  if DIV w 1024 = 246561 then Vector (Vshrn (MOD w 32) (MOD (DIV w 32) 32)) else
  if DIV w 16777216 = 180 /\ ~((MOD w 32) = 31) then Cbz (MOD w 32) (sext 262144 18446744073707454464 (MOD (DIV w 32) 524288)) else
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
  if w = 3573751839 then Branch 4 else
  Undefined;

define word a b c d = a + 256 * b + 65536 * c + 16777216 * d;

define aligned p = ?k. p = 4 * k;

define names18_at w k = (MOD (DIV w k) 32 = 18);

define names18_in w kind =
  if kind = 8 \/ kind = 9 then
    names18_at w 1 \/ names18_at w 32 /\ 1 < MOD (DIV w 8388608) 8 /\ ~(MOD (DIV w 8388608) 8 = 5) \/ names18_at w 65536 /\ MOD (DIV w 8388608) 8 = 7
  else if kind = 10 \/ kind = 11 then
    ~(MOD (DIV w 67108864) 32 = 5) /\ ~(DIV w 16777216 = 84) /\ (names18_at w 1 \/ names18_at w 32 /\ DIV w 33554432 = 107)
  else if kind = 5 \/ kind = 13 then
    names18_at w 1 \/ names18_at w 32 \/ names18_at w 65536 /\ ~(MOD (DIV w 2097152) 256 = 210 /\ MOD (DIV w 2048) 2 = 1) \/ names18_at w 1024 /\ MOD (DIV w 16777216) 32 = 27
  else if kind = 7 \/ kind = 15 then
    (if MOD (DIV w 2097152) 256 = 112 /\ DIV w 2147483648 = 0 /\ ~(MOD (DIV w 2048) 16 = 0) /\ MOD (DIV w 32768) 2 = 0 /\ MOD (DIV w 1024) 2 = 1 then
      (if MOD (DIV w 8192) 2 = 1 then names18_at w 1 else names18_at w 32)
    else if MOD (DIV w 16777216) 32 = 30 /\ MOD (DIV w 1073741824) 2 = 0 /\ (MOD (DIV w 2097152) 2 = 0 \/ MOD (DIV w 1024) 64 = 0) then
      (if MOD (DIV w 65536) 8 = 2 \/ MOD (DIV w 65536) 8 = 3 \/ MOD (DIV w 65536) 8 = 7 then names18_at w 32 else names18_at w 1)
    else F)
  else if MOD kind 2 = 0 /\ 2 < kind then
    (if MOD (DIV w 16777216) 64 = 24 \/ MOD (DIV w 16777216) 64 = 28 then names18_at w 1 /\ MOD (DIV w 67108864) 2 = 0
    else names18_at w 32 \/
      names18_at w 1 /\ (MOD (DIV w 67108864) 2 = 0 \/ MOD (DIV w 134217728) 8 = 3) \/
      names18_at w 1024 /\ MOD (DIV w 67108864) 2 = 0 /\ MOD (DIV w 134217728) 4 = 1 \/
      names18_at w 65536 /\ (MOD (DIV w 134217728) 8 = 1 \/ MOD (DIV w 134217728) 8 = 3 \/ MOD (DIV w 134217728) 8 = 7 /\ MOD (DIV w 16777216) 2 = 0 /\ MOD (DIV w 2097152) 2 = 1))
  else F;

define names18 w =
  if names18_at w 1 \/ names18_at w 32 \/ names18_at w 1024 \/ names18_at w 65536 then names18_in w (MOD (DIV w 33554432) 16) else F;

define understood w = if names18 w then Undefined else decode w;

define fetch (mem:num -> num) p =
  if aligned p then understood (word (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3)))
  else Undefined;

datatype bytes = End | Byte num bytes;

primrec loaded:
  (!(mem:num -> num) p. loaded End mem p <=> T) /\
  (!b rest mem p. loaded (Byte b rest) mem p <=> mem p = b /\ loaded rest mem (p + 1));

primrec vencode:
  (!w t n m. vencode (Vldr w t n m) =
    (if w = 1 then 1012951040 else if w = 4 then 3160434688
     else if w = 8 then 4234176512 else 1021339648) + 65536 * m + 32 * n + t) /\
  (!d n m. vencode (Vceq d n m) = 1847626752 + 65536 * m + 32 * n + d) /\
  (!d n m. vencode (Vmin d n m) = 1847618560 + 65536 * m + 32 * n + d) /\
  (!d n. vencode (Vminv d n) = 1848748032 + 32 * n + d) /\
  (!d n. vencode (Vmov d n) = 234961920 + 32 * n + d) /\
  (!d n m. vencode (Vfadd d n m) = 509618176 + 65536 * m + 32 * n + d) /\
  (!d n m. vencode (Vfmul d n m) = 509609984 + 65536 * m + 32 * n + d) /\
  (!d n. vencode (Vfmovd d n) = 2657550336 + 32 * n + d) /\
  (!d n. vencode (Vfmovx d n) = 2657484800 + 32 * n + d) /\
  (!d n m. vencode (Vadd4 d n m) = 1319142400 + 65536 * m + 32 * n + d) /\
  (!d n m. vencode (Veor d n m) = 1847598080 + 65536 * m + 32 * n + d) /\
  (!d n k. vencode (Vshl4 d n k) = 1327518720 + 65536 * k + 32 * n + d) /\
  (!d n k. vencode (Vsri4 d n k) = 1864385536 + 65536 * k + 32 * n + d) /\
  (!d n m k. vencode (Vext d n m k) = 1845493760 + 65536 * m + 2048 * k + 32 * n + d) /\
  (!d n. vencode (Vinsh d n) = 1310202880 + 32 * n + d) /\
  (!d n. vencode (Vmovh d n) = 1310211072 + 32 * n + d) /\
  (!d n m. vencode (Vand d n m) = 1310727168 + 65536 * m + 32 * n + d) /\
  (!d n m. vencode (Vhi d n m) = 1847604224 + 65536 * m + 32 * n + d) /\
  (!d n. vencode (Vshrn d n) = 252478464 + 32 * n + d);

primrec aencode:
  (!sf opc d hw v. aencode (Movw sf opc d hw v) = 310378496 + 2147483648 * sf + 536870912 * opc + 2097152 * hw + 32 * v + d) /\
  (!sf op s d n v. aencode (AddI sf op s d n v) = 285212672 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * ((if v < 4096 then 0 else 1)) + 1024 * ((if v < 4096 then v else DIV v 4096)) + 32 * n + d) /\
  (!sf opc d n nb ir is. aencode (LogI sf opc d n nb ir is) = 301989888 + 2147483648 * sf + 536870912 * opc + 4194304 * nb + 65536 * ir + 1024 * is + 32 * n + d) /\
  (!sf opc d n ir is. aencode (Bfm sf opc d n ir is) = 318767104 + 2147483648 * sf + 536870912 * opc + 4194304 * sf + 65536 * ir + 1024 * is + 32 * n + d) /\
  (!sf d n m a. aencode (Extr sf d n m a) = 327155712 + 2147483648 * sf + 4194304 * sf + 65536 * m + 1024 * a + 32 * n + d) /\
  (!op d off. aencode (Pcrel op d off) = 268435456 + 2147483648 * op + 536870912 * (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + 32 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + d) /\
  (!sf opc ng t d n m a. aencode (LogR sf opc ng t d n m a) = 167772160 + 2147483648 * sf + 536870912 * opc + 4194304 * t + 2097152 * ng + 65536 * m + 1024 * a + 32 * n + d) /\
  (!sf op s t d n m a. aencode (AddR sf op s t d n m a) = 184549376 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 4194304 * t + 65536 * m + 1024 * a + 32 * n + d) /\
  (!sf op s d n m opt a. aencode (AddX sf op s d n m opt a) = 186646528 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 8192 * opt + 1024 * a + 32 * n + d) /\
  (!sf op s d n m. aencode (Adc sf op s d n m) = 436207616 + 2147483648 * sf + 1073741824 * op + 536870912 * s + 65536 * m + 32 * n + d) /\
  (!sf op im n v cnd f. aencode (Ccmp sf op im n v cnd f) = 977272832 + 2147483648 * sf + 1073741824 * op + 65536 * v + 4096 * cnd + 2048 * im + 32 * n + f) /\
  (!sf op o2 d n m cnd. aencode (Csel sf op o2 d n m cnd) = 444596224 + 2147483648 * sf + 1073741824 * op + 65536 * m + 4096 * cnd + 1024 * o2 + 32 * n + d) /\
  (!sf opc d n. aencode (Dp1 sf opc d n) = 1522532352 + 2147483648 * sf + 1024 * opc + 32 * n + d) /\
  (!sf opc d n m. aencode (Dp2 sf opc d n m) = 448790528 + 2147483648 * sf + 65536 * m + 1024 * opc + 32 * n + d) /\
  (!sf op o0 d n m a. aencode (Dp3 sf op o0 d n m a) = 452984832 + 2147483648 * sf + 2097152 * op + 65536 * m + 32768 * o0 + 1024 * a + 32 * n + d) /\
  (!cnd off. aencode (Bcond cnd off) = 1409286144 + 32 * (MOD (DIV off 4) 524288) + cnd) /\
  (!off. aencode (Bl off) = 2483027968 + (MOD (DIV off 4) 67108864)) /\
  (!op n. aencode (Breg op n) = 3592355840 + 2097152 * op + 32 * n) /\
  (!sf op t off. aencode (Cbr sf op t off) = 872415232 + 2147483648 * sf + 16777216 * op + 32 * (MOD (DIV off 4) 524288) + t) /\
  (!op t b off. aencode (Tbr op t b off) = 905969664 + 2147483648 * (DIV b 32) + 16777216 * op + 524288 * (MOD b 32) + 32 * (MOD (DIV off 4) 16384) + t) /\
  (!sz kd t n am off. aencode (Ldst sz kd t n am off) = if am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31) then 956301312 + 1073741824 * sz + 4194304 * kd + 1024 * (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) + 32 * n + t else 939524096 + 1073741824 * sz + 4194304 * kd + 4096 * (MOD off 512) + 1024 * ((if am = 0 then 0 else if am = 1 then 3 else 1)) + 32 * n + t) /\
  (!sz kd t n m opt sh. aencode (Ldsr sz kd t n m opt sh) = 941623296 + 1073741824 * sz + 4194304 * kd + 65536 * m + 8192 * opt + 4096 * sh + 32 * n + t) /\
  (!sz kd t off. aencode (Ldlit sz kd t off) = 402653184 + 1073741824 * ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) + 32 * (MOD (DIV off 4) 524288) + t) /\
  (!opc l t u n am off. aencode (Ldp opc l t u n am off) = 671088640 + 1073741824 * opc + 8388608 * ((if am = 0 then 2 else if am = 1 then 3 else 1)) + 4194304 * l + 32768 * (MOD (DIV off (if opc = 2 then 8 else 4)) 128) + 1024 * u + 32 * n + t);

primrec awf:
  (!sf opc d hw v. awf (Movw sf opc d hw v) <=> sf < 2 /\ opc < 4 /\ hw < 4 /\ v < 65536 /\ d < 32 /\ (~(opc = 1)) /\ (sf = 1 \/ hw < 2) /\ (~(sf = 1 /\ opc = 2 /\ hw = 0))) /\
  (!sf op s d n v. awf (AddI sf op s d n v) <=> sf < 2 /\ op < 2 /\ s < 2 /\ ((if v < 4096 then 0 else 1)) < 2 /\ ((if v < 4096 then v else DIV v 4096)) < 4096 /\ n < 32 /\ d < 32 /\ (~(sf = 1 /\ s = 0 /\ ((if v < 4096 then 0 else 1)) = 0)) /\ ((if v < 4096 then v else DIV v 4096)) * (1 + 4095 * ((if v < 4096 then 0 else 1))) = v) /\
  (!sf opc d n nb ir is. awf (LogI sf opc d n nb ir is) <=> sf < 2 /\ opc < 4 /\ nb < 2 /\ ir < 64 /\ is < 64 /\ n < 32 /\ d < 32 /\ (sf = 1 \/ nb = 0) /\ (~(is = 63)) /\ (nb = 1 \/ ~(is = 31 \/ is = 47 \/ is = 55 \/ is = 59 \/ is = 61 \/ is = 62))) /\
  (!sf opc d n ir is. awf (Bfm sf opc d n ir is) <=> sf < 2 /\ opc < 4 /\ sf < 2 /\ ir < 64 /\ is < 64 /\ n < 32 /\ d < 32 /\ (~(opc = 3)) /\ (sf = 1 \/ ir < 32 /\ is < 32) /\ (~(sf = 1 /\ opc = 2 /\ 64 * ir + is = 575))) /\
  (!sf d n m a. awf (Extr sf d n m a) <=> sf < 2 /\ sf < 2 /\ m < 32 /\ a < 64 /\ n < 32 /\ d < 32 /\ (sf = 1 \/ a < 32)) /\
  (!op d off. awf (Pcrel op d off) <=> op < 2 /\ (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) < 4 /\ (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) < 524288 /\ d < 32 /\ (~(op = 0 /\ (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) = 0)) /\ (if op = 0 then (if (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) + 18446744073707454464) else (if 4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) < 1048576 then (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 else (4 * (DIV (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4) + (MOD (if op = 0 then MOD off 2097152 else MOD (DIV off 4096) 2097152) 4)) * 4096 + 18446744065119617024)) = off) /\
  (!sf opc ng t d n m a. awf (LogR sf opc ng t d n m a) <=> sf < 2 /\ opc < 4 /\ t < 4 /\ ng < 2 /\ m < 32 /\ a < 64 /\ n < 32 /\ d < 32 /\ (sf = 1 \/ a < 32) /\ (~(sf = 1 /\ t = 0 /\ ng = 0 /\ a = 0 /\ ~(opc = 3)))) /\
  (!sf op s t d n m a. awf (AddR sf op s t d n m a) <=> sf < 2 /\ op < 2 /\ s < 2 /\ t < 4 /\ m < 32 /\ a < 64 /\ n < 32 /\ d < 32 /\ (~(t = 3)) /\ (sf = 1 \/ a < 32) /\ (~(sf = 1 /\ t = 0 /\ a = 0 /\ s = 0)) /\ (~(sf = 1 /\ t = 0 /\ a = 0 /\ op = 1 /\ s = 1 /\ d = 31))) /\
  (!sf op s d n m opt a. awf (AddX sf op s d n m opt a) <=> sf < 2 /\ op < 2 /\ s < 2 /\ m < 32 /\ opt < 8 /\ a < 8 /\ n < 32 /\ d < 32 /\ (a <= 4)) /\
  (!sf op s d n m. awf (Adc sf op s d n m) <=> sf < 2 /\ op < 2 /\ s < 2 /\ m < 32 /\ n < 32 /\ d < 32) /\
  (!sf op im n v cnd f. awf (Ccmp sf op im n v cnd f) <=> sf < 2 /\ op < 2 /\ v < 32 /\ cnd < 16 /\ im < 2 /\ n < 32 /\ f < 16) /\
  (!sf op o2 d n m cnd. awf (Csel sf op o2 d n m cnd) <=> sf < 2 /\ op < 2 /\ m < 32 /\ cnd < 16 /\ o2 < 2 /\ n < 32 /\ d < 32 /\ (~(sf = 1 /\ op = 0 /\ o2 = 1 /\ n + 128 * cnd + 2048 * m = 63647)) /\ (~(sf = 1 /\ op = 0 /\ o2 = 1 /\ n + 128 * cnd + 2048 * m = 63775))) /\
  (!sf opc d n. awf (Dp1 sf opc d n) <=> sf < 2 /\ opc < 64 /\ n < 32 /\ d < 32 /\ (opc <= 5) /\ (sf = 1 \/ ~(opc = 3))) /\
  (!sf opc d n m. awf (Dp2 sf opc d n m) <=> sf < 2 /\ m < 32 /\ opc < 64 /\ n < 32 /\ d < 32 /\ (opc = 2 \/ opc = 3 \/ 8 <= opc /\ opc <= 11) /\ (~(sf = 1 /\ opc = 2))) /\
  (!sf op o0 d n m a. awf (Dp3 sf op o0 d n m a) <=> sf < 2 /\ op < 8 /\ m < 32 /\ o0 < 2 /\ a < 32 /\ n < 32 /\ d < 32 /\ (op = 0 \/ sf = 1 /\ (op = 1 \/ op = 5 \/ (op = 2 \/ op = 6) /\ o0 = 0 /\ a = 31)) /\ (~(sf = 1 /\ op = 0 /\ o0 = 0 /\ a = 31))) /\
  (!cnd off. awf (Bcond cnd off) <=> (MOD (DIV off 4) 524288) < 524288 /\ cnd < 16 /\ (cnd = 0 \/ cnd = 4 \/ cnd = 5 \/ cnd = 6 \/ cnd = 7 \/ cnd = 8 \/ cnd = 9 \/ cnd = 10 \/ cnd = 11 \/ cnd = 12 \/ cnd = 13 \/ cnd = 14 \/ cnd = 15) /\ sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off) /\
  (!off. awf (Bl off) <=> (MOD (DIV off 4) 67108864) < 67108864 /\ sext 33554432 18446744073441116160 (MOD (DIV off 4) 67108864) = off) /\
  (!op n. awf (Breg op n) <=> op < 4 /\ n < 32 /\ (op = 0 \/ op = 2 /\ ~(n = 30))) /\
  (!sf op t off. awf (Cbr sf op t off) <=> sf < 2 /\ op < 2 /\ (MOD (DIV off 4) 524288) < 524288 /\ t < 32 /\ (~(sf = 1 /\ op = 0)) /\ sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off) /\
  (!op t b off. awf (Tbr op t b off) <=> (DIV b 32) < 2 /\ op < 2 /\ (MOD b 32) < 32 /\ (MOD (DIV off 4) 16384) < 16384 /\ t < 32 /\ 32 * (DIV b 32) + (MOD b 32) = b /\ sext 8192 18446744073709486080 (MOD (DIV off 4) 16384) = off) /\
  (!sz kd t n am off. awf (Ldst sz kd t n am off) <=> if am = 0 /\ MOD off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = 0 /\ DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) < 4096 /\ ~(sz = 3 /\ kd <= 1 /\ n = 31) then sz < 4 /\ kd < 4 /\ (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) < 4096 /\ n < 32 /\ t < 32 /\ (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) /\ (~(sz = 3 /\ kd <= 1 /\ n = 31)) /\ 0 = am /\ (DIV off (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8)) * (if sz = 0 then 1 else if sz = 1 then 2 else if sz = 2 then 4 else 8) = off else sz < 4 /\ kd < 4 /\ (MOD off 512) < 512 /\ ((if am = 0 then 0 else if am = 1 then 3 else 1)) < 4 /\ n < 32 /\ t < 32 /\ (~(((if am = 0 then 0 else if am = 1 then 3 else 1)) = 2)) /\ (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) /\ (((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 \/ ~(n = t) \/ n = 31) /\ (if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 0 then 0 else if ((if am = 0 then 0 else if am = 1 then 3 else 1)) = 1 then 2 else 1) = am /\ (if (MOD off 512) < 256 then (MOD off 512) else (MOD off 512) + 18446744073709551104) = off) /\
  (!sz kd t n m opt sh. awf (Ldsr sz kd t n m opt sh) <=> sz < 4 /\ kd < 4 /\ m < 32 /\ opt < 8 /\ sh < 2 /\ n < 32 /\ t < 32 /\ (opt = 2 \/ opt = 3 \/ opt = 6 \/ opt = 7) /\ (kd <= 1 \/ kd = 2 /\ sz <= 2 \/ kd = 3 /\ sz <= 1) /\ (~(sz = 0 /\ kd <= 1 /\ opt = 3 /\ sh = 0)) /\ (~(sz = 3 /\ kd <= 1 /\ opt = 3 /\ sh = 1))) /\
  (!sz kd t off. awf (Ldlit sz kd t off) <=> ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) < 4 /\ (MOD (DIV off 4) 524288) < 524288 /\ t < 32 /\ (((if kd = 2 then 2 else if sz = 3 then 1 else 0)) <= 2) /\ (if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 1 then 3 else 2) = sz /\ (if ((if kd = 2 then 2 else if sz = 3 then 1 else 0)) = 2 then 2 else 1) = kd /\ sext 262144 18446744073707454464 (MOD (DIV off 4) 524288) = off) /\
  (!opc l t u n am off. awf (Ldp opc l t u n am off) <=> opc < 4 /\ ((if am = 0 then 2 else if am = 1 then 3 else 1)) < 8 /\ l < 2 /\ (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 128 /\ u < 32 /\ n < 32 /\ t < 32 /\ (1 <= ((if am = 0 then 2 else if am = 1 then 3 else 1)) /\ ((if am = 0 then 2 else if am = 1 then 3 else 1)) <= 3) /\ (opc = 0 \/ opc = 2 \/ opc = 1 /\ l = 1) /\ (~(l = 1 /\ t = u)) /\ (((if am = 0 then 2 else if am = 1 then 3 else 1)) = 2 \/ ~(t = n) /\ ~(u = n) \/ n = 31) /\ (if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 2 then 0 else if ((if am = 0 then 2 else if am = 1 then 3 else 1)) = 3 then 1 else 2) = am /\ (if opc = 2 then (if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 8 + 18446744073709550592) else if (MOD (DIV off (if opc = 2 then 8 else 4)) 128) < 64 then (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 else (MOD (DIV off (if opc = 2 then 8 else 4)) 128) * 4 + 18446744073709551104) = off);

primrec wencode:
  (!u o e d n m. wencode (Wthree u o e d n m) = 1310721024 + 536870912 * u + 4194304 * e + 65536 * m + 2048 * o + 32 * n + d) /\
  (!u e d n m. wencode (Wlogic u e d n m) = 1310727168 + 536870912 * u + 4194304 * e + 65536 * m + 32 * n + d) /\
  (!q u o e d n m. wencode (Wlong q u o e d n m) = 236978176 + 1073741824 * q + 536870912 * u + 4194304 * e + 65536 * m + 4096 * o + 32 * n + d) /\
  (!u o l g d n m. wencode (Wpart u o l g d n m) = 1333788672 + 536870912 * u + 2097152 * l + 65536 * m + 4096 * o + 2048 * g + 32 * n + d) /\
  (!q u o l g d n m. wencode (Wpartl q u o l g d n m) = 260046848 + 1073741824 * q + 536870912 * u + 2097152 * l + 65536 * m + 4096 * o + 2048 * g + 32 * n + d) /\
  (!d n. wencode (Wnot d n) = 1847613440 + 32 * n + d) /\
  (!d n. wencode (Wcnt d n) = 1310742528 + 32 * n + d) /\
  (!u o e d n. wencode (Wrev u o e d n) = 1310722048 + 536870912 * u + 4194304 * e + 4096 * o + 32 * n + d) /\
  (!u e d n. wencode (Wsign u e d n) = 1310767104 + 536870912 * u + 4194304 * e + 32 * n + d) /\
  (!u o e d n. wencode (Wpairs u o e d n) = 1310730240 + 536870912 * u + 4194304 * e + 16384 * o + 32 * n + d) /\
  (!q e d n. wencode (Wcut q e d n) = 237053952 + 1073741824 * q + 4194304 * e + 32 * n + d) /\
  (!u e d n. wencode (Wsum u e d n) = 1311782912 + 536870912 * u + 4194304 * e + 32 * n + d) /\
  (!e d n. wencode (Wadds e d n) = 1311881216 + 4194304 * e + 32 * n + d) /\
  (!u o e d n. wencode (Wmost u o e d n) = 1311811584 + 536870912 * u + 4194304 * e + 65536 * o + 32 * n + d) /\
  (!o e d n m. wencode (Wmix o e d n m) = 1308624896 + 4194304 * e + 65536 * m + 4096 * o + 32 * n + d) /\
  (!k d n m. wencode (Wtable k d n m) = 1308622848 + 8192 * k + 65536 * m + 32 * n + d) /\
  (!u o v d n. wencode (Wshift u o v d n) = 1325401088 + 536870912 * u + 65536 * v + 2048 * o + 32 * n + d) /\
  (!q o v d n. wencode (Wtake q o v d n) = 251692032 + 1073741824 * q + 65536 * v + 2048 * o + 32 * n + d) /\
  (!q u v d n. wencode (Wgrow q u v d n) = 251700224 + 1073741824 * q + 536870912 * u + 65536 * v + 32 * n + d) /\
  (!v d n. wencode (Wcopy v d n) = 1308623872 + 65536 * v + 32 * n + d) /\
  (!v d n. wencode (Wdup v d n) = 1308625920 + 65536 * v + 32 * n + d) /\
  (!v d n. wencode (Wput v d n) = 1308630016 + 65536 * v + 32 * n + d) /\
  (!q v d n. wencode (Wget q v d n) = 234896384 + 1073741824 * q + 65536 * v + 32 * n + d) /\
  (!d n. wencode (Wfmovw d n) = 505806848 + 32 * n + d) /\
  (!o d n m. wencode (Wtwo o d n m) = 509609984 + 65536 * m + 4096 * o + 32 * n + d) /\
  (!o d n. wencode (Wone o d n) = 509624320 + 32768 * o + 32 * n + d) /\
  (!l o d n m a. wencode (Wfuse l o d n m a) = 524288000 + 2097152 * l + 65536 * m + 32768 * o + 1024 * a + 32 * n + d) /\
  (!n m. wencode (Wtest n m) = 509616128 + 65536 * m + 32 * n) /\
  (!u d n. wencode (Wreal u d n) = 2657222656 + 65536 * u + 32 * n + d) /\
  (!u d n. wencode (Wwhole u d n) = 2658664448 + 65536 * u + 32 * n + d) /\
  (!l t n i. wencode (Wq l t n i) = 1031798784 + 4194304 * l + 1024 * i + 32 * n + t) /\
  (!s l t n i. wencode (Ws s l t n i) = 1023410176 + 1073741824 * s + 4194304 * l + 1024 * i + 32 * n + t) /\
  (!l t n i. wencode (Wqnear l t n i) = 1015021568 + 4194304 * l + 4096 * i + 32 * n + t) /\
  (!s l t n i. wencode (Wsnear s l t n i) = 1006632960 + 1073741824 * s + 4194304 * l + 4096 * i + 32 * n + t) /\
  (!l t n m o. wencode (Wqfar l t n m o) = 1017145344 + 4194304 * l + 65536 * m + 4096 * o + 32 * n + t) /\
  (!s l t n m o. wencode (Wsfar s l t n m o) = 1008756736 + 1073741824 * s + 4194304 * l + 65536 * m + 4096 * o + 32 * n + t) /\
  (!s l t u n i. wencode (Wtwin s l t u n i) = 754974720 + 1073741824 * s + 4194304 * l + 32768 * i + 1024 * u + 32 * n + t) /\
  (!l o e t n. wencode (Wmany l o e t n) = 1275068416 + 4194304 * l + 4096 * o + 1024 * e + 32 * n + t) /\
  (!q o c v d. wencode (Wconst q o c v d) = 251659264 + 1073741824 * q + 536870912 * o + 65536 * DIV v 32 + 4096 * c + 32 * MOD v 32 + d) /\
  (!g u o e d n m. wencode (Wlow g u o e d n m) =
    (if g = 0 then 236979200 + 536870912 * u + 4194304 * e + 65536 * m + 2048 * o
     else if g = 1 then 236985344 + 536870912 * u + 4194304 * e + 65536 * m
     else if g = 2 then 773871616
     else if g = 3 then 237000704
     else if g = 4 then 236980224 + 536870912 * u + 4194304 * e + 4096 * o
     else if g = 5 then 237025280 + 536870912 * u + 4194304 * e
     else 251659264 + 536870912 * u + 65536 * e + 2048 * o) + 32 * n + d) /\
  (!d n. wencode (Whalves d n) = 1592899584 + 32 * n + d) /\
  (!k l a t n i. wencode (Wmove k l a t n i) = 1006633984 + (if k = 4 then 8388608 else 1073741824 * k) + 4194304 * l + 4096 * i + 2048 * a + 32 * n + t) /\
  (!q m t n. wencode (Wstlane q m t n) = 226526208 + 1073741824 * q + 65536 * m + 32 * n + t) /\
  (!s l a t u n i. wencode (Wtwins s l a t u n i) = 746586112 + 1073741824 * s + 16777216 * a + 4194304 * l + 32768 * i + 1024 * u + 32 * n + t) /\
  (!q a l m o e t n. wencode (Wmore q a l m o e t n) = 201326592 + 1073741824 * q + 8388608 * a + 4194304 * l + 65536 * m + 4096 * o + 1024 * e + 32 * n + t) /\
  (!q u o e d n m. wencode (Wnarrow q u o e d n m) = 236978176 + 1073741824 * q + 536870912 * u + 4194304 * e + 65536 * m + 4096 * o + 32 * n + d) /\
  (!e d n m. wencode (Waddp e d n m) = 1310768128 + 4194304 * e + 65536 * m + 32 * n + d) /\
  (!k v d. wencode (Worr k v d) = 1325401088 + 65536 * DIV v 32 + 4096 * k + 32 * MOD v 32 + d) /\
  (!e d n m. wencode (Wushl e d n m) = 1847608320 + 4194304 * e + 65536 * m + 32 * n + d);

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
  (!d n m. encode (Eor d n m) = 3388997632 + 65536 * m + 32 * n + d) /\
  (!d i. encode (Spadd d i) = 2432697312 + 1024 * i + d) /\
  (!t n m. encode (Ldrq t n m) = 4167071744 + 65536 * m + 32 * n + t) /\
  (!t n m. encode (Strq t n m) = 4162877440 + 65536 * m + 32 * n + t) /\
  (!off. encode (Bhs off) = 1409286146 + 32 * MOD (DIV off 4) 524288) /\
  (!x. encode (Ext x) = aencode x) /\
  (!x. encode (Wide x) = wencode x);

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

theorem load_word: !a b c d rest i code. understood (word a b c d) = i ==>
  (!mem p. aligned p /\ loaded rest mem p ==> installed code (fetch mem) p) ==>
  !mem p. aligned p /\ loaded (Byte a (Byte b (Byte c (Byte d rest)))) mem p ==>
    installed (Cons i code) (fetch mem) p
proof
  intro
  have dec "understood (word a b c d) = i" { assumption }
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

primrec memory: (!r z c p h nf vf. memory (Mach r z c p h nf vf) = h);

primrec dstep:
  (!r z c p h R W nf vf. dstep (Mach r z c p h nf vf) R W = go (fetch h p) R W r z c p h nf vf);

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

theorem vgo_memory: !v R r z c p h q nf vf. memory (vgo v R r z c p h nf vf) q = h q
proof
  apply vinstr_induct
  { intro; unfold [vgo_def]
    cases "!i. i < x0 ==> (R:num -> bool) (WADD (WADD (r x2) (r x3)) i)" >> simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; cases "(r:num -> num) 32 = 0" >> simp }
  { intro; cases "(r:num -> num) 32 = 0" >> simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
qed

theorem store_w: !k h a v (W:num -> bool) q. (!j. j < k ==> W (a + j)) ==> ~W q ==> store k h a v q = h q
proof
  intro; apply store_outside
  cases "q < a"
  { left; assumption }
  { right; cases "a + k <= q"
    { assumption }
    { have le "a <= q" { arith }
      note d diff_spec "q" "a"
      have e "a + DIFF q a = q" { arith }
      have yes "(W:num -> bool) (a + DIFF q a)" { apply h1; arith }
      unfold_at yes [e]; absurd } }
qed

theorem memory_cond: !b x y q. memory (if b then x else y) q = if b then memory x q else memory y q
proof intro; cases "b:bool" >> simp qed

theorem aadd_memory: !sf op s sp d x y ci r z c p h q nf vf. memory (aadd sf op s sp d x y ci r z c p h nf vf) q = h q
proof intro; unfold [aadd_def]; simp [memory_cond] qed

theorem alogic_memory: !sf opc sp d x y r z c p h q nf vf. memory (alogic sf opc sp d x y r z c p h nf vf) q = h q
proof intro; unfold [alogic_def]; simp [memory_cond] qed

theorem amem_memory: !k kd t n a r s R W z c p h q nf vf. ~W q ==> memory (amem k kd t n a r s R W z c p h nf vf) q = h q
proof
  intro; unfold [amem_def]
  cases "kd = 0"
  { cases "aok W r n a k"
    { have w "!j. j < k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      note s store_w "k" "h" "a" "aget 1 r t" "W" "q"
      simp }
    { simp } }
  { cases "aok R r n a k" >> simp }
qed

theorem apair_memory: !k kd l t u n a r s R W z c p h q nf vf. ~W q ==> memory (apair k kd l t u n a r s R W z c p h nf vf) q = h q
proof
  intro; unfold [apair_def]
  cases "l = 0"
  { cases "aok W r n a (2 * k)"
    { have w "!j. j < 2 * k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have w1 "!j. j < k ==> (W:num -> bool) (a + j)" { intro; apply w; arith }
      have w2 "!j. j < k ==> (W:num -> bool) (a + k + j)"
        { intro; have e "a + k + j = a + (k + j)" { arith }; rewrite [e]; apply w; arith }
      note s1 store_w "k" "store k h a (aget 1 r t)" "a + k" "aget 1 r u" "W" "q"
      note s2 store_w "k" "h" "a" "aget 1 r t" "W" "q"
      simp }
    { simp } }
  { cases "aok R r n a (2 * k)" >> simp }
qed

theorem ago_memory: !x R W r z c p h q nf vf. ~W q ==> memory (ago x R W r z c p h nf vf) q = h q
proof
  apply ainstr_induct
  { intro; simp }
  { intro; simp [aadd_memory] }
  { intro; simp [alogic_memory] }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp [alogic_memory] }
  { intro; simp [aadd_memory] }
  { intro; simp [aadd_memory] }
  { intro; simp [aadd_memory] }
  { intro; simp [memory_cond] }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; simp }
  { intro; rewrite [ago_def]; apply amem_memory; assumption }
  { intro; rewrite [ago_def]; apply amem_memory; assumption }
  { intro; rewrite [ago_def]; apply amem_memory; assumption }
  { intro; rewrite [ago_def]; apply apair_memory; assumption }
qed

theorem wmem_memory: !l k t n a R W r z c p h q nf vf. ~W q ==> memory (wmem l k t n a R W r z c p h nf vf) q = h q
proof
  intro; unfold [wmem_def]; cases "l = 1"
  { simp; unfold [wload_def]; cases "aok R r n a k" >> simp }
  { simp; unfold [wstore_def]; cases "aok W r n a k"
    { have w "!j. j < k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      note s store_w "k" "h" "a" "wlane k (lanes r t) 0" "W" "q"
      simp }
    { simp } }
qed

theorem wpair_memory: !l k t u n a R W r z c p h q nf vf. ~W q ==> memory (wpair l k t u n a R W r z c p h nf vf) q = h q
proof
  intro; unfold [wpair_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)" >> simp }
  { simp; cases "aok W r n a (2 * k)"
    { have w "!j. j < 2 * k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have w1 "!j. j < k ==> (W:num -> bool) (a + j)" { intro; apply w; arith }
      have w2 "!j. j < k ==> (W:num -> bool) (a + k + j)"
        { intro; have e "a + k + j = a + (k + j)" { arith }; rewrite [e]; apply w; arith }
      note s1 store_w "k" "store k h a (wlane k (lanes r t) 0)" "a + k" "wlane k (lanes r u) 0" "W" "q"
      note s2 store_w "k" "h" "a" "wlane k (lanes r t) 0" "W" "q"
      simp }
    { simp } }
qed

theorem wmoved_memory: !l k t lane n a v R W r z c p h q nf vf. ~W q ==> memory (wmoved l k t lane n a v R W r z c p h nf vf) q = h q
proof
  intro; unfold [wmoved_def]; cases "l = 1"
  { simp; cases "aok R r n a k" >> simp }
  { simp; cases "aok W r n a k"
    { have w "!j. j < k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      note s store_w "k" "h" "a" "wlane k (lanes r t) lane" "W" "q"
      simp }
    { simp } }
qed

theorem wmore_memory: !l b g k y t n a v R W r z c p h q nf vf. ~W q ==> memory (wmore l b g k y t n a v R W r z c p h nf vf) q = h q
proof
  intro; unfold [wmore_def]; cases "l = 1"
  { simp; cases "aok R r n a (y * g)" >> simp }
  { simp; cases "aok W r n a (y * g)"
    { have w "!j. j < y * g ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      note s store_w "y * g" "h" "a" "load (y * g) (wgather b g k y t r) 0" "W" "q"
      simp }
    { simp } }
qed

theorem wpaired_memory: !l k t u n a v R W r z c p h q nf vf. ~W q ==> memory (wpaired l k t u n a v R W r z c p h nf vf) q = h q
proof
  intro; unfold [wpaired_def]; cases "l = 1"
  { simp; cases "aok R r n a (2 * k)" >> simp }
  { simp; cases "aok W r n a (2 * k)"
    { have w "!j. j < 2 * k ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      have w1 "!j. j < k ==> (W:num -> bool) (a + j)" { intro; apply w; arith }
      have w2 "!j. j < k ==> (W:num -> bool) (a + k + j)"
        { intro; have e "a + k + j = a + (k + j)" { arith }; rewrite [e]; apply w; arith }
      note s1 store_w "k" "store k h a (wlane k (lanes r t) 0)" "a + k" "wlane k (lanes r u) 0" "W" "q"
      note s2 store_w "k" "h" "a" "wlane k (lanes r t) 0" "W" "q"
      simp }
    { simp } }
qed

theorem wmany_memory: !l g k t n a R W r z c p h q nf vf. ~W q ==> memory (wmany l g k t n a R W r z c p h nf vf) q = h q
proof
  intro; unfold [wmany_def]; cases "l = 1"
  { simp; cases "aok R r n a (16 * g)" >> simp }
  { simp; cases "aok W r n a (16 * g)"
    { have w "!j. j < 16 * g ==> (W:num -> bool) (a + j)" { unfold_at h3 [aok_def]; assumption }
      note s store_w "16 * g" "h" "a" "load (16 * g) (wblend g k t r) 0" "W" "q"
      simp }
    { simp } }
qed

theorem wgo_memory: !x R W r z c p h q nf vf. ~W q ==> memory (wgo x R W r z c p h nf vf) q = h q
proof
  apply winstr_induct
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; cases "(r:num -> num) 32 = 0" >> simp [wset_def, memory_def] }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmem_memory; assumption }
  { intro; rewrite [wgo_def]; apply wpair_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmany_memory; assumption }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def]; apply wmoved_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmoved_memory; assumption }
  { intro; rewrite [wgo_def]; apply wpaired_memory; assumption }
  { intro; rewrite [wgo_def]; apply wmore_memory; assumption }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
  { intro; rewrite [wgo_def, wset_def, memory_def] }
qed

theorem go_memory: !i R W r z c p h q nf vf. ~W q ==> memory (go i R W r z c p h nf vf) q = h q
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
  { intro; simp }
  { intro; unfold [go_def]
    cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (R:num -> bool) (r x1 + 8 * r x2 + j))" >> simp }
  { intro; unfold [go_def]
    cases "r x1 + 8 * r x2 + 8 < WORD /\ (!j. j < 8 ==> (W:num -> bool) (r x1 + 8 * r x2 + j))"
    { have out "q < r x1 + 8 * r x2 \/ r x1 + 8 * r x2 + 8 <= q"
        { cases "q < r x1 + 8 * r x2"
          { left; assumption }
          { right; cases "r x1 + 8 * r x2 + 8 <= q"
            { assumption }
            { have le "r x1 + 8 * r x2 <= q" { arith }
              note d diff_spec "q" "r x1 + 8 * r x2"
              have e "r x1 + 8 * r x2 + DIFF q (r x1 + 8 * r x2) = q" { arith }
              have yes "(W:num -> bool) (r x1 + 8 * r x2 + DIFF q (r x1 + 8 * r x2))" { apply h3; arith }
              unfold_at yes [e]; absurd } } }
      note s store_outside "8" "h" "r x1 + 8 * r x2" "r x0" "q"
      simp }
    { simp } }
  { intro; simp }  { intro; rewrite [go_def]; apply ago_memory; assumption }
  { intro; rewrite [go_def]; apply wgo_memory; assumption }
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
          note a go_memory "f x3" "R" "W" "x0" "x1" "x2" "x3" "x4" "q" "x5" "x6"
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
