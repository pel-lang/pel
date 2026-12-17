  if DIV w 524288 = 2528 /\ MOD (DIV w 1024) 64 = 57 then Vimm8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 8) else
  if DIV w 2097152 = 625 /\ MOD (DIV w 1024) 64 = 33 then Vadd8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 881 /\ MOD (DIV w 1024) 64 = 15 then Vge8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32) else
  if DIV w 2097152 = 2017 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vstore 8 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32))) else
  if DIV w 2097152 = 485 /\ MOD (DIV w 1024) 64 = 26 then reg (MOD (DIV w 32) 32) (reg (MOD (DIV w 65536) 32) (Vstore 16 (MOD w 32) (MOD (DIV w 32) 32) (MOD (DIV w 65536) 32))) else
  if DIV w 1024 = 1278019 then reg (MOD (DIV w 32) 32) (Vdup8 (MOD w 32) (MOD (DIV w 32) 32)) else
