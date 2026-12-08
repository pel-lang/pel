define c_enter (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST C;
define c_leave (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST (SND C);
define c_args (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST (SND (SND C));
define c_result (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST (SND (SND (SND C)));
define c_mem (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST (SND (SND (SND (SND C))));
define c_room (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = FST (SND (SND (SND (SND (SND C)))));
define c_own (C:('s -> num -> bool) # ('s -> 's -> bool) # ('s -> num -> num) # ('s -> num) # ('s -> num -> num) # ((num -> bool) -> (num -> bool) -> 's -> num -> bool) # ('s -> num -> num -> bool)) = SND (SND (SND (SND (SND (SND C)))));

define conv (enter:'s -> num -> bool) (leave:'s -> 's -> bool) (args:'s -> num -> num) (result:'s -> num) (mem:'s -> num -> num) (room:(num -> bool) -> (num -> bool) -> 's -> num -> bool) (own:'s -> num -> num -> bool) =
  (enter, leave, args, result, mem, room, own);

theorem conv_parts [simp]: !enter leave args result mem room (own:'s -> num -> num -> bool).
  c_enter (conv enter leave args result mem room own) = enter /\
  c_leave (conv enter leave args result mem room own) = leave /\
  c_args (conv enter leave args result mem room own) = args /\
  c_result (conv enter leave args result mem room own) = result /\
  c_mem (conv enter leave args result mem room own) = mem /\
  c_room (conv enter leave args result mem room own) = room /\
  c_own (conv enter leave args result mem room own) = own
proof
  intro; unfold [conv_def, c_enter_def, c_leave_def, c_args_def, c_result_def, c_mem_def, c_room_def, c_own_def]; simp
qed

define arm_conv (A:num -> num) d (K:num -> bool) = conv
  (\s q. mpc s = q /\ fine (regs s) (memory s))
  (\s u. mpc u = regs s 30 /\ (!y. K y ==> regs u y = regs s y))
  (\s i. regs s (A i))
  (\u. regs u d)
  memory
  (\R W s n. stack R W (regs s) n)
  (\s n p. regs s 31 <= p + n /\ p < regs s 31);

theorem arm_conv_parts [simp]: !A d K.
  c_enter (arm_conv A d K) = (\s q. mpc s = q /\ fine (regs s) (memory s)) /\
  c_leave (arm_conv A d K) = (\s u. mpc u = regs s 30 /\ (!y. K y ==> regs u y = regs s y)) /\
  c_args (arm_conv A d K) = (\s i. regs s (A i)) /\
  c_result (arm_conv A d K) = (\u. regs u d) /\
  c_mem (arm_conv A d K) = memory /\
  c_room (arm_conv A d K) = (\R W s n. stack R W (regs s) n) /\
  c_own (arm_conv A d K) = (\s n p. regs s 31 <= p + n /\ p < regs s 31)
proof
  intro; unfold [arm_conv_def]; simp
qed

define arm_std = arm_conv (\i. i) 0 (\y. 16 <= y /\ y < 64 \/ 192 <= y);

theorem arm_std_parts [simp]:
  c_enter arm_std = (\s q. mpc s = q /\ fine (regs s) (memory s)) /\
  c_leave arm_std = (\s u. mpc u = regs s 30 /\ abi (regs u) (regs s)) /\
  c_args arm_std = regs /\
  c_result arm_std = (\u. regs u 0) /\
  c_mem arm_std = memory /\
  c_room arm_std = (\R W s n. stack R W (regs s) n) /\
  c_own arm_std = (\s n p. regs s 31 <= p + n /\ p < regs s 31)
proof
  unfold [arm_std_def, arm_conv_parts]; conjs
  { simp }
  { ext; ext; unfold [abi_def]; simp }
  { ext; ext; simp }
  { simp } { simp } { simp } { simp }
qed

primrec setpc: (!r z c p h p1 nf vf. setpc (Mach r z c p h nf vf) p1 = Mach r z c p1 h nf vf);

define pcmove (C:(mach -> num -> bool) # (mach -> mach -> bool) # (mach -> num -> num) # (mach -> num) # (mach -> num -> num) # ((num -> bool) -> (num -> bool) -> mach -> num -> bool) # (mach -> num -> num -> bool)) =
  (!s q. c_enter C s q ==> mpc s = q) /\ !s q p. c_enter C s q /\ p < WORD ==> c_enter C (setpc s p) p /\ c_args C (setpc s p) = c_args C s /\
    c_mem C (setpc s p) = c_mem C s /\ c_own C (setpc s p) = c_own C s /\
    (!R W n. c_room C R W (setpc s p) n <=> c_room C R W s n) /\ (!u. c_leave C (setpc s p) u <=> c_leave C s u);

theorem arm_conv_moves: !A d K. pcmove (arm_conv A d K)
proof
  intro; unfold [pcmove_def, arm_conv_parts]; split { intro; assumption }; intro
  use mach_cases "s"
  have f "fine (regs s) (memory s)" { assumption }
  unfold_at f [h4, regs_def, memory_def]
  rewrite [h4, setpc_def, mpc_def, regs_def, memory_def]
  conjs >> { simp | assumption }
qed

theorem arm_std_moves: pcmove arm_std
proof unfold [arm_std_def]; apply arm_conv_moves qed
