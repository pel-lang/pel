define frame_regs = (Spill 19 (Spill 20 (Spill 21 (Spill 22 (Spill 23 (Spill 24 (Spill 25 (Spill 26 (Spill 27 (Spill 28 (Spill 29 (Spill 30 Kept))))))))))));

define pfunc c v =
  Cons (Subsp 96) (scode frame_regs 0 (Cons (Adr 29 (64 + size (pcomp c)))
    (app (pcomp c) (Cons (Mov 0 v) (lcode frame_regs 0 (Cons (Addsp 96) (Cons Ret Nil)))))));

theorem size_scode: !m i rest. size (scode m i rest) = clen m + size rest
proof
  apply spills_induct
  { intro; simp [scode_def, clen_def] }
  { intro; rewrite [scode_def, clen_def, size_def, h1]; arith }
qed

theorem size_lcode: !m i rest. size (lcode m i rest) = clen m + size rest
proof
  apply spills_induct
  { intro; simp [lcode_def, clen_def] }
  { intro; rewrite [lcode_def, clen_def, size_def, h1]; arith }
qed

theorem frame_lens: clen frame_regs = 48 /\ slen frame_regs = 96 /\ ~has frame_regs 31
proof simp [frame_regs_def, clen_def, slen_def, has_def] qed

theorem frame_has: !y. 19 <= y /\ y < 30 ==> has frame_regs y
proof
  intro
  { cases "y < 20"
    { have e "y = 19" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 21"
    { have e "y = 20" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 22"
    { have e "y = 21" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 23"
    { have e "y = 22" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 24"
    { have e "y = 23" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 25"
    { have e "y = 24" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 26"
    { have e "y = 25" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 27"
    { have e "y = 26" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 28"
    { have e "y = 27" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 29"
    { have e "y = 28" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { cases "y < 30"
    { have e "y = 29" { arith }; rewrite [e]; simp [frame_regs_def, has_def] }
    { arith } } } } } } } } } } } }
qed

theorem frame_link: has frame_regs 30
proof simp [frame_regs_def, has_def] qed

theorem wsub_small: !a b s. a = s + b ==> a < WORD ==> WSUB a b = s
proof
  intro; unfold [WSUB_def]
  have le "b <= WORD" { arith [arith_zero_le] }
  note d diff_spec "WORD" "b"
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "s" { arith } { arith }
qed

theorem align_down: !s. MOD (s + 96) 16 = 0 ==> MOD s 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "s + 96" "16"
  have six "6 <= DIV (s + 96) 16" { arith }
  note e diff_spec "DIV (s + 96) 16" "6"
  apply arith_mod "s" "16" "DIFF (DIV (s + 96) 16) 6" "0" { arith } { simp }
qed

theorem stub_meets: !f q off t n M Z. f q = Branch off /\ WADD q off = t /\ meets f t n M Z ==>
  meets f q n M Z
proof
  intro
  have i1 "f q = Branch off" { assumption }
  have w "WADD q off = t" { assumption }
  have mt "meets f t n M Z" { assumption }
  unfold_at mt [meets_def]
  unfold [meets_def]; intro
  obtain "?k z1 c1 h1. reaches f R W (Mach r z c t h) (Mach k z1 c1 (r 30) h1) /\ Q (k 0) h1 /\ abi k r /\ (!p. ~(r 31 <= p + n /\ p < r 31) /\ ~(M:(num -> num) -> num -> bool) r p ==> h1 p = h p)"
    { apply h4 >> assumption }
  exists "k" "z1" "c1" "h1"; conjs
  { apply reaches_rule2; rewrite [step_def, i1, go_def, w]; assumption }
  { assumption }
  { assumption }
  { assumption }
qed

define after E (r:num -> num) (Q:num -> (num -> num) -> bool) v d = !h1. matches E (lens r) d r h1 ==> Q v h1;
