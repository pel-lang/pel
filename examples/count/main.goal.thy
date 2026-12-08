-- The theorem the build states for main: pel_main_pro.
-- Write its proof in main.proof: the text between `proof` and `qed`, without them.
-- The code goes in main.code: Cons (I1) (Cons ... Nil). Lemmas (theorems only) may go in a third file.
-- In the header: = "main.code" by "main.proof";  or  = "main.code" by "main.proof" with "main.lemmas";
-- Code size: SIZE is 4 times the number of instructions; the build puts the number there.
-- Parameters:
--   input: address in r 0, length in r 1; the value is s_input
--   out: address in r 2, length in r 3; the value is s_out
--   state: address in r 4, length in r 5; the value is s_state
-- Hypotheses, in order:
--   1. installed pel_main_code f q
--   2. q + SIZE < WORD
--   3. (!y. r y < WORD)
--   4. (!p. h p < 256)
--   5. r 0 + r 1 < WORD
--   6. (!i. i < r 1 ==> R (r 0 + i) /\ h (r 0 + i) = sq_at s_input i)
--   7. r 2 + r 3 < WORD
--   8. (!i. i < r 3 ==> R (r 2 + i) /\ h (r 2 + i) = sq_at s_out i)
--   9. (!i. i < r 3 ==> W (r 2 + i))
--   10. r 4 + r 5 < WORD
--   11. (!i. i < r 5 ==> R (r 4 + i) /\ h (r 4 + i) = sq_at s_state i)
--   12. (!i. i < r 5 ==> W (r 4 + i))
--   13. sq_len s_input = r 1
--   14. sq_len s_out = r 3
--   15. sq_len s_state = r 5
--   16. (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j))
--   17. (!i j. i < r 3 ==> j < r 5 ==> ~(r 2 + i = r 4 + j))
--   18. (!i j. i < r 5 ==> j < r 1 ==> ~(r 4 + i = r 0 + j))
--   19. pel_main_requires s_input s_out s_state
-- The contract, from build/main_face.thy:
--   define pel_main_requires (s_input:seq) (s_out:seq) (s_state:seq) =
--     (0 < (sq_len s_out)) /\ (0 < (sq_len s_state)) /\ (((sq_at s_state) 0) < 10);
--   define pel_main_ensures (s_input:seq) (s_out:seq) (s_state:seq) (t_out:seq) (t_state:seq) (v_r:num) =
--     (((sq_at t_state) 0) < 10) /\ ((0 < (sq_len s_input)) ==> (v_r = 1)) /\ ((0 < (sq_len s_input)) ==> (((sq_at t_out) 0) = (((sq_at s_state) 0) + 48))) /\ (((0 < (sq_len s_input)) /\ (((sq_at s_state) 0) < 9)) ==> (((sq_at t_state) 0) = (((sq_at s_state) 0) + 1))) /\ (((0 < (sq_len s_input)) /\ (((sq_at s_state) 0) = 9)) ==> (((sq_at t_state) 0) = 0));

theorem pel_main_pro: !f R W q (r:num -> num) z c h nf vf (s_input:seq) (s_out:seq) (s_state:seq).
  installed pel_main_code f q /\
  q + SIZE < WORD /\
  (!y. r y < WORD) /\
  (!p. h p < 256) /\
  r 0 + r 1 < WORD /\
  (!i. i < r 1 ==> R (r 0 + i) /\ h (r 0 + i) = sq_at s_input i) /\
  r 2 + r 3 < WORD /\
  (!i. i < r 3 ==> R (r 2 + i) /\ h (r 2 + i) = sq_at s_out i) /\
  (!i. i < r 3 ==> W (r 2 + i)) /\
  r 4 + r 5 < WORD /\
  (!i. i < r 5 ==> R (r 4 + i) /\ h (r 4 + i) = sq_at s_state i) /\
  (!i. i < r 5 ==> W (r 4 + i)) /\
  sq_len s_input = r 1 /\
  sq_len s_out = r 3 /\
  sq_len s_state = r 5 /\
  (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\
  (!i j. i < r 3 ==> j < r 5 ==> ~(r 2 + i = r 4 + j)) /\
  (!i j. i < r 5 ==> j < r 1 ==> ~(r 4 + i = r 0 + j)) /\
  pel_main_requires s_input s_out s_state ==>
  ?u. reaches f R W (Mach r z c q h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ kept (Span (r 2) (r 3) (Span (r 4) (r 5) Open)) h1 h /\ pel_main_ensures s_input s_out s_state (sq_of (r 3) (\i. h1 (r 2 + i))) (sq_of (r 5) (\i. h1 (r 4 + i))) (k 0)))
proof
  ...
qed


-- The theorem the linker takes for main, proved by the build from the one above:
theorem pel_main_accepted: !f q n. installed pel_main_code f q /\ q + pel_main_size < WORD ==>
  meets2 (arm f) arm_std n pel_main_writes quiet (lift_z pel_main_spec) q
