theorem duo_range: !R r h s a n. r 31 = s + 32 /\
  (!x. a <= x /\ x < a + n ==> R x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)) ==>
  (!x. a <= x /\ x < a + n ==> R x /\ ~(s <= x + @NEED@ /\ x < s)) /\
  (!i j. i < @OUTBYTES@ ==> j < n ==> ~(s + 16 + i = a + j)) /\
  (!x. a <= x /\ x < a + n ==> duo_mem r h s x = h x)
proof
  intro
  have outside "!x. a <= x /\ x < a + n ==> ~(r 31 <= x + @FRAME@ /\ x < r 31)"
    { intro; use h2 "x"; apply h8 >> assumption }
  split { intro; use h2 "x"; split { assumption } { intro; have inside "r 31 <= x + @FRAME@ /\ x < r 31" { split >> arith }; absurd } }
  split { intro; have no "~(r 31 <= a + j + @FRAME@ /\ a + j < r 31)" { apply outside >> arith }
    have bad "r 31 <= a + j + @FRAME@ /\ a + j < r 31" { split >> arith }; absurd }
  { intro; use outside "x"; apply duo_same; intro
    have bad "r 31 <= x + @FRAME@ /\ x < r 31" { split >> arith }; absurd }
qed

theorem duo_range_mut: !R W r h s a n. r 31 = s + 32 /\
  (!x. a <= x /\ x < a + n ==> R x /\ W x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)) ==>
  (!x. a <= x /\ x < a + n ==> R x /\ W x /\ ~(s <= x + @NEED@ /\ x < s)) /\
  (!i j. i < n ==> j < @OUTBYTES@ ==> ~(a + i = s + 16 + j)) /\
  (!x. a <= x /\ x < a + n ==> duo_mem r h s x = h x) /\
  (!x. s <= x /\ x < s + 32 ==> ~(a <= x /\ x < a + n)) /\
  (!x. a <= x /\ x < a + n ==> W x)
proof
  intro
  have all "!x. a <= x /\ x < a + n ==> R x /\ W x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)" { assumption }
  have outside "!x. a <= x /\ x < a + n ==> ~(r 31 <= x + @FRAME@ /\ x < r 31)"
    { intro; have t "R x /\ W x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)" { apply all >> assumption }; cases t; have bad "r 31 <= x + @FRAME@ /\ x < r 31" { split >> assumption }; absurd }
  conjs
  { intro; have t "R x /\ W x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)" { apply all >> assumption }; cases t
    conjs >> { assumption | { intro; have inside "r 31 <= x + @FRAME@ /\ x < r 31" { split >> arith }; absurd } } }
  { intro; have no "~(r 31 <= a + i + @FRAME@ /\ a + i < r 31)" { apply outside >> arith }
    have bad "r 31 <= a + i + @FRAME@ /\ a + i < r 31" { split >> arith }; absurd }
  { intro; have no "~(r 31 <= x + @FRAME@ /\ x < r 31)" { apply outside >> assumption }; apply duo_same; intro
    have bad "r 31 <= x + @FRAME@ /\ x < r 31" { split >> arith }; absurd }
  { intro; intro; have no "~(r 31 <= x + @FRAME@ /\ x < r 31)" { apply outside >> assumption }
    have bad "r 31 <= x + @FRAME@ /\ x < r 31" { split >> arith }; absurd }
  { intro; have t "R x /\ W x /\ ~(r 31 <= x + @FRAME@ /\ x < r 31)" { apply all >> assumption }; cases t; assumption }
qed

theorem duo_byte_view: !r h s i n t. t i = r i /\
  (!x. r i <= x /\ x < r i + n ==> duo_mem r h s x = h x) ==>
  sq_of n (view t (duo_mem r h s) i) = sq_of n (view r h i)
proof
  intro; apply sq_of_cong; intro; unfold [view_def]; rewrite [h1]; apply h2 >> arith
qed

theorem duo_words: !r h s a n.
  (!x. a <= x /\ x < a + 8 * n ==> duo_mem r h s x = h x) ==>
  sq_of n (\i. load 8 (duo_mem r h s) (a + 8 * i)) = sq_of n (\i. load 8 h (a + 8 * i))
proof
  intro; apply sq_of_cong; intro; apply load_same; intro; apply h1 >> arith
qed

theorem duo_call: !R W h p r s z w nf vf.
  loaded program_machine (duo_mem r h s) (p + @PREFIX@) /\ aligned (p + @PREFIX@) /\ p + @PREFIX@ + program_size < WORD /\
  untouched W (p + @PREFIX@) (p + @PREFIX@ + program_size) /\ fine r h /\ stack R W r @FRAME@ /\ r 31 = s + 32 /\
  (!v. sq_len v = @COUNT@ ==> pel_main_requires @INPUTS@ v)@READS@ ==>
  ?k z1 w1 h1 nf1 vf1 v t u. runs R W (Mach (duo_regs r p s) z w (p + @PREFIX@) (duo_mem r h s) nf vf) (Mach k z1 w1 (p + @RESUME@) h1 nf1 vf1) /\
    sq_len v = @COUNT@ /\ (sq_len t = r @SIZE@ /\ (!i. i < r @SIZE@ ==> @CELL1@ = sq_at t i)) /\
    (sq_len u = @COUNT@ /\ (!i. i < @COUNT@ ==> load 8 h1 (s + 16 + 8 * i) = sq_at u i)) /\
    pel_main_ensures @INPUTS@ v t u (k 0)@BOUND_CALL@ /\
    abi k (duo_regs r p s) /\ (!x. ~(s <= x + @NEED@ /\ x < s) /\ ~(@SRC@) /\ ~(s + 16 <= x /\ x < s + 16 + 8 * @COUNT@) ==> h1 x = duo_mem r h s x)
proof
  intro
  have reg "!i. r i < WORD" { unfold_at h5 [fine_def]; assumption }
  have hi "r 31 < WORD" { apply reg }
  have fi "fine (duo_regs r p s) (duo_mem r h s)" { apply duo_fine >> { assumption | arith } }
  unfold_at h6 [stack_def]
  have stack0 "!x. r 31 <= x + @FRAME@ /\ x < r 31 ==> R x /\ W x" { assumption }
  have align "MOD s 16 = 0" { apply stackgate_align; have a "MOD (r 31) 16 = 0" { assumption }; unfold_at a [h7]; assumption }
  have ready "stack R W (duo_regs r p s) @NEED@"
    { unfold [stack_def, duo_regs_def]; simp [UPDATE_def]; conjs >> { assumption | arith | { intro; apply stack0 >> arith } } }
  have fields "@FIELDS@duo_regs r p s @POINTER@ = s + 16 /\ duo_regs r p s @LENGTH@ = @COUNT@ /\ duo_regs r p s 30 = p + @RESUME@ /\ duo_regs r p s 31 = s" { simp [duo_regs_def, UPDATE_def] }
@SLICEFACTS@
  have valid "pel_main_requires @VALID@ (sq_of ((duo_regs r p s) @LENGTH@) (\i. load 8 (duo_mem r h s) ((duo_regs r p s) @POINTER@ + 8 * i)))"
    { rewrite [fields@PROJECT@]; apply h8; simp }
  have guard "!x. (duo_regs r p s) @POINTER@ <= x /\ x < (duo_regs r p s) @POINTER@ + 8 * (duo_regs r p s) @LENGTH@ ==> R x /\ W x /\ ~((duo_regs r p s) 31 <= x + @NEED@ /\ x < (duo_regs r p s) 31)"
    { rewrite [fields]; intro
      have access "R x /\ W x" { apply stack0 >> arith }; cases access
      conjs >> { assumption | { intro; arith } } }
  have bound "(duo_regs r p s) @POINTER@ + 8 * (duo_regs r p s) @LENGTH@ < WORD" { rewrite [fields]; arith }
  have length "(duo_regs r p s) @LENGTH@ < 1152921504606846976" { rewrite [fields]; simp }
  note run program_machine_code "R" "W" "duo_mem r h s" "p + @PREFIX@" "duo_regs r p s" "z" "w" "nf" "vf"
  unfold_at run [fields@PROJECT@]
  exists "k" "z1" "w1" "h1" "nf1" "vf1" "sq_of @COUNT@ (\i. load 8 (duo_mem r h s) (s + 16 + 8 * i))" "u" "u2"
  conjs >> { assumption | simp }
qed

theorem duo_machine_code: !R W h p r z w nf vf.
  loaded duo_machine h p /\ aligned p /\ p + duo_size < WORD /\ untouched W p (p + duo_size) /\
  fine r h /\ stack R W r @FRAME@ /\
  (!v. sq_len v = @COUNT@ ==> pel_main_requires @INPUTS@ v)@READS@ ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
    (?v t u a. sq_len v = @COUNT@ /\ sq_len u = @COUNT@ /\ sq_len t = r @SIZE@ /\ (!i. i < r @SIZE@ ==> @CELL1@ = sq_at t i) /\
      pel_main_ensures @INPUTS@ v t u a@BOUND_VALUE@ /\
      @RETURNS@) /\
    abi k r /\ (!x. ~(r 31 <= x + @FRAME@ /\ x < r 31) /\ ~(@SRC@) ==> h1 x = h x)
proof
  intro
  have size "duo_size = @PREFIX@ + program_size" { simp [duo_size_def, program_size_def] }
  have image "loaded (join duo_stub program_machine) h p" { rewrite [duo_made]; assumption }
  unfold_at image [loaded_join, duo_bytes]
  have space "!x. r 31 <= x + @FRAME@ /\ x < r 31 ==> R x /\ W x" { unfold_at h6 [stack_def]; assumption }
  obtain "?s. r 31 = s + 32"
    { have bound "32 <= r 31" { unfold_at h6 [stack_def]; arith }
      note part diff_spec "r 31" "32"; exists "DIFF (r 31) 32"; arith }
  have sp "r 31 = s + 32" { assumption }
  have hi "r 31 < WORD" { unfold_at h5 [fine_def]; apply h5 }
  have aligned0 "MOD s 16 = 0"
    { apply stackgate_align; have a "MOD (r 31) 16 = 0" { unfold_at h6 [stack_def]; assumption }
      unfold_at a [sp]; assumption }
  have write "!x. s <= x /\ x < s + 32 ==> W x"
    { intro; have pair "R x /\ W x" { apply space >> arith }; cases pair; assumption }
  have read "!x. s <= x /\ x < s + 32 ==> R x"
    { intro; have pair "R x /\ W x" { apply space >> arith }; cases pair; assumption }
  have text "!x. p <= x /\ x < p + duo_size ==> ~W x" { unfold_at h4 [untouched_def]; assumption }
  have prefix "untouched W p (p + @PREFIX@)" { unfold [untouched_def]; intro; apply text "q" >> { assumption | arith } }
  have bound "p + @PREFIX@ < WORD" { arith }
  have start "runs R W (Mach r z w p h nf vf) (Mach (duo_regs r p s) z w (p + @PREFIX@) (duo_mem r h s) nf vf)"
    { apply duo_begin >> assumption }
  have entry "loaded program_machine (duo_mem r h s) (p + @PREFIX@)"
    { apply stackgate_loaded "program_machine" "h" { assumption }
      intro; apply duo_same; intro
      have deny "~W q" { apply text >> { arith | { use program_sized; arith } } }
      have bad "W q" { apply write >> arith }; absurd }
  have pc "aligned (p + @PREFIX@)" { unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + @INSTRUCTIONS@"; arith }
  have last "p + @PREFIX@ + program_size < WORD" { arith }
  have safe "untouched W (p + @PREFIX@) (p + @PREFIX@ + program_size)" { unfold [untouched_def]; intro; apply text "q" >> { assumption | arith } }
  use duo_range_mut "R" "W" "r" "h" "s" "r @BASE@" "@MUL@r @SIZE@"
  have clear "!x. s <= x /\ x < s + 32 ==> ~(@SRC@)" { assumption }
  have owned "!x. @SRC@ ==> W x" { assumption }
  obtain "?k b c m d e v t u. runs R W (Mach (duo_regs r p s) z w (p + @PREFIX@) (duo_mem r h s) nf vf) (Mach k b c (p + @RESUME@) m d e) /\ sq_len v = @COUNT@ /\ (sq_len t = r @SIZE@ /\ (!i. i < r @SIZE@ ==> @CELLM@ = sq_at t i)) /\ (sq_len u = @COUNT@ /\ (!i. i < @COUNT@ ==> load 8 m (s + 16 + 8 * i) = sq_at u i)) /\ pel_main_ensures @INPUTS@ v t u (k 0)@BOUND_CALL@ /\ abi k (duo_regs r p s) /\ (!x. ~(s <= x + @NEED@ /\ x < s) /\ ~(@SRC@) /\ ~(s + 16 <= x /\ x < s + 16 + 8 * @COUNT@) ==> m x = duo_mem r h s x)"
    { apply duo_call >> assumption }
  have saved "!x. ~(s <= x + @NEED@ /\ x < s) /\ ~(@SRC@) /\ ~(s + 16 <= x /\ x < s + 16 + 8 * @COUNT@) ==> m x = duo_mem r h s x" { assumption }
  have outside "!x. ~(r 31 <= x + @FRAME@ /\ x < r 31) /\ ~(@SRC@) ==> m x = h x"
    { intro
      have no "~(r 31 <= x + @FRAME@ /\ x < r 31)" { assumption }
      have upper "~(s <= x /\ x < s + 32)" { intro; apply no >> arith }
      have lower "~(s <= x + @NEED@ /\ x < s)" { intro; apply no >> arith }
      have old "m x = duo_mem r h s x" { apply saved { assumption } { assumption } { intro; apply no >> arith } }
      rewrite [old]; apply duo_same; assumption }
  have stub "loaded duo_stub m p"
    { apply stackgate_loaded "duo_stub" "h" { assumption }
      intro
      have deny "~W q" { apply text >> { arith | { use duo_bytes; arith } } }
      apply outside
      { intro; have pair "R q /\ W q" { apply space >> arith }; cases pair; absurd }
      { intro; have bad "W q" { apply owned >> assumption }; absurd } }
  have link "load 8 m s = r 30"
    { have intact "load 8 m s = load 8 (duo_mem r h s) s" { apply load_same; intro; apply saved >> { { intro; arith } | { apply clear >> arith } } }
      have reg "!i. r i < WORD" { unfold_at h5 [fine_def]; assumption }
      rewrite [intact, duo_mem_def]; apply storeq_hit; apply reg }
  have back "k 31 = s"
    { have kept "abi k (duo_regs r p s)" { assumption }; unfold_at kept [abi_def]
      have high "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = duo_regs r p s y" { assumption }
      have stack0 "k 31 = duo_regs r p s 31" { apply high; arith }
      simp [stack0, duo_regs_def, UPDATE_def] }
  have end0 "runs R W (Mach k b c (p + @RESUME@) m d e) (Mach (duo_out (duo_values k m s) r) b c (r 30) m d e)"
    { apply duo_end "R" "W" "m" "p" "r" "s" >> assumption }
  exists "duo_out (duo_values k m s) r" "b" "c" "m" "d" "e"; conjs
  { apply stackgate_trans "R" "W" "Mach r z w p h nf vf" "Mach (duo_regs r p s) z w (p + @PREFIX@) (duo_mem r h s) nf vf" { assumption }
    apply stackgate_trans "R" "W" "Mach (duo_regs r p s) z w (p + @PREFIX@) (duo_mem r h s) nf vf" "Mach k b c (p + @RESUME@) m d e" >> assumption }
@FINISH@
  { apply duo_abi "k" "r" "p" "s"; assumption }
  { assumption }
qed
