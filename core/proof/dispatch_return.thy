theorem span_return: !a b lo hi R W (r:num -> num) z c h nf vf v y g n o.
  span 0 a b R W r z c h nf vf v y g n o ==>
  fetch h b = Ret ==> lo <= a ==> b + 4 <= hi ==> lo <= b ==>
  bounded_path lo hi R W h (Mach r z c a h nf vf) (Mach v y g (v 30) h n o) /\
  observed (Mach v y g (v 30) h n o) 16 r (v 0) h
proof
  intro; unfold_at h1 [span_def]; split
  { apply path_append "Mach v y g b h n o"
    { unfold [bounded_path_def]; split
      { apply widen_range "lo" "hi" "a" "b" >> { assumption | arith } }
      assumption }
    apply return_path >> assumption }
  unfold [observed_def]; conjs
  { apply h7 >> { simp [scratch_def] | arith } }
  { rewrite [] }
  { rewrite [] }
  intro; apply h7 >> { assumption | arith }
qed

theorem default_return: !lo hi p k R W (r:num -> num) z c h nf vf.
  fetch h p = Movz 0 k ==> fetch h (p + 4) = Ret ==>
  lo <= p ==> p + 8 <= hi ==> hi < WORD ==> k < 65536 ==>
  bounded_path lo hi R W h (Mach r z c p h nf vf)
    (Mach (UPDATE r 0 k) z c (r 30) h nf vf)
proof
  intro
  apply path_append "Mach (UPDATE r 0 k) z c (p + 4) h nf vf"
  { apply constant_path >> { assumption | arith } }
  have ret "bounded_path lo hi R W h (Mach (UPDATE r 0 k) z c (p + 4) h nf vf) (Mach (UPDATE r 0 k) z c (UPDATE r 0 k 30) h nf vf)"
  { apply return_path >> { assumption | arith } }
  have link "UPDATE r 0 k 30 = r 30" { simp [UPDATE_def] }
  unfold_at ret [link]; assumption
qed

theorem dispatch_return: !bytes_in_case width other p R W (r:num -> num) z c (h:num -> num) nf vf answer.
  fetch h p = Ext (AddI 1 1 1 31 1 width) ==>
  fetch h (p + 4) = Bne (bytes_in_case + 8) ==>
  fetch h (p + 8 + bytes_in_case) = Ret ==>
  fetch h (p + 8 + bytes_in_case + 4) = Movz 0 other ==>
  fetch h (p + 8 + bytes_in_case + 4 + 4) = Ret ==>
  width < 4096 ==> other < 65536 ==> p + (bytes_in_case + 20) < WORD ==> r 1 < WORD ==>
  (~(r 1 = width) ==> answer r h other h) ==>
  (!zz cc nn ff. r 1 = width ==>
    ?v u j a b. span 0 (p + 8) (p + 8 + bytes_in_case) R W r zz cc h nn ff v u j a b /\
                answer r h (v 0) h) ==>
  ?t. bounded_path p (p + (bytes_in_case + 20)) R W h (Mach r z c p h nf vf) t /\
      promises 16 answer r h t
proof
  intro
  obtain "?y g n o. bounded_path p (p + (bytes_in_case + 20)) R W h (Mach r z c p h nf vf) (Mach r y g (if r 1 = width then p + 8 else p + 4 + (bytes_in_case + 8)) h n o)"
  { apply length_path >> { assumption | arith } }
  cases "r 1 = width"
  { obtain "?v u j a b. span 0 (p + 8) (p + 8 + bytes_in_case) R W r y g h n o v u j a b /\ answer r h (v 0) h"
    { apply h11 "y" "g" "n" "o"; assumption }
    have done "bounded_path p (p + (bytes_in_case + 20)) R W h (Mach r y g (p + 8) h n o) (Mach v u j (v 30) h a b) /\ observed (Mach v u j (v 30) h a b) 16 r (v 0) h"
    { apply span_return "p + 8" "p + 8 + bytes_in_case" >> { assumption | arith } }
    exists "Mach v u j (v 30) h a b"; split
    { apply path_append "Mach r y g (if r 1 = width then p + 8 else p + 4 + (bytes_in_case + 8)) h n o"
        { assumption }
      simp }
    unfold [promises_def]; exists "v 0" "h"; split >> simp }
  exists "Mach (UPDATE r 0 other) y g (r 30) h n o"; split
  { apply path_append "Mach r y g (if r 1 = width then p + 8 else p + 4 + (bytes_in_case + 8)) h n o"
      { assumption }
    have dest "p + 4 + (bytes_in_case + 8) = p + 8 + bytes_in_case + 4" { arith }
    simp [dest]; apply default_return >> { assumption | arith } }
  unfold [promises_def]; exists "other" "h"; split
  { simp [observed_def, UPDATE_def]; intro
    have different "~(i = 0)" { arith }
    simp [different] }
  apply h10; assumption
qed
