theorem xloop_read: !(g:num -> num) h b n s l a.
  (!j. ~(b <= j /\ j < b + n) ==> g j = h j) /\
  (!i j. i < n ==> j < l ==> ~(b + i = s + j)) /\
  s <= a /\ a < s + l ==> g a = h a
proof
  intro; apply h1; intro
  have neq "~(b + DIFF a b = s + DIFF a s)" { apply h2 >> { diffs; arith } }
  diffs; arith
qed

theorem xloop_bytes: !(g:num -> num) a v m.
  (!j. g j < 256) /\ UPDATE g a (MOD v 256) = m ==> !j. m j < 256
proof
  intro
  have eq "m = UPDATE g a (MOD v 256)" { rewrite [eq_sym]; assumption }
  cases "j = a" >> { simp [eq, UPDATE_def]; { arith | apply h1 } }
qed
