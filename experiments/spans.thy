datatype spans = Open | Span num num spans;

primrec held:
  (!(p:num). held Open p <=> F) /\
  (!b n w p. held (Span b n w) p <=> (b <= p /\ p < b + n) \/ held w p);

define kept w (h1:num -> num) (h:num -> num) = !p. ~held w p ==> h1 p = h p;

define free w c m = !j. j < m ==> ~held w (c + j);

theorem held_here: !b n w p. b <= p ==> p < b + n ==> held (Span b n w) p
proof intro; rewrite [held_def]; left; split >> assumption qed

theorem held_next: !b n w p. held w p ==> held (Span b n w) p
proof intro; rewrite [held_def]; right; assumption qed

theorem kept_refl: !w (h:num -> num). kept w h h
proof intro; unfold [kept_def]; intro; simp qed

theorem kept_trans: !w (a:num -> num) (b:num -> num) (c:num -> num). kept w a b ==> kept w b c ==> kept w a c
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [kept_def]; unfold [kept_def]; intro
  have x "a p = b p" { apply h1; assumption }
  have y "b p = c p" { apply h2; assumption }
  rewrite [x, y]
qed

theorem kept_upd: !w (h1:num -> num) (h:num -> num) a v. kept w h1 h ==> held w a ==> kept w (UPDATE h1 a v) h
proof
  intro; unfold_at h1 [kept_def]; unfold [kept_def]; intro
  have ne "~(p = a)" { intro; have x "held w p" { rewrite [h4]; assumption }; absurd }
  simp [update_same]; apply h1; assumption
qed

theorem kept_one: !b n (h1:num -> num) (h:num -> num). kept (Span b n Open) h1 h <=> (!p. ~(b <= p /\ p < b + n) ==> h1 p = h p)
proof intro; unfold [kept_def]; simp [held_def] qed

theorem kept_two: !b n b2 n2 (g:num -> num) (h:num -> num). kept (Span b n (Span b2 n2 Open)) g h <=> (!p. ~(b <= p /\ p < b + n) /\ ~(b2 <= p /\ p < b2 + n2) ==> g p = h p)
proof intro; unfold [kept_def]; simp [held_def, nnf_not_or] qed

theorem kept_none: !(h1:num -> num) (h:num -> num). kept Open h1 h <=> (!p. h1 p = h p)
proof intro; unfold [kept_def]; simp [held_def] qed

theorem free_open: !c m. free Open c m
proof intro; unfold [free_def]; intro1; intro1; simp [held_def] qed

theorem free_span: !b n w c m. (!i j. i < n ==> j < m ==> ~(b + i = c + j)) ==> free w c m ==> free (Span b n w) c m
proof
  intro; unfold_at h2 [free_def]; unfold [free_def]; intro1; intro1; rewrite [held_def]; intro
  have x "~held w (c + j)" { apply h2; assumption }
  cases h4
  { have e "c + j = b + DIFF (c + j) b" { apply diff_spec; arith }
    have d "~(b + DIFF (c + j) b = c + j)" { apply h1 >> arith }
    have e2 "b + DIFF (c + j) b = c + j" { arith }
    absurd }
  { absurd }
qed

theorem kept_read: !w (h1:num -> num) (h:num -> num) c m (v:num -> num).
  kept w h1 h ==> free w c m ==> (!i. i < m ==> h (c + i) = v i) ==> !i. i < m ==> h1 (c + i) = v i
proof
  intro; unfold_at h1 [kept_def]; unfold_at h2 [free_def]
  have s "h1 (c + i) = h (c + i)" { apply h1; apply h2; assumption }
  rewrite [s]; apply h3; assumption
qed
