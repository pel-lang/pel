theorem known: !f act h c X M n Y N k R W z s. late f act h c X M n Y N k ==>
  (!p. act p = Quiet \/ act p = Rest) ==> unshared c R W ==>
  (!i. i < c ==> begins f act R W h M n (z i) (X i) i (s i)) ==>
  (!i. i < c ==> act (counter (core (Y i))) = Rest) ==>
  !t q. n < t ==> t <= k ==> spans (N t) q ==> ?i. i < c /\ W i q /\ t <= wpast (Y i)
proof
  intro
  have both "extends c W M n N k /\ ?u. !i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { apply apart_runs "f" "act" "h" "c" "X" "M" "n" "Y" "N" "k" "R" "W" "z" "s" >> assumption }
  have all "(!q. (!i. i < c ==> ~W i q) ==> newest N h k q = newest M h n q) /\ ?u. !i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ act (counter (u i)) = Rest /\ shed (u i) = shed (core (Y i)) /\ (!q. own (R i) (W i) q ==> memory (u i) q = newest N h k q) /\ (!t. z i < t ==> t <= k ==> writer (N t) = i ==> t <= wpast (Y i))" { apply joined "f" "act" "h" "c" "X" "M" "n" "Y" "N" "k" "R" "W" "z" "s" >> assumption }
  have inside "?i. i < c /\ W i q" { cases both; have x "extends c W M n N k" { assumption }; unfold_at x [extends_def]; have y "!t q. n < t ==> t <= k ==> spans (N t) q ==> ?i. i < c /\ W i q" { assumption }; apply y "t" >> assumption }
  cases inside; exists "i"
  have zn "z (i:num) <= n" { note w h4 "i"; unfold_at w [begins_def, starts_def]; assumption }
  have own_it "own (R (i:num)) (W i) q" { apply own_right; assumption }
  have whose "writer (N t) = i" { cases both; have y "!i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { assumption }; note w y "i"; cases w; have x "tied f act (R i) (W i) h (z i) i N k (Y i) (u i)" { assumption }; unfold_at x [tied_def]
    have k1 "writer (N t) = i /\ (owed (Y i) t \/ t <= seen (Y i) q)" { have g "!t q. own (R i) (W i) q ==> z i < t ==> t <= k ==> spans (N t) q ==> writer (N t) = i /\ (owed (Y i) t \/ t <= seen (Y i) q)" { assumption }; apply g >> { assumption | arith } }
    cases k1; assumption }
  conjs { assumption } { assumption }
  { cases all; have y "!i. i < c ==> reaches f (R i) (W i) (s i) (u i) /\ act (counter (u i)) = Rest /\ shed (u i) = shed (core (Y i)) /\ (!q. own (R i) (W i) q ==> memory (u i) q = newest N h k q) /\ (!t. z i < t ==> t <= k ==> writer (N t) = i ==> t <= wpast (Y i))" { assumption }
    note w y "i"; have g "!t. z i < t ==> t <= k ==> writer (N t) = i ==> t <= wpast (Y i)" { cases w; assumption }; apply g >> { assumption | arith } }
qed

theorem given: !w t x i M n a b N k. store_last w T t x i M n a b N k ==>
  k = n + 1 /\ wpast a < k /\ rpast a < k /\ spans (N k) = cell w (bank (core a) x) /\ writer (N k) = i /\ owed b = owed a /\ (!j. j <= n ==> N j = M j)
proof
  intro; unfold_at h1 [store_last_def, lands_def, leaves_def]; simp_at h6 []; simp_at h7 []
  have e "N (n + 1) = Note i (cell w (bank (core a) x)) m" { rewrite [h13, update_at] }
  rewrite [h14, e, spans_def, writer_def]; conjs >> { { simp } | { arith } | { assumption } | { intro; rewrite [h13]; apply update_off; arith } }
qed

theorem taken: !w d t x h i M n a b. load_first w d t x h i M n a b ==> ~(d = 0) ==>
  ?at. core b = gain (core a) t (load w (sight M h at) (bank (core a) x)) /\
    (!q. cell w (bank (core a) x) q /\ foreign M i (at q) ==> at q <= rfloor b /\ at q <= wfloor b)
proof
  intro; unfold_at h1 [load_first_def, bars_def]; exists "at"; split { assumption } { apply h3; assumption }
qed
