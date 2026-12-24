inductive folded:
  (!(combine_bytes:num -> num -> num -> bool) (h:num -> num) p first. folded combine_bytes h p first 0 first) /\
  (!combine_bytes h p first i v w.
    folded combine_bytes h p first i v ==> combine_bytes v (h (p + i)) w ==>
    folded combine_bytes h p first (i + 1) w);

define fold_input R (W:num -> bool) (r:num -> num) h =
  ordinary (r 0) (r 1) h /\ r 1 < 9223372036854775808 /\ permits R (r 0) (r 1);

define fold_law change start empty bad (r:num -> num) (h:num -> num) answer after =
  after = h /\
  ((r 1 = 0 /\ answer = empty) \/
   (0 < r 1 /\ ~(answer = bad) /\ folded change h (r 0) start (r 1) answer) \/
   (answer = bad /\ ?i v. i < r 1 /\ folded change h (r 0) start i v /\
     (!w. change v (h (r 0 + i)) w ==> F)));

define fold_policy change start empty bad image =
  conforms fold_input (promises 16 (fold_law change start empty bad)) image;
