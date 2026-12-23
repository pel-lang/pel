define asked (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) =
  r 0 < WORD /\ r 0 < 256;
define wanted (r:num -> num) (h:num -> num) answer after =
  r 0 + r 0 <= 18446744073709551615 /\ answer = r 0 + r 0 /\
  answer <= 18446744073709551615 /\ after = h;
define available = ?r h. asked (\i. T) (\i. T) r h;
define callable = available;
define policy image = callable /\ complete 16 asked wanted image;
