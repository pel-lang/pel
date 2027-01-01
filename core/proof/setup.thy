define setup_space W (r:num -> num) lo n =
  r 31 = lo + n /\ r 31 < WORD /\ MOD (r 31) 16 = 0 /\ MOD lo 16 = 0 /\
  permits W lo n /\ separate lo n (r 0) (r 1);

define setup_slots (r:num -> num) lo n (slots:num -> num) (u:num -> num) m =
  slots 30 < n /\
  (!j. 18 <= j ==> ~(j = 31) ==>
    if slots j = n then u j = r j
    else slots j + 8 <= n /\ load 8 m (lo + slots j) = MOD (r j) WORD);

define setup_target (r:num -> num) lo n base limit_reg slots (u:num -> num) m =
  u 0 = r 0 /\ u 1 = r 1 /\ u 30 = r 30 /\ u 31 = lo /\
  u base = r 0 /\ u limit_reg = r 1 /\ setup_slots r lo n slots u m;

define setup_ready W r h lo n base limit_reg slots u m =
  setup_target r lo n base limit_reg slots u m /\
  framed (byte_in lo n) h m /\ ordinary (u 0) (u 1) m /\
  (!j. j < r 1 ==> m (r 0 + j) = h (r 0 + j)) /\
  (!image a. loaded image h a ==> untouched W a (a + extent image) ==> loaded image m a);

define setup_possible a x b y caller entry span n admit =
  ?(R:num -> bool) W (r:num -> num) p (h:num -> num) lo.
    aligned p /\ p + span < WORD /\
    loaded a h (p + x) /\ loaded b h (p + y) /\ loaded caller h (p + entry) /\
    untouched W (p + x) (p + x + extent a) /\
    untouched W (p + y) (p + y + extent b) /\
    untouched W (p + entry) (p + entry + extent caller) /\
    setup_space W r lo n /\ admit R W r h /\ 0 < r 1;
