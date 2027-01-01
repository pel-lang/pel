inductive confined:
  (!(lo:num) (hi:num) (R:num -> bool) (W:num -> bool) (s:mach).
    confined lo hi R W s s) /\
  (!lo hi R W s t. lo <= place_of s ==> place_of s + 4 <= hi ==>
    confined lo hi R W (dstep s R W) t ==> confined lo hi R W s t);
