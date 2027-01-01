define span d a b R W r z c h nf vf u y carry neg overflow =
  reaches (within a b (fetch h)) R W
    (Mach r z c a h nf vf) (Mach u y carry b h neg overflow) /\
  runs R W (Mach r z c a h nf vf) (Mach u y carry b h neg overflow) /\
  (!i. 16 <= i ==> ~scratch i ==> ~(i = d) ==> u i = r i);
