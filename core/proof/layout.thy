primrec regions_join:
  (!y. regions_join End y = y) /\
  (!b x y. regions_join (Byte b x) y = Byte b (regions_join x y));
