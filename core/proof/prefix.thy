inductive partitioned:
  (!(edge:num -> num -> bool). partitioned edge 0) /\
  (!edge i k. partitioned edge i ==> edge i k ==> partitioned edge k);

define readable_slice R (W:num -> bool) (r:num -> num) h =
  ordinary (r 0) (r 1) h /\ r 1 < 9223372036854775808 /\ permits R (r 0) (r 1);

define prefix_law relation (r:num -> num) (h:num -> num) answer after =
  after = h /\ answer <= r 1 /\ partitioned (relation r h) answer /\
  (!k. relation r h answer k ==> F);

define prefix_policy relation image =
  conforms readable_slice (promises 16 (prefix_law relation)) image;
