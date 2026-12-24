define result = 0;
define call_number = 16;
define way_back = 30;
define stack_end = 31;
define bytes_read = 41;
define input_ended = 42;
define bytes_written = 43;
define failures = 44;
define error_channel = 45;
define error_written = 46;
define input_at = 50;
define input_size = 51;
define output_at = 52;
define output_size = 53;

define buffer p n (h:num -> num) = (ordinary p n h /\ n < 9223372036854775808);
define files (r:num -> num) h = (buffer (r input_at) (r input_size) h /\ buffer (r output_at) (r output_size) h);
define others_kept (r:num -> num) (w:num -> num) a b =
  (!i. bytes_read <= i ==> i <= error_written ==> ~(i = a) ==> ~(i = b) ==> ~(i = failures) ==> w i = r i);
define failures_counted (r:num -> num) (w:num -> num) e = (w failures = (if e = 0 \/ e = 4 then r failures else r failures + 1));

define read_asked (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  (r call_number = 3 /\ r 0 < WORD /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ permits W (r 1) (r 2) /\ files r h /\
    separate (r 1) (r 2) (r input_at) (r input_size) /\ separate (r 1) (r 2) (r output_at) (r output_size));
define read_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_read = r bytes_read + v /\ (0 < v ==> w bytes_read <= r input_size) /\
    (!i. i < v ==> m (r 1 + i) = h (r input_at + (r bytes_read + i))) /\
    (!i. v <= i ==> i < r 2 ==> e = 0 \/ e = 4 \/ e = 35 ==> m (r 1 + i) = h (r 1 + i)) /\
    live (byte_in (r 1) (r 2)) h m /\
    w input_ended = (if 0 < v then 0 else if e = 0 /\ 0 < r 2 then 1 else r input_ended) /\
    failures_counted r w e /\ others_kept r w bytes_read input_ended);

define write_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 4 /\ r 0 < 4294967296 /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ files r h);
define write_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ r bytes_written <= w bytes_written /\ w bytes_written <= r bytes_written + r 2 /\
    (if r 0 = 1 then e = 0 \/ e = 4 \/ e = 35 ==> w bytes_written = r bytes_written + v else w bytes_written = r bytes_written) /\
    (r bytes_written < w bytes_written ==> w bytes_written <= r output_size) /\
    (!i. i < r 2 ==> r bytes_written + i < w bytes_written ==> h (r output_at + (r bytes_written + i)) = h (r 1 + i)) /\
    (if e = 0 /\ v = 0 /\ 0 < r 2 then w failures = r failures + 1 else failures_counted r w e) /\
    w error_written = (if r 0 = r error_channel then 1 else r error_written) /\
    others_kept r w bytes_written error_written /\ m = h);

define open_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 5 /\ r 1 = 16777216 /\ r 2 = 0 /\ files r h /\
    ?n. buffer (r 0) (n + 1) h /\ permits R (r 0) (n + 1) /\ h (r 0 + n) = 0);
define close_asked (r:num -> num) h = (r call_number = 6 /\ r 0 < WORD /\ files r h);
define plain_answer (r:num -> num) (h:num -> num) (w:num -> num) e m = (failures_counted r w e /\ others_kept r w failures failures /\ m = h);

define calls_allowed R W (r:num -> num) h = (read_asked R W r h \/ write_asked R r h \/ open_asked R r h \/ close_asked r h);
define system_answers R W r h w v e m =
  ((read_asked R W r h ==> read_answer r h w v e m) /\
    (write_asked R r h ==> write_answer r h w v e m) /\
    (open_asked R r h ==> v < 4294967296 /\ plain_answer r h w e m) /\
    (close_asked r h ==> plain_answer r h w e m));

define area_at (r:num -> num) i = (if i < 5 then r (i * 2) else if i = 5 then r input_at else if i = 6 then r output_at else DIFF (r stack_end) 4096);
define area_size (r:num -> num) i =
  (if i = 1 \/ i = 4 then r (i * 2 + 1) * 4 else if i < 5 then r (i * 2 + 1) else if i = 5 then r input_size else if i = 6 then r output_size else 4096);
define well_started (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  ((!i. i < 8 ==> buffer (area_at r i) (area_size r i) h) /\
    (!i j. i < j ==> j < 8 ==> separate (area_at r i) (area_size r i) (area_at r j) (area_size r j)) /\
    (!i. i < 8 ==> ~(i = 5) ==> ~(i = 6) ==> permits R (area_at r i) (area_size r i) /\ permits W (area_at r i) (area_size r i)) /\
    1472201985 < r 3 /\ r 3 < 4903141631 /\ 16 <= r 5 /\ r 5 < 4294967295 /\ 4096 <= r 7 /\ r 9 = 5768192 /\
    r bytes_read = 0 /\ MOD (r stack_end) 16 = 0 /\ r stack_end < WORD /\ 4096 <= r stack_end);

define input (r:num -> num) (h:num -> num) = (\i:num. if i < r input_size then h (r input_at + i) else 0);
define theorems_hold (r:num -> num) h t =
  ?status n m. settles t (\u. u result = status /\ u bytes_read = n) m (r way_back) /\
    (status = 0 ==> n <= r input_size /\ !x. 17008 <= x ==> x < n ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x);

define policy image =
  (conforms_io_data 16 calls_allowed system_answers macos_answer well_started theorems_hold image /\
    (?r h. well_started (\i. T) (\i. T) r h) /\ answerable calls_allowed system_answers macos_answer);
