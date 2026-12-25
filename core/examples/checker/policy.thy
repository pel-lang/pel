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
define names_opened = 47;
define file_open = 48;
define input_at = 50;
define input_size = 51;
define output_at = 52;
define output_size = 53;
define names_at = 54;
define names_size = 55;
define read_out = 8589934592;
define lost_track = 4294967297;

define buffer p n (h:num -> num) = (ordinary p n h /\ n < 9223372036854775808);
define files (r:num -> num) h = (buffer (r input_at) (r input_size) h /\ buffer (r output_at) (r output_size) h /\ buffer (r names_at) (r names_size) h);
define others_kept (r:num -> num) (w:num -> num) a b c =
  (!i. bytes_read <= i ==> i <= file_open ==> ~(i = a) ==> ~(i = b) ==> ~(i = c) ==> ~(i = failures) ==> w i = r i);
define failures_counted (r:num -> num) (w:num -> num) e = (w failures = (if e = 0 \/ e = 4 then r failures else r failures + 1));

define read_asked (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  (r call_number = 3 /\ r 0 < WORD /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ permits W (r 1) (r 2) /\ files r h /\
    separate (r 1) (r 2) (r input_at) (r input_size) /\ separate (r 1) (r 2) (r output_at) (r output_size) /\
    separate (r 1) (r 2) (r names_at) (r names_size));
define open_after_read (r:num -> num) v e =
  (if 4294967296 <= r 0 \/ ~(r file_open = r 0 + 1) /\ ~(r file_open = r 0 + 1 + read_out) then lost_track
    else if e = 4 then r file_open else if ~(e = 0) then lost_track
    else if 0 < v then r 0 + 1 else if 0 < r 2 then r 0 + 1 + read_out else r file_open);
define read_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_read = r bytes_read + v /\ (0 < v ==> w bytes_read <= r input_size) /\
    (!i. i < v ==> m (r 1 + i) = h (r input_at + (r bytes_read + i))) /\
    (!i. v <= i ==> i < r 2 ==> e = 0 \/ e = 4 \/ e = 35 ==> m (r 1 + i) = h (r 1 + i)) /\
    live (byte_in (r 1) (r 2)) h m /\
    w input_ended = (if 0 < v then 0 else if e = 0 /\ 0 < r 2 then 1 else r input_ended) /\
    w file_open = open_after_read r v e /\
    failures_counted r w e /\ others_kept r w bytes_read input_ended file_open);

define write_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 4 /\ r 0 < 4294967296 /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ files r h);
define write_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ r bytes_written <= w bytes_written /\ w bytes_written <= r bytes_written + r 2 /\
    (if r 0 = 1 then e = 0 \/ e = 4 \/ e = 35 ==> w bytes_written = r bytes_written + v else w bytes_written = r bytes_written) /\
    (r bytes_written < w bytes_written ==> w bytes_written <= r output_size) /\
    (!i. i < r 2 ==> r bytes_written + i < w bytes_written ==> h (r output_at + (r bytes_written + i)) = h (r 1 + i)) /\
    (if e = 0 /\ v = 0 /\ 0 < r 2 then w failures = r failures + 1 else failures_counted r w e) /\
    w error_written = (if r 0 = r error_channel then 1 else r error_written) /\
    others_kept r w bytes_written error_written error_written /\ m = h);

define open_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 5 /\ r 1 = 16777216 /\ r 2 = 0 /\ files r h /\
    ?n. r 3 = n + 1 /\ buffer (r 0) (n + 1) h /\ permits R (r 0) (n + 1) /\ h (r 0 + n) = 0);
define opened_next (r:num -> num) h p n =
  (r file_open = 0 /\ (!i. i < n ==> r names_opened + i < r names_size /\ h (r names_at + (r names_opened + i)) = h (p + i)) /\
    (!i. i + 1 < n ==> ~(h (p + i) = 0)));
define open_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v < 4294967296 /\ failures_counted r w e /\ others_kept r w names_opened file_open file_open /\ m = h /\
    (if e = 0 then w names_opened = r names_opened + r 3 /\ w file_open = (if opened_next r h (r 0) (r 3) then v + 1 else lost_track)
    else w names_opened = r names_opened /\ w file_open = r file_open));
define close_asked (r:num -> num) h = (r call_number = 6 /\ r 0 < WORD /\ files r h);
define close_answer (r:num -> num) (h:num -> num) (w:num -> num) e m =
  (failures_counted r w e /\ others_kept r w file_open file_open file_open /\ m = h /\
    w file_open = (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track
      else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open));

define calls_allowed R W (r:num -> num) h = (read_asked R W r h \/ write_asked R r h \/ open_asked R r h \/ close_asked r h);
define system_answers R W r h w v e m =
  ((read_asked R W r h ==> read_answer r h w v e m) /\
    (write_asked R r h ==> write_answer r h w v e m) /\
    (open_asked R r h ==> open_answer r h w v e m) /\
    (close_asked r h ==> close_answer r h w e m));

define area_at (r:num -> num) i = (if i < 5 then r (i * 2) else if i = 5 then r input_at else if i = 6 then r output_at else if i = 7 then DIFF (r stack_end) 4096 else r names_at);
define area_size (r:num -> num) i =
  (if i = 1 \/ i = 4 then r (i * 2 + 1) * 4 else if i < 5 then r (i * 2 + 1) else if i = 5 then r input_size else if i = 6 then r output_size else if i = 7 then 4096 else r names_size);
define well_started (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  ((!i. i < 9 ==> buffer (area_at r i) (area_size r i) h) /\
    (!i j. i < j ==> j < 9 ==> separate (area_at r i) (area_size r i) (area_at r j) (area_size r j)) /\
    (!i. i < 8 ==> ~(i = 5) ==> ~(i = 6) ==> permits R (area_at r i) (area_size r i) /\ permits W (area_at r i) (area_size r i)) /\
    1472201985 < r 3 /\ r 3 < 4903141631 /\ 16 <= r 5 /\ r 5 < 4294967295 /\ 4096 <= r 7 /\ r 9 = 5768192 /\
    r bytes_read = 0 /\ r names_opened = 0 /\ r file_open = 0 /\ MOD (r stack_end) 16 = 0 /\ r stack_end < WORD /\ 4096 <= r stack_end);

define input (r:num -> num) (h:num -> num) = (\i:num. if i < r input_size then h (r input_at + i) else 0);
define logic_word = Byte 45 (Byte 45 (Byte 108 (Byte 111 (Byte 103 (Byte 105 (Byte 99 (Byte 0 End)))))));
define hide_word = Byte 45 (Byte 45 (Byte 104 (Byte 105 (Byte 100 (Byte 101 (Byte 0 End))))));
define names_are_arguments (r:num -> num) h =
  (?k a e. a 0 = r 0 /\ loaded logic_word h (a 1) /\
    (!i. i < k + 3 ==> a i <= e i /\ h (e i) = 0 /\ (!x. a i <= x ==> x < e i ==> ~(h x = 0))) /\
    (!i. i < k + 2 ==> a (i + 1) = e i + 1) /\
    (!i. 2 <= i ==> i < k + 3 ==> ~(loaded hide_word h (a i))) /\
    r 0 + r 1 = e (k + 2) + 1 /\ a 2 + r names_size = e (k + 2) + 1 /\
    (!j. j < r names_size ==> h (r names_at + j) = h (a 2 + j)));
define theorems_hold (r:num -> num) h t =
  ?status n opened open m.
    settles t (\u. u result = status /\ u bytes_read = n /\ u names_opened = opened /\ u file_open = open) m (r way_back) /\
    (status = 0 ==> 17008 <= n /\ n <= r input_size /\ sha256 (input r h) 17008 logic_words /\
      (!x. 17008 <= x ==> x < n ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\
      (names_are_arguments r h ==> open = 0 /\ opened = r names_size));

define policy image =
  (conforms_io_data 16 calls_allowed system_answers macos_answer well_started theorems_hold image /\
    (?r h. well_started (\i. T) (\i. T) r h /\ names_are_arguments r h) /\ answerable calls_allowed system_answers macos_answer);
