define result = 0;
define call_number = 8;
define stack_end = 31;
define bytes_read = 41;
define input_ended = 42;
define bytes_written = 43;
define failures = 44;
define error_channel = 45;
define error_written = 46;
define names_opened = 47;
define file_open = 48;
define rooms_made = 49;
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
  (!i. bytes_read <= i ==> i <= rooms_made ==> ~(i = a) ==> ~(i = b) ==> ~(i = c) ==> ~(i = failures) ==> w i = r i);
define failures_counted (r:num -> num) (w:num -> num) e = (w failures = (if e = 0 \/ e = 4 then r failures else r failures + 1));

define read_asked (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  (r call_number = 63 /\ r 0 < WORD /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ permits W (r 1) (r 2) /\ files r h /\
    separate (r 1) (r 2) (r input_at) (r input_size) /\ separate (r 1) (r 2) (r output_at) (r output_size) /\
    separate (r 1) (r 2) (r names_at) (r names_size));
define open_after_read (r:num -> num) v e =
  (if 4294967296 <= r 0 \/ ~(r file_open = r 0 + 1) /\ ~(r file_open = r 0 + 1 + read_out) then lost_track
    else if e = 4 then r file_open else if ~(e = 0) then lost_track
    else if 0 < v then r 0 + 1 else if 0 < r 2 then r 0 + 1 + read_out else r file_open);
define read_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_read = r bytes_read + v /\ (0 < v ==> w bytes_read <= r input_size) /\
    (!i. i < v ==> m (r 1 + i) = h (r input_at + (r bytes_read + i))) /\
    (!i. v <= i ==> i < r 2 ==> m (r 1 + i) = h (r 1 + i)) /\
    live (byte_in (r 1) (r 2)) h m /\
    w input_ended = (if 0 < v then 0 else if e = 0 /\ 0 < r 2 then 1 else r input_ended) /\
    w file_open = open_after_read r v e /\
    failures_counted r w e /\ others_kept r w bytes_read input_ended file_open);

define write_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 64 /\ r 0 < 4294967296 /\ buffer (r 1) (r 2) h /\ permits R (r 1) (r 2) /\ files r h);
define write_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v <= r 2 /\ w bytes_written = (if r 0 = 1 then r bytes_written + v else r bytes_written) /\
    (r 0 = 1 ==> 0 < v ==> w bytes_written <= r output_size) /\
    (!i. i < v ==> r 0 = 1 ==> h (r output_at + (r bytes_written + i)) = h (r 1 + i)) /\
    (if e = 0 /\ v = 0 /\ 0 < r 2 then w failures = r failures + 1 else failures_counted r w e) /\
    w error_written = (if r 0 = r error_channel then 1 else r error_written) /\
    others_kept r w bytes_written error_written error_written /\ m = h);

define open_asked (R:num -> bool) (r:num -> num) h =
  (r call_number = 56 /\ r 0 = 18446744073709551516 /\ r 2 = 524288 /\ r 3 = 0 /\ files r h /\
    ?n. r 4 = n + 1 /\ buffer (r 1) (n + 1) h /\ permits R (r 1) (n + 1) /\ h (r 1 + n) = 0);
define opened_next (r:num -> num) h p n =
  (r file_open = 0 /\ (!i. i < n ==> r names_opened + i < r names_size /\ h (r names_at + (r names_opened + i)) = h (p + i)) /\
    (!i. i + 1 < n ==> ~(h (p + i) = 0)));
define open_answer (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (v < 4294967296 /\ failures_counted r w e /\ others_kept r w names_opened file_open file_open /\ m = h /\
    (if e = 0 then w names_opened = r names_opened + r 4 /\ w file_open = (if opened_next r h (r 1) (r 4) then v + 1 else lost_track)
    else w names_opened = r names_opened /\ w file_open = r file_open));

define close_asked (r:num -> num) h = (r call_number = 57 /\ r 0 < WORD /\ files r h);
define close_answer (r:num -> num) (h:num -> num) (w:num -> num) e m =
  (failures_counted r w e /\ others_kept r w file_open file_open file_open /\ m = h /\
    w file_open = (if r file_open = MOD (r 0) 4294967296 + 1 then lost_track
      else if r file_open = MOD (r 0) 4294967296 + 1 + read_out then 0 else r file_open));

define map_asked (r:num -> num) =
  (r call_number = 222 /\ r 0 = 0 /\ 0 < r 1 /\ r 2 = 3 /\ r 3 = 16418 /\ r 4 = 18446744073709551615 /\ r 5 = 0);
define map_answer (room:num -> num) (room_size:num -> num) (r:num -> num) (h:num -> num) (w:num -> num) v e m =
  (others_kept r w rooms_made rooms_made rooms_made /\ w failures = r failures /\
    (if e = 0 then v = room (r rooms_made) /\ r 1 = room_size (r rooms_made) /\ w rooms_made = r rooms_made + 1 /\
      (!i. i < r 1 ==> m (v + i) = 0) /\ framed (byte_in v (r 1)) h m
    else w rooms_made = r rooms_made /\ m = h));

define calls_allowed R W (r:num -> num) h =
  (read_asked R W r h \/ write_asked R r h \/ open_asked R r h \/ close_asked r h \/ map_asked r);
define system_answers room room_size R W r h w v e m =
  ((read_asked R W r h ==> read_answer r h w v e m) /\
    (write_asked R r h ==> write_answer r h w v e m) /\
    (open_asked R r h ==> open_answer r h w v e m) /\
    (close_asked r h ==> close_answer r h w e m) /\
    (map_asked r ==> map_answer room room_size r h w v e m));

define arguments_right (r:num -> num) h n =
  (8 * (load 8 h (r stack_end) + 1) <= n /\ h (r stack_end + DIFF n 1) = 0 /\
    !i. i < load 8 h (r stack_end) ==> r stack_end <= load 8 h (r stack_end + 8 * (i + 1)) /\ load 8 h (r stack_end + 8 * (i + 1)) < r stack_end + n);
define area_at (room:num -> num) (r:num -> num) i =
  (if i < 4 then room i else if i = 4 then DIFF (r stack_end) 4096 else if i = 5 then r stack_end else if i = 6 then r input_at else if i = 7 then r output_at else r names_at);
define area_size (room_size:num -> num) (r:num -> num) n i =
  (if i < 4 then room_size i else if i = 4 then 4096 else if i = 5 then n else if i = 6 then r input_size else if i = 7 then r output_size else r names_size);
define well_started (room:num -> num) (room_size:num -> num) n (R:num -> bool) (W:num -> bool) (r:num -> num) h =
  ((!i. i < 9 ==> buffer (area_at room r i) (area_size room_size r n i) h) /\
    (!i j. i < j ==> j < 9 ==> separate (area_at room r i) (area_size room_size r n i) (area_at room r j) (area_size room_size r n j)) /\
    (!i. i < 6 ==> permits R (area_at room r i) (area_size room_size r n i)) /\
    (!i. i < 5 ==> permits W (area_at room r i) (area_size room_size r n i)) /\
    MOD (r stack_end) 16 = 0 /\ 4096 <= r stack_end /\ arguments_right r h n /\ r bytes_read = 0 /\ r rooms_made = 0 /\ r names_opened = 0 /\ r file_open = 0);

define input (r:num -> num) (h:num -> num) = (\i:num. if i < r input_size then h (r input_at + i) else 0);
define logic_word = Byte 45 (Byte 45 (Byte 108 (Byte 111 (Byte 103 (Byte 105 (Byte 99 (Byte 0 End)))))));
define hide_word = Byte 45 (Byte 45 (Byte 104 (Byte 105 (Byte 100 (Byte 101 (Byte 0 End))))));
define argument (r:num -> num) h i = load 8 h (r stack_end + 8 * (i + 1));
define names_are_arguments (r:num -> num) h =
  (?k e. load 8 h (r stack_end) = k + 3 /\ loaded logic_word h (argument r h 1) /\
    (!i. i < k + 3 ==> argument r h i <= e i /\ h (e i) = 0 /\ (!x. argument r h i <= x ==> x < e i ==> ~(h x = 0))) /\
    (!i. i < k + 2 ==> argument r h (i + 1) = e i + 1) /\
    (!i. 2 <= i ==> i < k + 3 ==> ~(loaded hide_word h (argument r h i))) /\
    argument r h 2 + r names_size = e (k + 2) + 1 /\
    (!j. j < r names_size ==> h (r names_at + j) = h (argument r h 2 + j)));
primrec ends_well:
  (!u z c q (g:num -> num) nf vf (r:num -> num) (h:num -> num).
    ends_well (Mach u z c q g nf vf) r h <=>
      rings 0 g q /\ u call_number = 94 /\
      (MOD (u result) 256 = 0 ==> 17008 <= u bytes_read /\ u bytes_read <= r input_size /\ sha256 (input r h) 17008 logic_words /\
        (!x. 17008 <= x ==> x < u bytes_read ==> theorem_line (input r h) x ==> line_holds (input r h) 17008 x) /\
        (names_are_arguments r h ==> u file_open = 0 /\ u names_opened = r names_size)));

define a_room_fits (room:num -> num) (room_size:num -> num) R W (r:num -> num) h =
  (calls_allowed R W r h /\ (map_asked r ==> r 1 = room_size (r rooms_made) /\ room (r rooms_made) < 18446744073709547521 /\ permits W (room (r rooms_made)) (r 1)));

define process image =
  ((!room room_size n R W (r:num -> num) z c p (h:num -> num) nf vf.
    aligned p ==> loaded image h p ==> p + extent image < WORD ==> untouched W p (p + extent image) ==> readable_image R p image ==>
    well_started room room_size n R W r h ==>
    obeys 0 calls_allowed (system_answers room room_size) linux_answer R W (Mach r z c p h nf vf) (\t. ends_well t r h)) /\
  (?room room_size n r h. well_started room room_size n (\i. T) (\i. T) r h /\ names_are_arguments r h) /\
  (!room room_size. answerable (a_room_fits room room_size) (system_answers room room_size) linux_answer));
