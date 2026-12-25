primrec item:
  (!i. item End i = 0) /\
  (!w rest i. item (Byte w rest) i = (if i = 0 then w else item rest (DIFF i 1)));
define first_words = item (Byte 1779033703 (Byte 3144134277 (Byte 1013904242 (Byte 2773480762 (Byte 1359893119 (Byte 2600822924 (Byte 528734635 (Byte 1541459225 End))))))));
define round_words = item
  (Byte 1116352408 (Byte 1899447441 (Byte 3049323471 (Byte 3921009573 (Byte 961987163 (Byte 1508970993 (Byte 2453635748 (Byte 2870763221
  (Byte 3624381080 (Byte 310598401 (Byte 607225278 (Byte 1426881987 (Byte 1925078388 (Byte 2162078206 (Byte 2614888103 (Byte 3248222580
  (Byte 3835390401 (Byte 4022224774 (Byte 264347078 (Byte 604807628 (Byte 770255983 (Byte 1249150122 (Byte 1555081692 (Byte 1996064986
  (Byte 2554220882 (Byte 2821834349 (Byte 2952996808 (Byte 3210313671 (Byte 3336571891 (Byte 3584528711 (Byte 113926993 (Byte 338241895
  (Byte 666307205 (Byte 773529912 (Byte 1294757372 (Byte 1396182291 (Byte 1695183700 (Byte 1986661051 (Byte 2177026350 (Byte 2456956037
  (Byte 2730485921 (Byte 2820302411 (Byte 3259730800 (Byte 3345764771 (Byte 3516065817 (Byte 3600352804 (Byte 4094571909 (Byte 275423344
  (Byte 430227734 (Byte 506948616 (Byte 659060556 (Byte 883997877 (Byte 958139571 (Byte 1322822218 (Byte 1537002063 (Byte 1747873779
  (Byte 1955562222 (Byte 2024104815 (Byte 2227730452 (Byte 2361852424 (Byte 2428436474 (Byte 2756734187 (Byte 3204031479 (Byte 3329325298 End))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
define logic_words = item (Byte 1756624474 (Byte 2222065586 (Byte 3015526114 (Byte 225943155 (Byte 1417538146 (Byte 1146845708 (Byte 3551697563 (Byte 394730507 End))))))));
define low x = MOD x 4294967296;
define turned_by n x = low (BOR (DIV x (pow2 n)) (MOD (x * pow2 (DIFF 32 n)) WORD));
define large_a x = BXOR (BXOR (turned_by 2 x) (turned_by 13 x)) (turned_by 22 x);
define large_e x = BXOR (BXOR (turned_by 6 x) (turned_by 11 x)) (turned_by 25 x);
define small_far x = BXOR (BXOR (turned_by 7 x) (turned_by 18 x)) (DIV x 8);
define small_near x = BXOR (BXOR (turned_by 17 x) (turned_by 19 x)) (DIV x 1024);
define choice e f g = BXOR g (BAND e (BXOR f g));
define majority a b c = BOR (BAND a b) (BAND c (BOR a b));
define blocks n = DIV (n + 8) 64 + 1;
define padded (f:num -> num) n i =
  (if i < n then f i else if i = n then 128 else if i + 8 < blocks n * 64 then 0
    else MOD (DIV (n * 8) (pow2 (DIFF (DIFF (blocks n * 64) 1) i * 8))) 256);
define word_of (f:num -> num) i = f i * 16777216 + f (i + 1) * 65536 + f (i + 2) * 256 + f (i + 3);
define first_sum (s:num -> num) k w = s 7 + large_e (s 4) + choice (s 4) (s 5) (s 6) + k + w;
define second_sum (s:num -> num) = large_a (s 0) + majority (s 0) (s 1) (s 2);
define sha256 (f:num -> num) n (hash:num -> num) =
  (?(w:num -> num -> num) (s:num -> num -> num -> num) (c:num -> num -> num).
    (!b i. i < 16 ==> w b i = word_of (padded f n) (b * 64 + i * 4)) /\
    (!b i. 16 <= i ==> i < 64 ==>
      w b i = low (w b (DIFF i 16) + small_far (w b (DIFF i 15)) + w b (DIFF i 7) + small_near (w b (DIFF i 2)))) /\
    (!j. j < 8 ==> c 0 j = first_words j) /\
    (!b j. j < 8 ==> s b 0 j = c b j) /\
    (!b t j. t < 64 ==> j < 8 ==>
      s b (t + 1) j = (if j = 0 then low (first_sum (s b t) (round_words t) (w b t) + second_sum (s b t))
        else if j = 4 then low (s b t 3 + first_sum (s b t) (round_words t) (w b t)) else s b t (DIFF j 1))) /\
    (!b j. j < 8 ==> c (b + 1) j = low (c b j + s b 64 j)) /\
    (!j. j < 8 ==> hash j = c (blocks n) j));
