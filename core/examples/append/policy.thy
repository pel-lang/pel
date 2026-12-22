primrec answer_word:
  (!q z c p m nf vf. answer_word (Mach q z c p m nf vf) = q 0);


define append_input (r:num -> num) =
  r 0 < 5 /\ r 1 < 4 /\ r 2 < WORD /\ r 4 < WORD /\ 0 < r 4 /\ r 3 <= r 4;

inductive history:
  (!(image:bytes) tail total. history image tail total 0 0 F (tail = 0) F) /\
  (!image R W (r:num -> num) z c p h nf vf t before trimmed clean durable k.
      history image (r 2) (r 4) (r 0) before trimmed clean durable ==>
      invocation image R W r z c p h nf vf t ==>
      append_input r ==>
      r 3 = before + k ==>
      (0 < k <=> r 0 = 3 /\ r 1 = 1) ==>
      history image (r 2) (r 4) (answer_word t) (r 3)
        (trimmed \/ (r 0 = 1 /\ r 1 = 1))
        (clean \/ (trimmed /\ r 0 = 2 /\ r 1 = 1))
        (clean /\ r 0 = 4 /\ r 1 = 1 /\ before = r 4));

define policy image =
  conforms (\R W r h. append_input r) (\r h t. ?v m. observed t 16 r v m) image /\
  (!tail total sent trimmed clean durable.
    history image tail total 3 sent trimmed clean durable ==> clean /\ sent < total) /\
  (!tail total sent trimmed clean durable.
    history image tail total 5 sent trimmed clean durable ==> sent = total /\ durable);
