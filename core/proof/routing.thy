define routes slot (zero:bytes -> bool) (other:bytes -> bool) image =
  (?a. zero a) /\ (?b. other b) /\
  (!ia ea ib eb.
    (!a. zero a ==> conforms ia ea a) ==>
    (!b. other b ==> conforms ib eb b) ==>
    conforms (\R W r h. if r slot = 0 then ia R W r h else ib R W r h)
      (\r h t. if r slot = 0 then ea r h t else eb r h t) image);
