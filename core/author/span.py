def execution(prefix, size, length, output, *, checked=False, except_register=None):
    index = 8 if checked else 7
    p = prefix
    n = length
    except_register = output if except_register is None else except_register
    return rf"""
theorem {p}enter_span: !p R W (r:num -> num) z c h nf vf len{n}.
  aligned p ==> loaded {p}active_span h p ==> p + {size} < WORD ==>
  untouched W p (p + {size}) ==> {p}admitted R W ({p}input_registers r len{n}) h ==>
  ?t. reaches (within p (p + {size}) (fetch h)) R W (Mach r z c p h nf vf) t /\
      runs R W (Mach r z c p h nf vf) t /\ {p}window_end p ({p}input_registers r len{n}) h t
proof
  intro
  have equal "{p}containing = {p}active_span"
    {{ simp [{p}containing_def, {p}before_span_def, {p}after_span_def, {p}active_span_def, join_def] }}
  note execute {p}checked_slice
  unfold_at execute [{p}sliced_def, {p}active_span_size, add_zero, equal]
  apply h{index} >> assumption
qed

theorem {p}execute_span: !p R W (r:num -> num) z c h nf vf len{n}.
  aligned p ==> loaded {p}active_span h p ==> p + {size} < WORD ==>
  untouched W p (p + {size}) ==> {p}admitted R W ({p}input_registers r len{n}) h ==>
  ?u y g n o. span {except_register} p (p + {size}) R W r z c h nf vf u y g n o /\
               {p}agreed ({p}input_registers r len{n}) h (u {output}) h
proof
  intro
  use {p}enter_span "p" "R" "W" "r" "z" "c" "h" "nf" "vf" "len{n}"
  use mach_cases "t"; unfold_at h8 [h9, {p}window_end_def, {p}window_at_def]
  unfold_at h6 [h9, h8, h11]; unfold_at h7 [h9, h8, h11]
  exists "x0" "x1" "x2" "x5" "x6"; split
  {{ unfold [span_def]; conjs {{ assumption }} {{ assumption }}; intro
    have same "{p}input_registers r len{n} i = r i"
      {{ simp [{p}input_registers_def, UPDATE_def] >> {{ ifs >> {{ arith | simp }} }} }}
    have kept "x0 i = {p}input_registers r len{n} i" {{ apply h12 >> assumption }}
    rewrite [kept, same] }}
  rewrite [h10]; assumption
qed
"""
