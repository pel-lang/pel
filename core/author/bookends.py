from verify import Rejected


def boundaries(layout):
    n, frame, out = layout.inputs, layout.frame, layout.outgoing
    if not layout.mappings or not 0 <= n <= 12:
        raise Rejected(
            "frame effects require a page layout with up to 12 direct inputs"
        )
    if frame % 16 or out % 8 or out < 0 or not out + 24 + 8 * n <= frame <= 4080:
        raise Rejected(
            "expected one aligned frame with room for the link, result and inputs"
        )
    first, last = layout.mappings[0], layout.mappings[-1]
    start = last.store + 4
    resume = start + 4 * (n + 1)
    span = 8 if layout.value else 4
    leave = first.failure + span
    if (
        first.load != 8 + 4 * n
        or last.cleanup != resume + span
        or layout.wrapper != leave + 12 + span
        or not first.load <= start < last.cleanup <= leave
        or start % 4
        or leave % 4
    ):
        raise Rejected("the entry, call or return offsets disagree with the frame")
    return first.load, start, resume, last.cleanup, leave


def predicates(layout, image="image"):
    stop, start, resume, cleanup, leave = boundaries(layout)
    frame = f"{layout.frame} {layout.outgoing}"
    both = "T" if layout.value else "F"
    return (
        f"frame_in {layout.inputs} {frame} {stop} {image}",
        f"frame_call {layout.inputs} {frame} {start} {layout.wrapper} {resume} {image}",
        f"frame_result {both} {frame} {resume} {cleanup} {image}",
        f"frame_return {both} {frame} {leave} {image}",
    )


def aligned(offset):
    return f'{{ unfold [aligned_def]; exists "{offset // 4}"; arith }}'


def prove(layout):
    entered, called, resulted, left = predicates(layout, "emitted")
    _, start, resume, cleanup, leave = boundaries(layout)
    off = layout.wrapper - resume + 4
    loads = f"stack_call {off}"
    save_steps = []
    load_steps = []
    for i in range(layout.inputs):
        slot = layout.outgoing + 24 + 8 * i
        loads = f"stack_load {i} {slot} ({loads})"
        save_steps.append(
            f'apply frame_saves_step "{i + 1}" {{ arith }} {{ arith }} {{ arith }}'
        )
        load_steps.append("apply frame_reads_step { arith } { arith } { arith }")
    saves = "stack_next"
    for i in reversed(range(layout.inputs)):
        saves = f"stack_store {i} {layout.outgoing + 24 + 8 * i} ({saves})"
    save = "\n      ".join([*save_steps, "apply frame_saves_end"])
    load = "\n      ".join([*load_steps, "apply frame_reads_end"])
    return f"""  have entered "{entered}"
  {{ apply frame_in_intro "{saves}"
    {{ arith }} {{ arith }} {{ arith }}
    {{ {save} }}
    {{ apply checked0 }} }}
  have called "{called}"
  {{ apply frame_call_intro "{resume - start}" "{off}" "{loads}"
    {{ arith }} {{ arith }} {aligned(start)}
    {{ arith }} {{ arith }} {{ rewrite [total]; arith }}
    {{ {load} }}
    {{ apply checked{start} }} }}
  have resulted "{resulted}"
  {{ apply frame_result_intro "{cleanup - resume}"
    {{ arith }} {aligned(resume)} {{ simp }}
    {{ simp >> {{ apply checked{resume} }} }} }}
  have left "{left}"
  {{ apply frame_return_intro "{layout.wrapper - leave}"
    {{ arith }} {aligned(leave)}
    {{ simp >> {{ apply checked{leave} }} }} }}"""
