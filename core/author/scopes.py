from author import bookends
from verify import Rejected


def target(platform):
    if platform == "linux":
        return "8 222 34 215 0 linux_page_answer"
    if platform == "macos":
        return "16 197 4098 73 16 macos_page_answer"
    raise Rejected("unsupported platform for a page frame")


def layers(platform, layout, pairs):
    _, start, _, stop, _ = bookends.boundaries(layout)
    fence = layout.outgoing + 24 + 8 * (layout.inputs + len(layout.mappings))
    slot = fence
    both = "T" if layout.value else "F"
    enter = r"(\entry. entry)"
    leave = r"(\effect. effect)"
    fixed = f"{target(platform)} {layout.frame} {layout.outgoing}"

    def claim():
        return (
            f"scope_chain {fixed} {slot} {start} {stop} {fence} "
            f"{call} {cleanup} {enter} {leave}"
        )

    call, cleanup = start, stop
    yield claim(), "apply scope_alone"
    for pair in pairs:
        load, take, back, free = pair.initial, pair.take, pair.final, pair.free
        if (
            free.slot + 8 != slot
            or take.at + take.span(platform) + 4 != start
            or stop != back.at
            or free.status != layout.outgoing + 8
        ):
            raise Rejected("the nested page operations do not meet at the frame slots")
        slot = free.slot
        store = start - 4
        start = load.at
        stop = free.at + free.span(platform)
        stack = "T" if load.stack else "F"
        cap = (1 << 63) // take.width
        shape = f"{stack} {load.value} {take.width} {cap} {slot}"
        enter = f"(scope_inputs {shape} {enter})"
        leave = f"(scope_outputs {both} {shape} {layout.outgoing} {leave})"
        tail = free.gate + (16 if platform == "linux" else 12)
        arguments = (
            take.at,
            take.gate,
            take.span(platform),
            free.at,
            free.gate,
            tail,
            free.span(platform),
            store,
            back.at,
        )
        parameters = " ".join(f'"{number}"' for number in arguments)
        yield (
            claim(),
            f"""apply scope_front {parameters}
    {{ simp }} {{ apply {platform}_map_answers }}
    {{ arith }} {{ arith }} {{ arith }} {{ arith }}
    {{ assumption }} {bookends.aligned(store)}
    {{ unfold_at paired{load.at} [{platform}_pages_def]; simp; assumption }}
    {{ arith }} {{ simp [frame_count_def] }}
    {{ simp; assumption }}""",
        )
    first, _, _, _, finish = bookends.boundaries(layout)
    if (slot, start, stop) != (layout.outgoing + 24 + 8 * layout.inputs, first, finish):
        raise Rejected("the page operations do not start and finish at the frame edges")


def demand(platform, layout, image="image"):
    _, _, resume, _, _ = bookends.boundaries(layout)
    slot = layout.outgoing + 24 + 8 * layout.inputs
    fence = slot + len(layout.mappings) * 8
    both = "T" if layout.value else "F"
    enter = r"(\entry. entry)"
    leave = r"(\effect. effect)"
    for row in reversed(layout.mappings):
        stack = "T" if row.operand == "stack" else "F"
        shape = f"{stack} {row.count} {row.width} {(1 << 63) // row.width} {row.slot}"
        enter = f"(scope_inputs {shape} {enter})"
        leave = f"(scope_outputs {both} {shape} {layout.outgoing} {leave})"
    return (
        f"page_wrapper {target(platform)} {layout.frame} {layout.outgoing} "
        f"{layout.inputs} {both} {slot} {fence} {layout.wrapper} {resume} "
        f"{enter} {leave} {image}"
    )


def prove(platform, layout, pairs):
    steps = []
    for index, (goal, rules) in enumerate(layers(platform, layout, pairs)):
        steps.append(f'  have chain{index} "{goal} emitted"')
        steps.append("  { " + rules + " }")
    first, start, _, stop, last = bookends.boundaries(layout)
    expected = demand(platform, layout, "emitted")
    steps.append(f'  have framed_call "{expected}"')
    steps.append(
        f'  {{ apply page_wrap "{first}" "{start}" "{stop}" "{last}" >> assumption }}'
    )
    return "\n".join(steps)
