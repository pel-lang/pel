from author import bookends, scopes
from verify import Rejected


def limits(layout):
    for row in layout.mappings:
        limit = dict(name=row.name, threshold=(1 << 63) // row.width)
        if row.operand == "stack":
            i, extra = divmod(row.count - layout.outgoing - 24, 8)
            if extra or not 0 <= i < layout.inputs:
                raise Rejected("the page count must come from a saved input")
            limit["register"] = i
        else:
            limit["literal"] = row.count
        yield limit


def triggers(layout):
    for limit in limits(layout):
        if "register" in limit or limit["literal"] >= limit["threshold"]:
            yield limit


def layers(layout):
    enter = r"(\entry. entry)"
    leave = r"(\effect. effect)"
    over = "F"
    both = "T" if layout.value else "F"
    yield enter, leave, over, "apply capacity_alone"
    for row, limit in zip(reversed(layout.mappings), reversed(list(limits(layout)))):
        if "register" in limit:
            i = limit["register"]
            stack = "T"
            count = f"r {i}"
            source = f'apply argument_source "{i}" >> arith'
        else:
            stack = "F"
            count = str(row.count)
            source = "apply literal_source"
        cap = limit["threshold"]
        shape = f"{stack} {row.count} {row.width} {cap} {row.slot}"
        enter = f"(scope_inputs {shape} {enter})"
        leave = f"(scope_outputs {both} {shape} {layout.outgoing} {leave})"
        step = (
            f'apply capacity_step "(\\r. {count})" "(\\r. {over})"\n'
            f"    {{ arith }} {{ arith }} {{ {source} }} {{ simp [at_capacity_def] }} {{ assumption }}"
        )
        over = f"at_capacity {cap} ({count}) \\/ {over}"
        yield enter, leave, over, step


def demand(platform, layout, image="image"):
    bookends.boundaries(layout)
    slot = layout.outgoing + 24 + 8 * layout.inputs
    both = "T" if layout.value else "F"
    _, leave, over, _ = list(layers(layout))[-1]
    return (
        f"page_capacity {scopes.target(platform)} {layout.frame} {layout.outgoing} "
        f"{layout.inputs} {both} {slot} {leave} (\\r. {over}) {image}"
    )


def prove(platform, layout):
    _, _, resume, _, _ = bookends.boundaries(layout)
    fence = layout.outgoing + 24 + 8 * (layout.inputs + len(layout.mappings))
    both = "T" if layout.value else "F"
    steps = []
    for i, (enter, leave, over, rule) in enumerate(layers(layout)):
        goal = (
            f"capacity_rule {layout.frame} {layout.outgoing} {layout.inputs} "
            f"{both} {enter} {leave} (\\r. {over})"
        )
        steps.append(f'  have bound{i} "{goal}"')
        steps.append("  { " + rule + " }")
    expected = demand(platform, layout, "emitted")
    steps.append(f'  have bounded "{expected}"')
    steps.append(
        f'  {{ apply capacity_wrap "{fence}" "{layout.wrapper}" "{resume}" "{enter}"'
        " { arith } { assumption } { assumption } }"
    )
    return "\n".join(steps)
