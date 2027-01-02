from itertools import chain, permutations

import component
from author import discover, window
from verify import Rejected


SCALES = {"&[u8]": 0, "&[u16]": 1, "&[u32]": 2, "&[u64]": 3}


def _input(register):
    return register < 16 or 19 <= register <= 28


def _target(index, word):
    if word & 0xFC000000 == 0x14000000:
        return index + ((word & 0x3FFFFFF) ^ 0x2000000) - 0x2000000
    return None


def _loops(words):
    for back, word in enumerate(words):
        head = _target(back, word)
        if head is None or not 1 <= head < back - 1 or back - head >= 127:
            continue
        test = words[head]
        if test & 0xFFE0FC1F == 0xEB00001F:
            exit_test = words[head + 1]
            if exit_test & 0xFF000010 != 0x54000000 or exit_test & 15 not in (0, 2, 9):
                continue
            guard = {test >> 5 & 31, test >> 16 & 31}
            if len(guard) != 2:
                continue
            first = head + 2
        elif test & 0xFF000000 == 0xB4000000:
            exit_test, guard, first = test, {test & 31}, head + 1
        else:
            continue
        if all(map(_input, guard)) and exit_test >> 5 & 0x7FFFF == back + 2 - first:
            yield head, guard, first, back


def _initial(words, head, live, carried):
    assignments = {}
    advanced = False
    for start in range(head - 1, max(-1, head - 9), -1):
        word = words[start]
        dest = word & 31
        if dest >= 16 or dest not in live or dest in assignments:
            return None
        if word & 0x7FFFFFE0 == 0x52800000:
            source = None
        elif word & 0x7FFFFFE0 == 0x52800020 and not advanced and dest in carried:
            source = None
            advanced = True
        elif word & 0xFFE0FFE0 == 0xAA0003E0:
            source = word >> 16 & 31
            if source == 31:
                source = None
            elif not _input(source):
                return None
        else:
            return None
        assignments[dest] = source
        if carried.issubset(assignments):
            origin = list(range(29))
            for dest, source in reversed(assignments.items()):
                origin[dest] = None if source is None else origin[source]
            return start, origin, advanced
    return None


def _flow(words, guard, first, back, flags, scale):
    live, written = set(guard), set()
    values = [{reg} for reg in range(29)]
    loads = []
    for word in words[first:back]:
        fields, sets_flags = discover._operands(word, flags is not None)
        reads = {word >> field & 31 for field in fields} - {31}
        dest = word & 31
        if not all(map(_input, reads)) or dest >= 16 and not (dest == 31 and sets_flags):
            return None
        live.update(reads - written)
        sources = set().union(*(values[r] for r in reads))
        if word & 0x3FE00800 == 0x1A800000:
            sources.update(flags)
        if word & 0x3A000000 == 0x38000000:
            if word & 0x3FE0EC00 != 0x38606800 or word >> 30 != scale or scale and not word & 0x1000:
                return None
            base, index = word >> 5 & 31, word >> 16 & 31
            if index == 31:
                return None
            loads.append((base, values[index]))
            sources.add("load")
        if sets_flags:
            flags = sources
        if dest != 31:
            written.add(dest)
            values[dest] = sources
    carried = written & live
    progress = carried & guard
    if not progress or any(reg not in values[reg] for reg in carried):
        return None
    used = set().union(*(values[r] for r in carried))
    if not live <= used | guard:
        return None
    if scale is None:
        return live, carried, None
    bases = {base for base, _ in loads}
    if len(bases) != 1 or bases & written or "load" not in used:
        return None
    if any(not index <= guard or not index & progress for _, index in loads):
        return None
    return live, carried, bases.pop()


def _bound(words, head, origin):
    test = words[head]
    if test & 0xFF000000 == 0xB4000000:
        return origin[test & 31]
    left, right = origin[test >> 5 & 31], origin[test >> 16 & 31]
    condition = words[head + 1] & 15
    if left is None and condition in (0, 2):
        return right
    if right is None and condition in (0, 9):
        return left
    return None


def _inputs(origin, live, bound, base, slots, view):
    inputs = {origin[r] for r in live} - {None}
    if len(inputs) != slots:
        return
    if base is not None:
        if bound is None or origin[base] is None or origin[base] == bound:
            return
        pair = (origin[base], bound)
        inputs.difference_update(pair)
    if len(inputs) <= 2:
        for order in permutations(sorted(inputs)):
            if base is not None:
                order = order[:view] + pair + order[view:]
            yield list(order)


def _outputs(words, start, end, carried, count):
    pending, used = set(carried), set()
    index = end
    for _ in range(8):
        if not 0 <= index < len(words) or start <= index < end:
            break
        word = words[index]
        if word == discover.RET:
            used.update(pending.intersection(range(count)))
            break
        if word & 0xFC000000 == 0x94000000 or word & 0xFFFFFC1F == 0xD63F0000:
            used.update(pending.intersection(range(8)))
            break
        target = _target(index, word)
        if target is not None:
            index = target
            continue
        try:
            if word & 0x1F8003E0 == 0x110003E0:
                fields = ()
            else:
                fields, _ = discover._operands(word, True)
        except Rejected:
            break
        used.update(pending.intersection(word >> field & 31 for field in fields))
        pending.discard(word & 31)
        index += 1
    choices = used if len(used) >= count else carried
    if len(choices) <= 2:
        for regs in permutations(sorted(choices), count):
            yield regs[0] if count == 1 else list(regs)


def _ranges(words, slots, view, scale, count):
    for head, guard, first, back in _loops(words):
        try:
            flow = _flow(words, guard, first, back, guard if first == head + 2 else None, scale)
        except Rejected:
            continue
        if flow is None:
            continue
        live, carried, base = flow
        initial = _initial(words, head, live, carried)
        if initial is None:
            continue
        start, origin, after_probe = initial
        if after_probe and (base is None or len(guard) != 2 or guard != carried):
            continue
        end = back + 1
        if end - start > 128:
            continue
        bound = _bound(words, head, origin)
        for inputs in _inputs(origin, live, bound, base, slots, view):
            for output in _outputs(words, start, end, carried, count):
                yield after_probe, dict(offset=4 * start, bytes=4 * (end - start), inputs=inputs, output=output)


def _handoff(words, match):
    source = match["output"]
    branch = (match["offset"] + match["bytes"]) // 4
    if not isinstance(source, int) or branch >= len(words):
        return None
    target = _target(branch, words[branch])
    if target is None or not 0 <= target < match["offset"] // 4:
        return None
    move = words[target]
    dest = move & 31
    if move & 0xFFFFFFE0 != 0xAA0003E0 | (source << 16) or dest >= 16:
        return None
    row = dict(offset=4 * target, register=dest)
    store = words[target + 1]
    if store & 0xFFC003FF == 0xF90003E0 | dest:
        if 4 * (target + 2) > match["offset"]:
            return None
        row["stack"] = 8 * (store >> 10 & 4095)
    return row


def candidates(program: bytes, page, within: str | None = None, *, handoff=False) -> tuple[list, list]:
    slots = window.parameters(page)
    views = [(i, SCALES[kind]) for i, (_, kind) in enumerate(page.parameters) if kind in SCALES]
    if len(views) > 1:
        return [], []
    view, scale = views[0] if views else (None, None)
    count = len(page.row["results"])
    names = [within] if within is not None else sorted(component.retained_names(program))
    full, tails = [], []
    budget = 4 * 1024 * 1024
    for name in names:
        if within is None and name == page.name:
            continue
        try:
            _, body = component.extract(program, name, True)
        except Rejected:
            if within is not None:
                raise
            continue
        if len(body) > 16384:
            continue
        budget -= len(body)
        if budget < 0:
            raise Rejected("limit the loop search to one symbol with --within")
        words = discover._words(body)
        matches = _ranges(words, slots, view, scale, count)
        first = next(matches, None)
        if first is None:
            continue
        try:
            placement = component.match(program, name, body)
        except Rejected:
            if within is not None:
                raise
            continue
        if page.macos and placement["platform"] != "macos-arm64":
            continue
        for after_probe, match in chain((first,), matches):
            if handoff:
                delivery = _handoff(words, match)
                if delivery is None:
                    continue
                match["handoff"] = delivery
            group = tails if after_probe else full
            group.append(dict(symbol=name, **match, program=placement["sha256"]))
            if len(full) + len(tails) > 32:
                raise Rejected("too many possible loops in the selected code")
    return full, tails


def proposals(program: bytes, page, within: str | None = None) -> list[dict]:
    return candidates(program, page, within)[0]
