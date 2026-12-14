import hashlib
import re
import struct
from functools import lru_cache


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def branch(word, pc):
    if word >> 26 == 0b000101:
        bits, shift, kind = 26, 0, "b"
    elif word & 0xFF000010 == 0x54000000:
        bits, shift, kind = 19, 5, "cond"
    elif word & 0x7F000000 == 0x34000000:
        bits, shift, kind = 19, 5, "zero"
    else:
        return None
    mask = (1 << bits) - 1
    disp = (word >> shift) & mask
    if disp >> (bits - 1):
        disp -= 1 << bits
    return kind, pc + disp, word & ~(mask << shift)


def paths(code, cut, allow_return=False):
    active = set()

    @lru_cache(None)
    def costs(pc):
        require(0 <= pc < len(code) and pc not in active, "invalid loop edge")
        active.add(pc)
        ins = code[pc]
        link = branch(ins, pc)
        if ins == 0xD65F03C0:
            nexts = [None]
        elif link is None:
            nexts = [pc + 1]
        else:
            nexts = [link[1]]
            if link[0] != "b":
                nexts.append(pc + 1)
        result = {}
        for dest in nexts:
            found = {dest: 0} if dest in (cut, None) else costs(dest)
            for end, n in found.items():
                result[end] = max(result.get(end, 0), n + 1)
        active.remove(pc)
        return result

    entrance = {cut: 0} if cut == 0 else costs(0)
    loop = costs(cut)
    require(cut in entrance and (allow_return or None not in entrance) and loop.keys() == {cut, None},
            "missing entry, loop or exit")
    return dict(entry=max(entrance.values()), cycle=loop[cut], exit=loop[None])


def decode(item, digest, size):
    raw = bytes.fromhex(item["bytes"])
    require(hashlib.sha256(raw).hexdigest() == digest and len(raw) == size and 4 <= size <= 2048
            and size % 4 == 0, "wrong loop image")
    return [w for w, in struct.iter_unpack("<I", raw)]


def check_steps(item, profile):
    entry = profile["entry"]
    rate = max(profile["cycle"], profile["exit"])
    m = re.fullmatch(rf"\(\({entry} \+ {rate}\) \+ \({rate} \* (.+)\)\)", item["bound"])
    require(m is not None, "bound differs from linked paths")
    return m[1]


def compare_loop(left, right, before, after):
    require(len(before) == len(after), "code size changed")
    jumps = {pc: op for pc, word in enumerate(before) if (op := branch(word, pc)) is not None}
    back = [pc for pc, op in jumps.items() if op[1] <= pc]
    require(len(back) == 1, "expected one latch")
    tail = back[0]
    kind, head, _ = jumps[tail]
    require(kind == "b" and 0 <= head < tail - 2 and tail + 1 < len(before)
            and before[head] & 0xFFE0FC1F == 0xEB00001F, "bad comparison or backedge")
    guard = jumps.get(head + 1)
    require(guard is not None and guard[:2] == ("cond", tail + 1)
            and guard[2] in (0x54000002, 0x54000003), "wrong guard")
    require(branch(after[head], head) == ("b", tail - 1, 0x14000000)
            and after[tail - 1] == before[head]
            and branch(after[tail], tail) == ("cond", head + 1, guard[2] ^ 1), "wrong loop entry or continuation")
    require(before[:head] == after[:head] and before[tail + 1:] == after[tail + 1:], "different code outside loop")
    for pc, op in jumps.items():
        require(0 <= op[1] < len(before) and op[1] != head + 1
                and (not head + 2 <= op[1] <= tail or head + 2 <= pc < tail), "jump enters loop body")
    for pc in range(head + 2, tail):
        if pc not in jumps:
            require(after[pc - 1] == before[pc], "loop body differs")
        else:
            kind, target, fixed = jumps[pc]
            expected = target if target > tail else target - 1
            require(branch(after[pc - 1], pc - 1) == (kind, expected, fixed), "wrong relocated loop branch")
    old = paths(before, head)
    new = paths(after, tail - 1)
    require(old["entry"] + 1 == new["entry"] and old["cycle"] == new["cycle"] + 1
            and old["exit"] == new["exit"] and new["exit"] <= new["cycle"], "wrong loop cost")
    measure = check_steps(left, old)
    require(measure == check_steps(right, new), "changed loop measure")
    return dict(before=old, after=new, measure=measure)


def compare_images(modes, selected):
    profiles = {}
    for name in sorted(selected):
        runs = [modes[key] for key in ("integer", "rotated")]
        snapshots = [r["loops"][name] for r in runs]
        code = [decode(item, run["exports"][name]["function_sha256"], run["sizes"][name])
                for item, run in zip(snapshots, runs)]
        profiles[name] = compare_loop(*snapshots, *code)
    return profiles


def fold_exits(code):
    jumps = {i: link for i, word in enumerate(code) if (link := branch(word, i))}
    require(all(0 <= target < len(code) for _, target, _ in jumps.values()), "jump leaves function")
    back = [(target, i) for i, (_, target, _) in jumps.items() if target <= i]
    require(len(back) == 1, "expected one loop with an exit")
    head, tail = back[0]
    require(jumps[tail][0] == "b" and head < tail, "wrong exit loop latch")
    users = {target for _, target, _ in jumps.values()}
    remove = set()
    for i in range(head, tail - 1):
        if jumps.get(i) != ("cond", i + 2, 0x54000001) or i + 1 in users:
            continue
        skip = jumps.get(i + 1)
        if skip and skip[0] == "b" and skip[1] > tail:
            jumps[i] = ("cond", skip[1], 0x54000000)
            remove.add(i + 1)
    require(remove, "no private exit to fold")
    positions = {i: k for k, i in enumerate(i for i in range(len(code)) if i not in remove)}
    out = []
    for pc in positions:
        if pc not in jumps:
            out.append(code[pc])
            continue
        kind, destination, fixed = jumps[pc]
        require(destination in positions, "jump enters removed code")
        offset = positions[destination] - positions[pc]
        bits, shift = (26, 0) if kind == "b" else (19, 5)
        word = fixed | (offset & ((1 << bits) - 1)) << shift
        require(branch(word, len(out)) == (kind, positions[destination], fixed), "bad jump displacement")
        out.append(word)
    return out, head, len(remove)


def compare_exits(left, right):
    before, after = [decode(row, row["sha256"], row["size"]) for row in (left, right)]
    folded, head, count = fold_exits(before)
    old = paths(before, head, allow_return=True)
    middle = paths(folded, head, allow_return=True)
    measure = check_steps(left, old)
    if folded == after:
        current = middle
        require(measure == check_steps(right, current), "exit measure changed")
    else:
        cost = max(middle["cycle"], middle["exit"])
        bound = f"(({middle['entry']} + {cost}) + ({cost} * {measure}))"
        current = compare_loop(dict(bound=bound), right, folded, after)["after"]
    require(len(before) == len(after) + count and current["exit"] <= old["exit"]
            and current["cycle"] <= old["cycle"], "longer exit path")
    return dict(before=old, after=current, measure=measure, removed=count)


EXIT_FUNCTIONS = dict.fromkeys(("find_byte", "find_word", "first_zero", "find_from", "common_prefix", "first_ge"), "scanlib")
EXIT_FUNCTIONS.update(clear_until="bufferlib", copy_until="bufferlib")


def exit_profiles(entries):
    require(entries.keys() == EXIT_FUNCTIONS.keys(), "missing loop exit coverage")
    out = {}
    common = {"main_face", "main_shape", "vocab_digits"}
    core = common | {"main_body", "main_code", "main_facts", "program"}
    for name, record in entries.items():
        require(record.keys() == {"integer", "loop", "driver"}, "missing proof path")
        before, after, driver = (record[k] for k in ("integer", "loop", "driver"))
        stable = name in {"common_prefix", "first_ge"}
        for mode, row in record.items():
            decode(row, row["sha256"], row["size"])
            keys = core if mode == "driver" else core | {"main_steps"}
            require(row["proofs"].keys() == keys and all(re.fullmatch("[0-9a-f]{64}", v) for v in row["proofs"].values()),
                    "missing exit proof")
            rules = [] if stable or mode == "integer" else ["branchops", "branchsteps"] if mode == "driver" else ["branchops"]
            require(row["rules"] == rules, "wrong branch dependencies")
        require(before["source"] == after["source"] == driver["source"]
                and after["bytes"] == driver["bytes"] and driver["bound"] is None
                and all(after["proofs"][k] == driver["proofs"][k] for k in common)
                and after["proofs"]["main_body"] != driver["proofs"]["main_body"],
                "inconsistent exit proofs")
        if stable:
            require(before == after, "unrelated exit changed")
            continue
        require({k for k, h in before["proofs"].items() if h == after["proofs"][k]} == common,
                "wrong invalidation for a shorter exit")
        out[name] = compare_exits(before, after)
        require(out[name]["removed"] == 1, "unexpected exit count")
    return out
