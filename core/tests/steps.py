import re
import sys
from pathlib import Path

ENTER = {
    "cache_drop",
    "kind_finish",
    "kind_log",
    "kind_log_cut",
    "note_group",
    "set_note",
    "sorted_enter",
    "stream_note",
    "take_enter",
}
WITHIN = {"list_come": "list_fill", "sorted_come": "sorted_single"}
ASK = "pool_take"
MAY_FAIL = {"row_unite", "sorted_side", "table_fold", "table_grow"}
COMMANDS = {
    "claims_run",
    "consumer_add",
    "group_ack",
    "group_again",
    "group_batch",
    "group_erase",
    "group_make",
    "container_copy",
    "desk_copy",
    "kind_finish",
    "mix_finish",
    "rename_kind",
    "set_mix",
    "set_move",
    "sort_store",
    "sorted_store",
    "list_come",
    "list_drop",
    "list_fill",
    "list_first",
    "list_pop",
    "list_push",
    "list_range",
    "list_wait",
    "set_add",
    "set_drop",
    "set_one",
    "set_pop",
    "set_pop_all",
    "sorted_change",
    "sorted_come",
    "sorted_count",
    "sorted_drop",
    "sorted_pop",
    "sorted_pop_first",
    "sorted_single",
    "sorted_wait",
    "stream_add",
    "stream_once",
}


def functions(folder, first):
    files, waiting, found = set(), [first], {}
    while waiting:
        name = waiting.pop()
        if name in files:
            continue
        files.add(name)
        path = folder / f"{name}.pel"
        if not path.exists():
            continue
        text = path.read_text()
        waiting += re.findall(r"^use (\w+);", text, re.M)
        for part in re.split(r"^(?=(?:pub )?(?:inline )?fn )", text, flags=re.M)[1:]:
            head, _, body = part.partition("\n{" if "\n{" in part else "{")
            found[re.search(r"fn (\w+)", head)[1]] = body.split("\n}\n")[0]
    return found


def calls(body):
    return set(re.findall(r"\b(\w+)\(", body))


def way(bodies, name, seen):
    if name == ASK:
        return [name]
    if name in seen or name in MAY_FAIL or name not in bodies:
        return None
    seen.add(name)
    for x in sorted(calls(bodies[name])):
        rest = way(bodies, x, seen)
        if rest:
            return [name, *rest]
    return None


def after(name, body):
    words = re.finditer(r"\b(\w+)\(", body)
    if name in WITHIN:
        return [x.end() for x in words if x[1] == WITHIN[name]][-1:]
    return [x.end() for x in words if x[1] in ENTER][:1]


def faults(bodies):
    told = []
    for name in sorted(COMMANDS):
        entry = after(name, bodies[name])
        if not entry:
            told.append((name, "no entry"))
            continue
        for x in sorted(calls(bodies[name][entry[0] :])):
            found = way(bodies, x, set())
            if found:
                told.append((name, *found))
    return told


def main(folder):
    bodies = functions(Path(folder), "serve")
    told = faults(bodies)
    assert not told, told
    for name in sorted(COMMANDS):
        body = bodies[name]
        at = body.index(";", after(name, body)[0]) + 1
        worse = body[:at] + "\n    text_far(p, v);" + body[at:]
        assert faults({**bodies, name: worse}), (name, "a wrong order passes")
    print(len(COMMANDS), "commands take nothing after their entry")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "core/examples")
