import re

REFUSALS = {
    "block": "(0, FAILED, 0, 0, 0, size, 0, 0)",
    "check_first": "(FAILED, 0)",
    "check_next": "(FAILED, 0)",
    "check_on": "(FAILED, 0)",
    "check_part": "(1, 1, text.len())",
    "check_parts": "(FAILED, 0)",
    "drop_part": "false",
    "end_file": "FAILED",
    "first_tables": "false",
    "first_names": "false",
    "first_text": "(1, 0)",
    "hand_over": "1",
    "keep_part": "false",
    "known_logic": "false",
    "load": "(0, UNREAD)",
    "make_room": "false",
    "move_part": "false",
    "first_name": "(args.len(), args.len(), 0)",
    "next_file": "(args.len(), args.len())",
    "next_part": "(0, size, 0, UNREAD)",
    "note_part": "m[STATE + REPORTED] + 1",
    "one_file": "(args.len(), args.len(), FAILED, 0)",
    "within": "(0, 0)",
    "read_on": "(0, size, 0, 2, upto)",
    "read_text": "(1, 0)",
    "refuse": "1",
    "refuse_after": "1",
    "report_line": "0",
    "round_part": "(0, size, 0, 0, 2, upto, 0, 0)",
    "set_file": "false",
    "set_hidden": "0",
    "set_open": "false",
    "sha_end": "1",
    "show_first": "1",
    "show_names": "1",
    "show_total": "1",
    "start_with": "(args.len(), args.len(), FAILED, 0)",
    "stopped": "FAILED",
    "take_back": "false",
    "take_part": "(1, 1, text.len())",
    "trace_check": "(0, 1)",
    "trace_forget": "false",
    "trace_names": "false",
    "trace_read": "(0, 1)",
    "turn_part": "(1, 1, text.len())",
    "undo_store": "false",
    "usage": "FAILED",
    "why_table": "(1, 1)",
    "why_text": "1",
    "words_good": "false",
    "wrap_up": "(0, 0, 0)",
}
STARTS = {"trace_forget"}
ROOMS = "out: &mut [u8], m: &mut [u32], text: &mut [u8], told: &mut [u32]"
HELD = ROOMS + ", held: &mut [u32], s: usize"
PLAIN = ROOMS + ", s: usize, t: usize"
ARGS = "args: &[u8], " + PLAIN
PATH = "out[0..32]"
REST = "out[32..]"
CALLS = {
    "undo_store": (HELD, 1, "m[0..64], m[64..128], m[128..192], m[192..], held, s, s"),
    "report_line": (PLAIN, 1, "m, s, t"),
    "why_text": (PLAIN, 1, "text, s, m, t"),
    "why_table": (PLAIN, 2, "m, m, m, s"),
    "known_logic": (PLAIN, 1, "text, m, out"),
    "read_text": (HELD, 2, "m, text, 0"),
    "take_back": (HELD, 1, "m, held, s, s, s, s"),
    "within": (PLAIN, 2, "m[HEAD..STORE], m[STORE..MEMO], m[MEMO..STATE], m[STATE..m.len()], s"),
    "first_end": (PLAIN, 1, "text, s"),
    "limit_of": (PLAIN, 1, "m[STATE..m.len()]"),
    "check_part": (HELD, 3, "m, text, held, s"),
    "words_good": (PLAIN, 1, "text, m[s..t], m[t..]"),
    "take_part": (HELD, 3, "m, told, text, held, s, s, s"),
    "note_part": (PLAIN, 1, "m, told, text, s, t, s"),
    "move_part": (
        PLAIN,
        1,
        "m[HEAD..STORE], m[STORE..MEMO], m[STATE..m.len()], told, t, s",
    ),
    "set_open": (PLAIN, 1, "m, told, s, t, s"),
    "set_file": (PLAIN, 1, "m, told, s, t, s"),
    "drop_part": (PLAIN, 1, "m, told, s, t"),
    "keep_part": (PLAIN, 1, "m, told, s, t, s, t"),
    "make_room": (PLAIN, 1, "m, told, s, t"),
    "turn_part": (HELD, 3, "m, told, text, held, s, s, s, s"),
    "read_on": (PLAIN, 5, "s, m, text, told, s, s, s, s, t"),
    "round_part": (HELD, 8, "s, m, text, told, held, s, s, s, s, t, t"),
    "hand_over": (PLAIN, 1, "m, told, out, s, t, z"),
    "end_file": (HELD, 1, f"s, {PATH}, m, told, text, {REST}, s, s, s, s, s, s, t"),
    "stopped": (HELD, 1, f"{PATH}, {REST}, text, s, s, s, s, s, s"),
    "wrap_up": (PLAIN, 3, "m, text, out, told, s, t, s, s, s, t"),
    "block": (HELD, 8, f"s, {PATH}, m, text, {REST}, told, held, s, s, s, s, t, t, s"),
    "check_parts": (HELD, 2, f"{PATH}, m, text, {REST}, told, held, s, t"),
    "load": (PLAIN, 2, f"{PATH}, text"),
    "first_text": (PLAIN, 2, "m, text, out"),
    "first_names": (PLAIN, 1, "m, text, s"),
    "show_first": (PLAIN, 1, f"{PATH}, m, {REST}"),
    "first_tables": (PLAIN, 1, f"m, told, {PATH}, {REST}, s"),
    "first_name": (ARGS, 3, "args"),
    "next_file": (ARGS, 2, "args, m, s, t"),
    "check_first": (PLAIN, 2, f"{PATH}, m, text, {REST}, told"),
    "check_next": (HELD, 2, f"{PATH}, m, text, {REST}, told, held, s"),
    "check_on": (HELD, 2, f"{PATH}, m, text, {REST}, told, held, s"),
    "between": (PLAIN, 1, "m, told, s, t, s"),
    "start_with": (ARGS, 4, "args, m, text, out, told, s, t"),
    "one_file": (ARGS, 4, "args, m, text, out, told[0..500], told[500..], s, t, s"),
    "holrecords": None,
}
ENTRIES = {
    "checker_shell": ("write_everything", "hash_everything", "read_arguments"),
    "forget_store": ("forget_store",),
    "undo_store": ("undo_whole",),
    "window_text": ("two_parts",),
}
WHOLE = "trace_read", "trace_names", "trace_begin", "term_derive", "term_admit"
READ = "    let (got, bad) = read_all(0, text);\n"


def place(texts, name):
    for file, text in texts.items():
        found = re.search(rf"^(?:pub )?fn {name}\(.*?^\}}\n", text, re.M | re.S)
        if found:
            return file, found
    raise KeyError(name)


def bodies(texts):
    found = {}
    for text in texts.values():
        for name, rest in re.findall(
            r"^(?:pub )?fn (\w+)(\(.*?^\}\n)", text, re.M | re.S
        ):
            found[name] = rest.split("{\n", 1)[1]
    return found


def called(texts, names, stops=()):
    made, found, wait = bodies(texts), set(), list(names)
    while wait:
        name = wait.pop()
        if name not in found:
            found.add(name)
            if name in names or name not in stops:
                wait += set(re.findall(r"\b(\w+)\(", made[name])) & set(made)
    return found


def alone(texts, name):
    file, made = place(texts, name)[0], dict(texts)
    for other in sorted(called(texts, [name], REFUSALS) & set(REFUSALS) - {name}):
        home, item = place(made, other)
        top, body = item[0].split("\n{\n", 1)
        lead = READ if (name, other) == ("holrecords", "start_with") else ""
        if other in STARTS:
            lead = body[: body.index("\n    }\n") + 7]
        small = f"{top}\n{{\n{lead}    return {REFUSALS[other]};\n}}\n"
        made[home] = made[home].replace(item[0], small)
    if CALLS.get(name) is None:
        return file, made, name
    rooms, count, given = CALLS[name]
    reads = "use files;" in made[file]
    names = ", ".join(f"r{i}" for i in range(count))
    names = f"({names})" if count > 1 else names
    made[file] += (
        f"\npub fn probe({rooms}) -> usize{' with io' if reads else ''}\n    stack 4096\n{{\n    let z = 1;\n"
        "    if z == 2 {\n        if out.len() < 64 || told.len() < 1000 || s > t || t > m.len() { return 0; }\n"
        f"        let {names} = {name}({given});\n    }}\n{READ if reads else ''}    return 0;\n}}\n"
    )
    if "t: usize" not in rooms:
        made[file] = made[file].replace(
            "|| s > t || t > m.len() { return 0; }\n",
            "{ return 0; }\n        let t = s;\n",
        )
    return file, made, "probe"
