import json
from pathlib import Path
import runpy


CHECK = runpy.run_path(str(Path(__file__).with_name("programcheck.py")))


def decode(data):
    replies = bytearray()
    i = 0
    while i < len(data):
        length = data[i]
        if not 1 <= length <= 64:
            return bytes(replies), "invalid"
        if i + 1 == len(data):
            return bytes(replies), "incomplete"
        selector = data[i + 1]
        if selector not in (0, 10):
            return bytes(replies), "invalid"
        end = i + 2 + length
        if end > len(data):
            return bytes(replies), "incomplete"
        replies.append(data[i + 2:end].count(selector))
        i = end
    return bytes(replies), "complete"


def turns(chunks):
    data = sent = b""
    for chunk in chunks:
        data += chunk
        replies, _ = decode(data)
        if not replies.startswith(sent):
            raise ValueError("lost reply prefix")
        yield chunk, replies[len(sent):]
        sent = replies


def handoffs(image):
    active = (b"\x03\0\0xy\x02\n", b"\n\n\x01\0Z", b"\x04\n\nAB\n")
    full = (b"\x40\n" + b"\n" * 64) * 62 + b"\x01\n\n"
    for name, start, end, state in [
        ("complete", full + b"\x03", b"\n\nA\n\x01\nx", "complete"),
        ("invalid-held", full + b"\x00", b"", "invalid"),
        ("invalid-split", full + b"\x03", b"\x09", "invalid"),
        ("truncated", full + b"\x03", b"\n\nA\n\x01\n", "incomplete"),
    ]:
        held = (start, b"", end)
        if len(start) != 4096 or len(decode(start)[0]) != 63 or decode(start + end)[1] != state:
            raise ValueError("unexpected handoff boundary")
        for side, modes in [("left", ["hold", "active"]), ("right", ["active", "hold"])]:
            streams = (held, active) if side == "left" else (active, held)
            rows = [v for pair in zip(*(turns(s) for s in streams), strict=True) for v in pair]
            setup = ("args", {"endpoints": modes, "control": "quiet"}, [])
            if state != "complete":
                setup = ("status", setup, 1)
            yield "handoff-" + side + "-" + name, image, *rows[0], ("files", setup, rows[1:])
            if name in ("complete", "invalid-held"):
                for control, code in [("cancel", 3), ("hangup", 3), ("timeout", 2)]:
                    setup = ("args", {"endpoints": modes, "control": control}, [])
                    end = ("files", ("status", setup, code), rows[1:])
                    yield f"{control}-{side}-{name}", image, *rows[0], end


def cases(image):
    suite = runpy.run_path(str(Path(__file__).with_name("commandcheck.py")))
    for name, target, request, reply, plan in suite["endpoint_cases"](None, image, None, None):
        if target is None:
            continue
        _, setup, rest = plan
        _, options, args = setup[1] if setup[0] == "status" else setup
        modes = options["endpoints"]
        code = setup[2] if setup[0] == "status" else 0
        if "idle" in modes or "blocked" in modes:
            code = 2
        if "shutdown" in modes:
            code = 4
        setup = ("args", {"endpoints": modes, "control": "quiet"}, args)
        if code:
            setup = ("status", setup, code)
        yield name, target, request, reply, ("files", setup, rest)
    setup = ("args", {"endpoints": ["eof", "eof"], "control": "ready"}, [])
    yield "cancel-priority", image, b"", b"", ("files", ("status", setup, 3), [(b"", b"")])
    yield from handoffs(image)


def pipe_client(root, work, inputs):
    source = root / "examples/writepair"
    pair = work / "pairedbytes"
    pair.mkdir()
    for leaf in ("pel.toml", "main.pel"):
        (pair / leaf).write_bytes((source / leaf).read_bytes())
    turn = (source / "write_turn.pel").read_bytes()
    if turn.count(b"fd_flush(") != 3:
        raise ValueError("expected three pending writes")
    (pair / "write_turn.pel").write_bytes(turn.replace(b"fd_flush(", b"write_pending("))
    (pair / "write_pending.pel").write_bytes(inputs["write_pending.pel"])


def transfer_proofs(suite):
    source = CHECK["ROOT"] / "hol/clients"
    inputs = {"pel.toml": b'target = "command"\npath = "driver"\n', "transfer.peli": (source / "transfer.peli").read_bytes()}
    for case in ("empty", "attempts", "pair"):
        inputs["main.pel"] = (source / f"prefix_{case}.pel").read_bytes()
        project = CHECK["project"](suite.work, "prefix" + case, inputs)
        suite.run(suite.pel, "build", project)
        yield project


def refusals(suite, inputs):
    control = suite.work / "prefixpair"
    pair = {p.name: p.read_bytes() for p in control.iterdir() if p.suffix in {".pel", ".peli", ".toml"}}
    if pair["main.pel"].count(b"throughout within_pair") != 1:
        raise ValueError("missing intermediate claim")
    pair["main.pel"] = pair["main.pel"].replace(b"throughout within_pair", b"throughout whole_pair")
    bad = CHECK["project"](suite.work / "partial", "prefixpair", pair)
    CHECK["refusal"](suite, bad, "partial", ["error: main: no proof on the new path",
                                            "of what the loop keeps: prefixes", "51 52 spec_whole_pair"])
    yield "partial"
    edits = [
        ("cursor", "fd_flush", "(lo + n) as u64", "(lo + n + 1) as u64", "ensures clause 6"),
        ("phase", "flush_peer", "return 3;", "return 2;", "ensures clause 6"),
        ("cancel", "poll_cancel", "rows[2] = stop as u64;", "rows[2] = b as u64;", "ensures clause 8"),
        ("window", "rounds", "flush_peer(3, buf, q, left)", "flush_peer(3, other, q, left)",
         "part 13 of what the loop keeps"),
        ("streams", "main", "throughout reply_prefix(first, x)", "throughout reply_prefix(first, y)", None),
    ]
    for case, name, original, changed, claim in edits:
        project = CHECK["project"](suite.work / case, "recordrelay", inputs)
        path = project / (name + ".pel")
        text = (path if path.is_file() else suite.share / "lib" / path.name).read_text()
        if text.count(original) != 1:
            raise ValueError("missing edit for " + case)
        path.write_text(text.replace(original, changed))
        required = [f"error: {name}: no proof on the new path"]
        if claim:
            required.append("could not show: " + claim)
        if name == "rounds":
            required.append("spec_frame_delivered")
        CHECK["refusal"](suite, project, case, required)
        if case == "streams":
            diagnostic = (project / "build/main_body.err").read_text()
            if "pel_rounds_allowed" not in diagnostic or "pel_main_allowed" not in diagnostic:
                raise ValueError("the crossed streams did not fail at the live contract")
        yield case


def main():
    root = CHECK["ROOT"]
    system, suite, verifier = CHECK["setup"]("Check nonblocking record delivery to two peers.")
    commands = system["COMMANDS"]
    project = root / "examples/recordrelay"
    _, inputs, _, _, _ = commands["application_inputs"](project)
    relay = CHECK["project"](suite.work, project.name, inputs)
    pipe_client(root, suite.work, inputs)
    pipes = suite.work / "pairedbytes"
    image, socket_artifact = CHECK["deliver"](system, suite, relay, "handoff-left-complete")
    review = json.loads((suite.work / "recordrelay.policy").read_bytes())["review"]
    if not all(review.get(k) for k in ("watches", "prefixes", "spec_reply_prefix", "spec_last_wake")):
        raise ValueError("missing observed stream or wait definitions")
    for pair in ("51 52", "67 68"):
        if (f"watches {pair} spec_reply_prefix" not in review["pel_main_may"]
                or f"{pair} spec_reply_prefix" not in review["pel_main_ensures"]):
            raise ValueError("the policy must cover both running and completed histories")
    pipe_image, pipe_artifact = CHECK["deliver"](system, suite, pipes, "pair-short-resume")
    suite.guests.extend(cases(image))
    rows = commands["endpoint_cases"](None, None, None, pipe_image)
    suite.guests.extend(row for row in rows if row[1] is not None)
    if len(suite.guests) != 61 or socket_artifact["sources"] != commands["sources"](project):
        raise ValueError("incomplete cases or changed relay sources")
    private = {"spec_frame_valid", "spec_frame_initial", "spec_frame_complete",
               "spec_frame_room", "spec_frame_next", "spec_frame_result", "spec_frame_hits"}
    forbidden = {f"DEF {name}" for name in private} | {f"NAMED {name}_def" for name in private}
    for name in ("rounds", "queue_chunk", "read_pending"):
        with (relay / f"build/{name}_body.holproof").open() as proof:
            if any(line.rstrip() in forbidden for line in proof):
                raise ValueError(f"{name} opened the decoder representation")
    scoped = system["LANGUAGE"]["proof_scope"](suite)
    replay = commands["command_replay"](suite, [relay, pipes, *transfer_proofs(suite)], [scoped])
    print(replay, flush=True)
    data = dict(recordrelay=socket_artifact, pairedbytes=pipe_artifact,
                independent=replay, refused=list(refusals(suite, inputs)))
    CHECK["finish"](system, suite, verifier, data)


if __name__ == "__main__":
    main()
