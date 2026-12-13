import hashlib
import re
import subprocess
from collections import Counter


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def symbols(path):
    sections, exports, addresses = {}, {}, {}
    for line in path.read_text().splitlines():
        if line.startswith("# Dead Stripped"):
            break
        entry = re.fullmatch(r"0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+(.*)", line)
        if not entry:
            continue
        addr, size = int(entry[1], 16), int(entry[2], 16)
        if entry[3].startswith("__TEXT"):
            sections[entry[3].split()[1]] = size
            continue
        symbol = re.fullmatch(r"\[\s*\d+\]\s+_(\S+)", entry[3])
        if not symbol:
            continue
        name = symbol[1]
        if name.startswith("bench_") or name == "execute":
            require(name not in exports and size > 0 and size % 4 == 0, "ambiguous or unaligned symbol " + name)
            exports[name] = addr, size
        addresses[addr] = name
    return sections, exports, addresses


def disassemble(objdump, image):
    output = subprocess.check_output([objdump, "-d", "-z", image], text=True, timeout=60)
    table = {}
    for line in output.splitlines():
        instruction = re.match(r"\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+([^\s]+)\s*(.*)", line)
        if instruction:
            pc = int(instruction[1], 16)
            word = int(instruction[2], 16).to_bytes(4, "little")
            operands = instruction[4].split(";")[0].split("<")[0].strip()
            table[pc] = (word, instruction[3], operands)
    return table


def relative(addr, start):
    return f"+0x{addr - start:x}"


def analyze(table, symbols, start, size):
    code = bytearray()
    listing, calls, back = [], set(), []
    histogram = Counter()
    branches = transfers = vectors = loads = stores = stack = 0
    for pc in range(start, start + size, 4):
        word, op, arg = table[pc]
        code.extend(word)
        histogram[op] += 1
        branch = op in {"b", "cbz", "cbnz", "tbz", "tbnz", "br"} or op.startswith("b.")
        call = op in {"bl", "blr"}
        branches += branch
        transfers += call
        vectors += bool(re.search(r"\b[vqdsbh]\d+\b", arg))
        loads += op.startswith("ld")
        stores += op.startswith("st")
        stack += "[sp" in arg
        if (branch or call) and op not in ("br", "blr"):
            match = re.search(r"0x([0-9a-f]+)$", arg)
            require(match, f"missing branch destination at {pc:x}")
            destination = int(match[1], 16)
            if start <= destination < start + size:
                label = relative(destination, start)
                if branch and pc >= destination:
                    back.append([destination - start, pc - start, (pc - destination) // 4 + 1])
            else:
                require(destination in symbols, f"unknown branch destination {destination:x}")
                label = symbols[destination]
                calls.add(label)
            arg = arg[:match.start()] + label
        listing.append(f"{pc - start:04x}  {int.from_bytes(word, 'little'):08x}  {op:10}{arg}".rstrip())
    return dict(bytes=size, sha256=hashlib.sha256(code).hexdigest(), instructions=len(listing),
                branches=branches, calls=transfers, fp_simd=vectors, loads=loads, stores=stores,
                stack_accesses=stack, external=sorted(calls), back_edges=back,
                opcodes=dict(sorted(histogram.items()))), listing


def inspect(objdump, image, linkmap, names, receipt=None):
    sections, exports, symbols_by_addr = symbols(linkmap)
    table = disassemble(objdump, image)
    functions, listing = {}, []
    for name in ("floor", *names):
        sym = "bench_" + name
        addr, size = exports[sym]
        item, instructions = analyze(table, symbols_by_addr, addr, size)
        if receipt is not None and name != "floor":
            verified = receipt["exports"][sym]
            require(verified["verified"] and verified["function_sha256"] == item["sha256"]
                    and receipt["body_sha256"][sym] == item["sha256"] and not item["external"],
                    "disassembly differs from independent replay for " + name)
            item["stack_bound"] = verified["stack_bytes"]
        listing.extend([sym + ":", *instructions, ""])
        functions[name] = item
    path = image.with_suffix(".asm")
    path.write_text("\n".join(listing))
    return dict(functions=functions, file_bytes=image.stat().st_size, text_bytes=sections["__text"],
                dispatcher_bytes=exports["execute"][1], kernels_bytes=sum(functions[k]["bytes"] for k in names),
                sha256=hashlib.sha256(image.read_bytes()).hexdigest(),
                listing_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
