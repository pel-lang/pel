import hashlib
import statistics
import struct


MASK = (1 << 64) - 1
CASES = {
    "tiny": (512, 32, 8192, (1, 2, 3, 7, 12, 15, 24, 31)),
    "boundaries": (384, 24, 16384, (1, 63, 64, 65, 127, 128, 129, 255, 256, 257)),
    "mixed": (256, 32, 65536, (1, 19, 64, 128, 251, 401, 521, 797, 1011)),
    "buffers": (128, 6, 131072, (2048, 4032, 4096, 4352, 7808, 8192)),
    "pressure": (768, 32, 4096, (1, 3, 11, 63, 65, 99, 177, 223, 287, 465, 511)),
}


def trace(case):
    n, keys, capacity, lengths = CASES[case]
    seed = 0x505e12afa8012cfb
    ops = []
    for i in range(n):
        seed = (seed * 6364136223846793005 + 1442695040888963407) & MASK
        slot = (seed >> 32) % keys
        size = lengths[(seed >> 24) % len(lengths)] if i < keys or (seed >> 57) % 5 else 0
        ops.append((i if i < keys else slot, size))
    return ops


def encode(case):
    return struct.pack("<3Q", *CASES[case][:3]) + b"".join(struct.pack("<2Q", *op) for op in trace(case))


def fold(acc, word):
    return ((acc * 0x100000001b3) & MASK) ^ word


def gaps(live, units):
    start = 1
    for p, n, length, serial in sorted(live.values()):
        if p < start or p + n > units + 1 or not length or not serial:
            raise ValueError("overlapping or out-of-range allocation")
        if start < p:
            yield start, p - start
        start = p + n
    if start <= units:
        yield start, units + 1 - start


def model(case, stride):
    capacity = CASES[case][2]
    units = capacity // stride
    payload = bytearray(capacity + int(stride == 1))
    live = {}
    digest = 3
    issued = failed = moved = resized = freed = calls = kept = 0
    waste, free, largest, active = [], [], [], []
    for i, (key, request) in enumerate(trace(case)):
        previous = live.get(key)
        calls += int(previous is not None or request != 0)
        if not request:
            r = int(live.pop(key, None) is not None)
            freed += r
        else:
            count = (request + stride - 1) // stride
            candidates = {k: v for k, v in live.items() if k != key}
            r = next((p for p, n in gaps(candidates, units) if count <= n), 0)
            if r:
                dest = (r - 1) * stride + int(stride == 1)
                if previous:
                    source = (previous[0] - 1) * stride + int(stride == 1)
                    length = min(previous[2], request)
                    payload[dest:dest + length] = payload[source:source + length]
                    digest = fold(digest, payload[dest + length - 1])
                    kept += length
                    resized += 1
                    moved += int(dest != source)
                payload[dest + request - 1] = (i + 1) & 255
                issued += 1
                live[key] = (r, count, request, issued)
            else:
                failed += 1
        digest = fold(digest, r)
        spans = [n * stride for _, n in gaps(live, units)]
        free.append(sum(spans))
        largest.append(max(spans, default=0))
        active.append(sum(entry[2] for entry in live.values()))
        waste.append(sum(entry[1] * stride - entry[2] for entry in live.values()))
        if free[-1] + waste[-1] + active[-1] != capacity:
            raise ValueError("lost storage")
    tags = [issued] + [0] * units
    for p, n, _, serial in live.values():
        tags[p:p + n] = [serial] * n
    check = digest
    for sequence in (tags, payload):
        for word in sequence:
            check = fold(check, word)
    return dict(check=check, digest=digest, calls=calls, success=issued, resized=resized, moved=moved,
                failed=failed, released=freed, preserved=kept, capacity=capacity, metadata=8 * len(tags),
                storage=len(payload) + 8 * len(tags), peak_live=max(active), peak_slack=max(waste),
                mean_slack=statistics.mean(waste), peak_scattered=max(a - b for a, b in zip(free, largest)),
                mean_scattered=statistics.mean(a - b for a, b in zip(free, largest)),
                final_live=active[-1], final_free=free[-1], final_slack=waste[-1], final_largest=largest[-1])


def scenarios():
    return {case: dict(sha256=hashlib.sha256(encode(case)).hexdigest(), operations=CASES[case][0],
                       direct=model(case, 1), grouped=model(case, 64)) for case in CASES}
