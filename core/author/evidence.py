import contextlib
import hashlib
import os
import re
import shutil


HEADER = b"pel-hol-4"
END = b"\nend\n"
BLOCK = b"\nbegin\n"
WINDOW = 1 << 20
LIMIT = 1 << 15
MAX_LABEL = 256
SEALED = re.compile(rb"\nSEALED ([0-9]+)")
NAMED = re.compile(rb"\nNAMED ([^ \n]+)")


class Unsupported(Exception):
    pass


def required(row, seals, names):
    fields = row.split(b" ", 2)
    if len(fields) < 2:
        raise Unsupported
    kind, label = fields[:2]
    if kind == b"seal":
        return label in seals
    if kind == b"lemma":
        return label in names
    if kind not in (b"define", b"deftype", b"theorem"):
        raise Unsupported
    return True


def collect(pattern, live, data):
    for match in pattern.finditer(data):
        label = match[1]
        if len(label) > MAX_LABEL:
            raise Unsupported
        live.add(label)
        if len(live) > LIMIT:
            raise Unsupported


def fragments(source):
    if source.read(len(HEADER) + 1) != HEADER + b"\n":
        raise Unsupported
    end = source.seek(-len(END), os.SEEK_END)
    if source.read(len(END)) != END:
        raise Unsupported
    continuation = False
    while end > len(HEADER):
        offset = max(len(HEADER), end - WINDOW)
        source.seek(offset)
        data = source.read(end - offset + 1)
        stop = end - offset
        first = data.find(b"\n", 0, stop)
        if first < 0 or len(data) != stop + 1 or data[-1:] != b"\n":
            raise Unsupported
        view = memoryview(data)
        while stop > first:
            marker = data.rfind(BLOCK, first, stop + 1)
            start = max(first, marker)
            trailer = None
            if not continuation:
                trailer = data[data.rfind(b"\n", start, stop) + 1:stop]
            yield trailer, offset + start, offset + stop, view[start:stop]
            continuation = marker < 0
            stop = start
        end = offset + first
    if continuation:
        raise Unsupported


def trim(source, names, remaining):
    seals = set()
    ranges = []
    keep = False
    for trailer, start, end, block in fragments(source):
        if trailer is not None:
            keep = required(trailer, seals, names)
        if not keep:
            continue
        collect(SEALED, seals, block)
        collect(NAMED, names, block)
        if ranges and ranges[-1][0] == end:
            ranges[-1] = (start, ranges[-1][1])
        elif len(ranges) < remaining:
            ranges.append((start, end))
        else:
            raise Unsupported
    return ranges


def selected(parts):
    names = {b"join_def"}
    kept = []
    remaining = LIMIT
    try:
        for part in reversed(parts):
            with part.path.open("rb") as source:
                ranges = trim(source, names, remaining)
            if ranges:
                remaining -= len(ranges)
                kept.append((part, ranges))
    except Unsupported:
        return None
    return kept[::-1] or None


def contents(path, ranges):
    yield HEADER
    with path.open("rb") as source:
        for start, end in reversed(ranges):
            source.seek(start)
            while start < end:
                block = source.read(min(WINDOW, end - start))
                if not block:
                    raise OSError("a proof changed before publication")
                yield block
                start += len(block)
    yield END


def identity(part, ranges):
    if ranges is None:
        return part.sha
    digest = hashlib.sha256()
    for chunk in contents(part.path, ranges):
        digest.update(chunk)
    return digest.hexdigest()


def write(package, parts, shared=None):
    plan = selected(parts) or ((part, None) for part in parts)
    for i, (part, ranges) in enumerate(plan):
        target = package / f"{i:03}.holproof"
        if shared is not None:
            key = identity(part, ranges)
            if key in shared:
                with contextlib.suppress(OSError, NotImplementedError):
                    os.link(shared[key], target, follow_symlinks=False)
                    continue
        with target.open("xb") as out:
            if ranges is not None:
                out.writelines(contents(part.path, ranges))
            else:
                with part.path.open("rb") as source:
                    shutil.copyfileobj(source, out)
        if shared is not None:
            shared[key] = target
