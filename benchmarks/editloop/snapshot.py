from dataclasses import dataclass
from hashlib import sha256


SCHEMA = "pel-edit-snapshot-1"


def digest(*parts):
    h = sha256()
    for part in parts:
        h.update(len(part).to_bytes(8, "big"))
        h.update(part)
    return h.digest()


@dataclass(frozen=True)
class Node:
    key: int
    value: bytes
    bit: int = -1
    left: object = None
    right: object = None


def entry(name, data):
    key = int.from_bytes(sha256(name.encode()).digest(), "big")
    return Node(key, digest(b"file", name.encode(), data))


def branch(bit, left, right):
    if left is None or right is None:
        return left or right
    value = digest(b"node", bytes([255 - bit]), left.value, right.value)
    return Node(left.key, value, bit, left, right)


def root(entries):
    def build(start, end):
        if end - start == 1:
            return leaves[start]
        bit = (leaves[start].key ^ leaves[end - 1].key).bit_length() - 1
        if bit < 0:
            raise ValueError("duplicate file identity")
        middle = start
        while not (leaves[middle].key >> bit) & 1:
            middle += 1
        return branch(bit, build(start, middle), build(middle, end))

    leaves = sorted((entry(k, v) for k, v in entries.items()), key=lambda x: x.key)
    return build(0, len(leaves)) if leaves else None


def replace(node, key, added):
    if node is None:
        if added is None:
            raise ValueError("absent source")
        return added
    bit = (node.key ^ key).bit_length() - 1
    if bit > node.bit:
        if added is None:
            raise ValueError("absent source")
        a, b = (node, added) if node.key < key else (added, node)
        return branch(bit, a, b)
    if node.bit < 0:
        return added
    if (key >> node.bit) & 1:
        return branch(node.bit, node.left, replace(node.right, key, added))
    return branch(node.bit, replace(node.left, key, added), node.right)


def identity(tree):
    return digest(SCHEMA.encode(), tree.value if tree else b"").hex()


def request(tree, target, changes):
    fields = [target, identity(tree)]
    for name, raw in changes.items():
        key = int.from_bytes(sha256(name.encode()).digest(), "big")
        tree = replace(tree, key, entry(name, raw) if raw is not None else None)
        fields.extend([name, "-" if raw is None else raw.hex()])
    fields.insert(2, identity(tree))
    if any(any(c in field for c in "\n\r\t") for field in fields):
        raise ValueError("invalid snapshot field")
    return tree, "\t".join(fields).encode() + b"\n"
