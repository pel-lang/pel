from collections import Counter, defaultdict
import struct

import application
import component
from author import retained
from verify import Rejected


def _symbol(key, unit):
    if "symbol" in unit:
        return unit["symbol"]
    if not key.startswith("pel_local."):
        return key
    base, *types = key.removeprefix("pel_local.").split(".")
    if not types:
        return f"pel_local_{base}"
    if all(t in application.SCALAR_ARGUMENTS.values() for t in types):
        return f"pel_instance_{len(base)}_{base}_{'_'.join(types)}"
    return key


class Lineage:
    def __init__(self, state):
        self.state = state
        self.bodies = {k: v for k, v in state.exports.items() if v["kind"] == "body"}
        self.keys = {}
        self.symbols = {}
        for key, unit in self.bodies.items():
            self.symbols[key] = _symbol(key, unit)
            name = unit.get("function", key)
            if "function" in unit or (name.isascii() and name.isidentifier()):
                self.keys[name] = key if name not in self.keys else None
        self.counts = Counter(self.symbols.values())
        self.parents = defaultdict(set)
        self.live = set()
        pending = ["pel_local.main"]
        while pending:
            key = pending.pop()
            if key in self.live or key not in self.bodies:
                continue
            self.live.add(key)
            for callee in self.bodies[key]["calls"]:
                self.parents[callee].add(key)
                pending.append(callee)

    def _recursive(self, key):
        seen = set()
        pending = list(self.parents[key])
        while pending:
            caller = pending.pop()
            if caller == key:
                return True
            if caller not in seen:
                seen.add(caller)
                pending.extend(self.parents[caller])
        return False

    def containers(self, name: str) -> tuple[str, ...]:
        key = self.keys.get(name)
        if key not in self.live:
            return ()
        target = self.bodies[key]
        if not target.get("function") or not target.get("inlined") or self._recursive(key):
            return ()
        pending = [key]
        seen, found = set(), set()
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            symbol = self.symbols[current]
            if self.counts[symbol] != 1:
                continue
            try:
                component.extract(self.state.executable, symbol, True)
            except component.MissingSymbol:
                unit = self.bodies[current]
                if unit.get("inlined") or (current.startswith("pel_local.") and "function" not in unit):
                    pending.extend(self.parents[current])
            except Rejected:
                continue
            else:
                if current != key:
                    found.add(symbol)
        return tuple(sorted(found))

    def _separate(self, key):
        if key not in self.live:
            return None
        unit = self.bodies[key]
        name = unit.get("function", key)
        symbol = self.symbols[key]
        if self.keys.get(name) != key or self.counts[symbol] != 1 or unit.get("inlined"):
            return None
        if ("." not in name and symbol != name) or self._recursive(key):
            return None
        return name

    def helper(self, name: str) -> str | None:
        key = self.keys.get(name)
        if self._separate(key) is None or not self.bodies[key]["calls"]:
            return None
        try:
            _, body = component.extract(self.state.executable, self.symbols[key], True)
        except Rejected:
            return None
        if sum(word >> 26 == 37 for (word,) in struct.iter_unpack("<I", body)) != 1:
            return None
        found = None
        for callee in set(self.bodies[key]["calls"]):
            candidate = self._separate(callee)
            if candidate is None:
                continue
            try:
                retained.source_call(self.state, name, candidate)
            except (Rejected, ValueError, struct.error):
                continue
            if found is not None:
                return None
            found = candidate
        return found
