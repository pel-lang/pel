import struct


def general(w):
    kind = w >> 25 & 15
    low, base, third, second = w & 31, w >> 5 & 31, w >> 10 & 31, w >> 16 & 31
    if kind in (8, 9):
        form = w >> 23 & 7
        named = {low}
        if form not in (0, 1, 5):
            named.add(base)
        if form == 7:
            named.add(second)
        return named
    if kind in (10, 11):
        if w >> 26 & 31 == 5 or w >> 24 == 0x54:
            return set()
        return {low, base} if w >> 25 == 0x6B else {low}
    if kind in (4, 6, 12, 14):
        whole, group = not w >> 26 & 1, w >> 27 & 7
        if group == 3 and w >> 24 & 3 == 0:
            return {low} if whole else set()
        named = {base}
        if whole or group == 3:
            named.add(low)
        if whole and group in (1, 5):
            named.add(third)
        if group in (1, 3) or group == 7 and not w >> 24 & 1 and w >> 21 & 1:
            named.add(second)
        return named
    if kind in (5, 13):
        named = {low, base}
        if w & 0x1FE00800 != 0x1A400800:
            named.add(second)
        if w >> 24 & 31 == 27:
            named.add(third)
        return named
    if kind in (7, 15) and w & 0x9FE08400 == 0x0E000400 and w >> 11 & 15:
        return {low} if w >> 13 & 1 else {base}
    if kind in (7, 15) and (w & 0x5F200000 == 0x1E000000 or w & 0x5F20FC00 == 0x1E200000):
        return {base} if w >> 16 & 7 in (2, 3, 7) else {low}
    return set()


def moves(w):
    if w & 0x1F000000 == 0x11000000 or w & 0x1FE00000 == 0x0B200000:
        return w & 31 == 31 and not w >> 29 & 1
    if w & 0x1F800000 == 0x12000000:
        return w & 31 == 31 and w >> 29 & 3 != 3
    if w >> 25 & 5 != 4 or w >> 5 & 31 != 31:
        return False
    if w >> 27 & 7 == 5:
        return bool(w >> 23 & 1)
    if w >> 27 & 7 == 3:
        return w >> 24 & 3 != 0
    if w >> 27 & 7 == 7:
        return not w >> 24 & 1 and bool(w >> 10 & 1)
    return w & 0xBE000000 == 0x0C000000 and bool(w >> 23 & 1)


def words(image):
    return enumerate(struct.unpack(f"<{len(image) // 4}I", image))


def moved(image):
    at = next((4 * i for i, w in words(image) if moves(w)), None)
    return "" if at is None else f"the word at byte {at} moves the stack pointer"


def objection(image):
    at = next((4 * i for i, w in words(image) if 18 in general(w)), None)
    return moved(image) or ("" if at is None else f"the word at byte {at} names the register x18")
