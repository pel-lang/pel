package main

import (
	"encoding/binary"
	"fmt"
)

func names(w, r uint32) bool {
	low, base, third, second := w&31 == r, w>>5&31 == r, w>>10&31 == r, w>>16&31 == r
	whole, group := w>>26&1 == 0, w>>27&7
	switch w >> 25 & 15 {
	case 8, 9:
		form := w >> 23 & 7
		return low || base && form != 0 && form != 1 && form != 5 || second && form == 7
	case 10, 11:
		if w>>26&31 == 5 || w>>24 == 0x54 {
			return false
		}
		return low || base && w>>25 == 0x6b
	case 4, 6, 12, 14:
		if group == 3 && w>>24&3 == 0 {
			return low && whole
		}
		index := group == 1 || group == 3 || group == 7 && w>>24&1 == 0 && w>>21&1 == 1
		return base || low && (whole || group == 3) || third && whole && (group == 1 || group == 5) || second && index
	case 5, 13:
		return low || base || second && w&0x1fe00800 != 0x1a400800 || third && w>>24&31 == 27
	case 7, 15:
		if w&0x9fe08400 == 0x0e000400 && w>>11&15 != 0 {
			return low && w>>13&1 == 1 || base && w>>13&1 == 0
		}
		if w&0x5f200000 != 0x1e000000 && w&0x5f20fc00 != 0x1e200000 {
			return false
		}
		if to := w >> 16 & 7; to == 2 || to == 3 || to == 7 {
			return base
		}
		return low
	}
	return false
}

func moves(w uint32) bool {
	switch {
	case w&0x1f000000 == 0x11000000 || w&0x1fe00000 == 0x0b200000:
		return w&31 == 31 && w>>29&1 == 0
	case w&0x1f800000 == 0x12000000:
		return w&31 == 31 && w>>29&3 != 3
	case w>>25&5 != 4 || w>>5&31 != 31:
		return false
	case w>>27&7 == 5:
		return w>>23&1 == 1
	case w>>27&7 == 3:
		return w>>24&3 != 0
	case w>>27&7 == 7:
		return w>>24&1 == 0 && w>>10&1 == 1
	}
	return w&0xbe000000 == 0x0c000000 && w>>23&1 == 1
}

func checkStill(image []byte) {
	for _, rule := range []struct {
		broken func(uint32) bool
		reason string
	}{
		{moves, "moves the stack pointer"},
		{func(w uint32) bool { return names(w, 18) }, "names the register x18"},
	} {
		for i := 0; i < len(image); i += 4 {
			w := binary.LittleEndian.Uint32(image[i:])
			need(!rule.broken(w), fmt.Sprintf("the word at byte %d %s", i, rule.reason))
		}
	}
}
