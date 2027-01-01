package main

import (
	"bytes"
	"debug/elf"
	"debug/macho"
	"encoding/binary"
	"strings"
)

type dataExtent struct {
	address  uint64
	memory   uint64
	offset   uint64
	size     uint64
	readonly bool
}

func (s dataExtent) overlaps(address, offset, size uint64) bool {
	return imageOverlap(address, size, s.address, s.memory) || imageOverlap(offset, size, s.offset, s.size)
}

func matchConstant(file []byte, c exportCode, address uint64, index int, sections, segments []dataExtent) uint64 {
	section := sections[index]
	need(section.readonly, "expected a read-only data section")
	offset := textMatch(file, c, address, section.address, section.size, section.offset)
	size := uint64(len(c.body))
	for i, other := range sections {
		need(i == index || !other.overlaps(address, offset, size), "overlapping data sections")
	}
	var mapping *dataExtent
	for i, segment := range segments {
		if segment.overlaps(address, offset, size) {
			need(mapping == nil, "missing or ambiguous data mapping")
			mapping = &segments[i]
		}
	}
	need(mapping != nil, "missing or ambiguous data mapping")
	need(mapping.readonly && mapping.size <= mapping.memory, "expected read-only data mapping")
	need(textMatch(file, c, address, mapping.address, mapping.size, mapping.offset) == offset, "data load address differs")
	return address
}

func constantReader(file []byte, platform string) func(exportCode) uint64 {
	if platform == "linux-arm64" {
		return elfConstants(file)
	}
	need(platform == "macos-arm64", "expected an ARM64 executable")
	return machoConstants(file)
}

func elfConstants(file []byte) func(exportCode) uint64 {
	f, err := elf.NewFile(bytes.NewReader(file))
	must(err)
	tab := f.SectionByType(elf.SHT_SYMTAB)
	need(tab != nil && tab.Entsize == elf.Sym64Size && tab.FileSize >= elf.Sym64Size &&
		tab.Offset <= uint64(len(file))-elf.Sym64Size &&
		bytes.Equal(file[tab.Offset:tab.Offset+elf.Sym64Size], make([]byte, elf.Sym64Size)) &&
		int(tab.Link) < len(f.Sections) && f.Sections[tab.Link].Type == elf.SHT_STRTAB, "invalid ELF symbol table")
	symbols, err := f.Symbols()
	must(err)
	sections := make([]dataExtent, len(f.Sections))
	for i, s := range f.Sections {
		if s.Flags&elf.SHF_ALLOC == 0 {
			continue
		}
		size := s.FileSize
		if s.Type == elf.SHT_NOBITS {
			size = 0
		}
		allowed := s.Name == ".rodata" && s.Type == elf.SHT_PROGBITS &&
			s.Flags&(elf.SHF_WRITE|elf.SHF_EXECINSTR|elf.SHF_TLS|elf.SHF_COMPRESSED) == 0
		sections[i] = dataExtent{s.Addr, s.Size, s.Offset, size, allowed}
	}
	var segments []dataExtent
	for _, p := range f.Progs {
		if p.Type == elf.PT_LOAD {
			segments = append(segments, dataExtent{p.Vaddr, p.Memsz, p.Off, p.Filesz, p.Flags&(elf.PF_R|elf.PF_W) == elf.PF_R})
		}
	}
	return func(c exportCode) uint64 {
		var found *elf.Symbol
		for i, s := range symbols {
			if s.Name == c.name && s.Section != elf.SHN_UNDEF {
				need(found == nil, "missing or ambiguous linked symbol")
				found = &symbols[i]
			}
		}
		need(found != nil, "missing or ambiguous linked symbol")
		need(elf.ST_TYPE(found.Info) == elf.STT_OBJECT && found.Size == uint64(len(c.body)) &&
			int(found.Section) < len(sections), "expected an ELF object of the proved size")
		for i, s := range symbols {
			kind := elf.ST_TYPE(s.Info)
			if &symbols[i] == found || s.Section == elf.SHN_UNDEF || int(s.Section) >= len(f.Sections) ||
				f.Sections[s.Section].Flags&elf.SHF_ALLOC == 0 || kind == elf.STT_SECTION || kind == elf.STT_FILE || kind == elf.STT_TLS {
				continue
			}
			if s.Size == 0 && s.Info == 0 && (s.Name == "$d" || strings.HasPrefix(s.Name, "$d.")) {
				continue
			}
			need(!imageOverlap(found.Value, found.Size, s.Value, max(s.Size, 1)), "overlapping data symbols")
		}
		return matchConstant(file, c, found.Value, int(found.Section), sections, segments)
	}
}

func machoConstants(file []byte) func(exportCode) uint64 {
	f, err := macho.NewFile(bytes.NewReader(file))
	must(err)
	need(f.ByteOrder == binary.LittleEndian && f.Symtab != nil, "expected an unstripped macOS executable")
	var segments []dataExtent
	sections := make([]dataExtent, 1, len(f.Sections)+1)
	for _, load := range f.Loads {
		p, ok := load.(*macho.Segment)
		if !ok {
			continue
		}
		first := len(sections) - 1
		need(p.Cmd == macho.LoadCmdSegment64 && uint64(p.Len) == 72+80*uint64(p.Nsect) &&
			int(p.Nsect) <= len(f.Sections)-first, "invalid Mach-O segment")
		readonly := p.Name == "__TEXT" && p.Prot&3 == 1 && p.Maxprot&3 == 1
		segments = append(segments, dataExtent{p.Addr, p.Memsz, p.Offset, p.Filesz, readonly})
		for _, s := range f.Sections[first : first+int(p.Nsect)] {
			size := s.Size
			switch s.Flags & 255 {
			case 1, 12, 18:
				size = 0
			}
			allowed := p.Name == "__TEXT" && s.Seg == "__TEXT" && s.Name == "__const" && s.Flags&0x800004ff == 0
			sections = append(sections, dataExtent{s.Addr, s.Size, uint64(s.Offset), size, allowed})
		}
	}
	var table macho.SymtabCmd
	must(binary.Read(bytes.NewReader(f.Symtab.Raw()), f.ByteOrder, &table))
	start := uint64(table.Stroff)
	names := file[start : start+uint64(table.Strsize)]
	symbols := f.Symtab.Syms
	return func(c exportCode) uint64 {
		var found *macho.Symbol
		wanted := []byte("_" + c.name + "\x00")
		for i, s := range symbols {
			if s.Type&14 != 14 {
				continue
			}
			pos := uint64(table.Symoff) + 16*uint64(i)
			key := f.ByteOrder.Uint32(file[pos:])
			if bytes.HasPrefix(names[key:], wanted) {
				need(found == nil, "missing or ambiguous linked symbol")
				found = &symbols[i]
			}
		}
		need(found != nil, "missing or ambiguous linked symbol")
		need(found.Type&0xe0 == 0 && found.Sect > 0 && int(found.Sect) < len(sections), "missing Mach-O constant section")
		for i, s := range symbols {
			if &symbols[i] != found && s.Type&0xee == 14 && s.Name != "" {
				need(!imageOverlap(found.Value, uint64(len(c.body)), s.Value, 1), "overlapping data symbols")
			}
		}
		return matchConstant(file, c, found.Value, int(found.Sect), sections, segments)
	}
}
