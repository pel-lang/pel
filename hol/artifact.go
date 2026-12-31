package main

import (
	"bytes"
	"debug/elf"
	"debug/macho"
	"encoding/binary"
	"fmt"
	"strings"
)

type objBytes struct{ bytes.Buffer }

func (b *objBytes) words(n ...uint32) { must(binary.Write(&b.Buffer, binary.LittleEndian, n)) }
func (b *objBytes) longs(n ...uint64) { must(binary.Write(&b.Buffer, binary.LittleEndian, n)) }
func (b *objBytes) short(n ...uint16) { must(binary.Write(&b.Buffer, binary.LittleEndian, n)) }
func (b *objBytes) fixed(s string, n int) {
	need(len(s) <= n, "name does not fit")
	b.WriteString(s)
	b.Write(make([]byte, n-len(s)))
}
func (b *objBytes) pad(n int) { b.Write(make([]byte, (-b.Len())&(n-1))) }

type exportCode struct {
	name string
	body []byte
	x86  bool
}

func (e exportCode) machObject() []byte {
	return e.machObjectWithAlignment(4)
}

func (e exportCode) machObjectWithAlignment(power uint32) []byte {
	alignment := 1 << power
	start := (232 + alignment - 1) & -alignment
	sym := uint32((start + len(e.body) + 7) &^ 7)
	size := uint64(len(e.body))
	names := "\x00_" + e.name + "\x00"
	var b objBytes
	cpu, subtype := uint32(macho.CpuArm64), uint32(0)
	if e.x86 {
		cpu, subtype = uint32(macho.CpuAmd64), 3
	}
	b.words(0xfeedfacf, cpu, subtype, 1, 3, 200, 0, 0)
	b.words(0x19, 152)
	b.fixed("", 16)
	b.longs(0, size, uint64(start), size)
	b.words(7, 7, 1, 0)
	b.fixed("__text", 16)
	b.fixed("__TEXT", 16)
	b.longs(0, size)
	b.words(uint32(start), power, 0, 0, 0x80000400, 0, 0, 0)
	b.words(0x32, 24, 1, 11<<16, 11<<16, 0)
	b.words(2, 24, sym, 1, sym+16, uint32(len(names)))
	b.pad(alignment)
	need(b.Len() == start, "Mach-O text offset mismatch")
	b.Write(e.body)
	b.pad(8)
	b.words(1, 0x10f)
	b.longs(0)
	b.WriteString(names)
	return b.Bytes()
}

func (e exportCode) elfObject() []byte {
	return e.elfObjectWithAlignment(4)
}

func (e exportCode) elfObjectWithAlignment(power uint32) []byte {
	alignment := 1 << power
	const sectionNames = "\x00.text\x00.symtab\x00.strtab\x00.shstrtab\x00.note.GNU-stack\x00"
	var b objBytes
	b.Write(make([]byte, 64))
	b.pad(alignment)
	start := b.Len()
	b.Write(e.body)
	b.pad(8)
	sym := b.Len()
	b.Write(make([]byte, 24))
	b.words(1, 0x10012)
	b.longs(0, uint64(len(e.body)))
	str := b.Len()
	b.WriteString("\x00" + e.name + "\x00")
	names := b.Len()
	b.WriteString(sectionNames)
	b.pad(8)
	sections := b.Len()
	b.Write(make([]byte, 64))
	add := func(name string, typ uint32, flags uint64, off, size int, link, info uint32, align, entry uint64) {
		b.words(uint32(strings.Index(sectionNames, name+"\x00")), typ)
		b.longs(flags, 0, uint64(off), uint64(size))
		b.words(link, info)
		b.longs(align, entry)
	}
	add(".text", 1, 6, start, len(e.body), 0, 0, uint64(alignment), 0)
	add(".symtab", 2, 0, sym, 48, 3, 1, 8, 24)
	add(".strtab", 3, 0, str, names-str, 0, 0, 1, 0)
	add(".shstrtab", 3, 0, names, len(sectionNames), 0, 0, 1, 0)
	add(".note.GNU-stack", 1, 0, sections, 0, 0, 0, 1, 0)
	var h objBytes
	h.fixed("\x7fELF\x02\x01\x01", 16)
	machine := elf.EM_AARCH64
	if e.x86 {
		machine = elf.EM_X86_64
	}
	h.short(1, uint16(machine))
	h.words(1)
	h.longs(0, 0, uint64(sections))
	h.words(0)
	h.short(64, 0, 0, 64, 6, 4)
	copy(b.Bytes(), h.Bytes())
	return b.Bytes()
}

func libraryArchive(codes []exportCode, mac bool) []byte {
	header := func(name string, data []byte) []byte {
		var b objBytes
		label := name
		prefix := 0
		if mac {
			prefix = 12
			if len(name) > 12 {
				prefix = 20
			}
			label = fmt.Sprintf("#1/%d", prefix)
		} else if name != "/" {
			label += "/"
		}
		size := prefix + len(data)
		if mac {
			size = (size+3)&^7 + 4
		}
		fmt.Fprintf(&b, "%-16s%-12d%-6d%-6d%-8s%-10d`\n", label, 0, 0, 0, "100644", size)
		need(b.Len() == 60, "invalid archive member size")
		if mac {
			b.fixed(name, prefix)
		}
		b.Write(data)
		if mac {
			b.pad(8)
		} else if b.Len()%2 != 0 {
			b.WriteByte('\n')
		}
		return b.Bytes()
	}
	offsets := make([]uint32, len(codes))
	index := func() []byte {
		var data, names objBytes
		if mac {
			data.words(uint32(8 * len(codes)))
		} else {
			must(binary.Write(&data, binary.BigEndian, uint32(len(codes))))
		}
		for i, code := range codes {
			if mac {
				data.words(uint32(names.Len()), offsets[i])
				names.WriteByte('_')
			} else {
				must(binary.Write(&data, binary.BigEndian, offsets[i]))
			}
			names.WriteString(code.name + "\x00")
		}
		if mac {
			data.words(uint32(names.Len()))
			data.Write(names.Bytes())
			return header("__.SYMDEF", data.Bytes())
		}
		data.Write(names.Bytes())
		return header("/", data.Bytes())
	}
	var archive objBytes
	archive.WriteString("!<arch>\n")
	placeholder := index()
	archive.Write(placeholder)
	for i, code := range codes {
		offsets[i] = uint32(archive.Len())
		var object []byte
		if mac {
			object = code.machObject()
		} else {
			object = code.elfObject()
		}
		archive.Write(header(fmt.Sprintf("p%04d.o", i), object))
	}
	copy(archive.Bytes()[8:], index())
	return archive.Bytes()
}

func imageOverlap(start, length, base, size uint64) bool {
	need(size == 0 || size-1 <= ^uint64(0)-base, "invalid mapped address range")
	if size == 0 || length == 0 {
		return false
	}
	if start < base {
		return base-start < length
	}
	return start-base < size
}

type linkedLocation struct {
	address uint64
	offset  uint64
}

func textMatch(file []byte, code exportCode, address, base, length, offset uint64) uint64 {
	size := uint64(len(code.body))
	need(length > 0 && length-1 <= ^uint64(0)-base, "invalid text address range")
	need((code.x86 || address%4 == 0) && address >= base && length >= size && address-base <= length-size, "symbol is outside text: "+code.name)
	need(offset <= uint64(len(file)) && length <= uint64(len(file))-offset, "invalid text extent")
	at := offset + (address - base)
	need(bytes.Equal(file[at:at+size], code.body), "linked bytes differ for "+code.name)
	return at
}

func checkLinkedImage(image []byte, arm, x86 []exportCode) string {
	platform, _ := linkedLocations(image, arm, x86)
	return platform
}

func linkedLocations(image []byte, arm, x86 []exportCode) (string, []linkedLocation) {
	var locations []linkedLocation
	codes, arch := arm, "arm64"
	if bytes.HasPrefix(image, []byte{0x7f, 'E', 'L', 'F'}) {
		f, err := elf.NewFile(bytes.NewReader(image))
		must(err)
		if f.Machine == elf.EM_X86_64 && len(x86) > 0 {
			codes, arch = x86, "x86_64"
		} else {
			need(f.Machine == elf.EM_AARCH64, "no approved library for ELF architecture")
		}
		need(f.Class == elf.ELFCLASS64 && f.Data == elf.ELFDATA2LSB && (f.Type == elf.ET_EXEC || f.Type == elf.ET_DYN), "expected a linked Linux image")
		tables := 0
		for _, s := range f.Sections {
			if s.Type == elf.SHT_SYMTAB {
				tables++
			}
		}
		need(tables == 1, "expected one ELF symbol table")
		syms, err := f.Symbols()
		must(err)
		for _, c := range codes {
			hits := 0
			for _, s := range syms {
				if s.Name != c.name || s.Section == elf.SHN_UNDEF {
					continue
				}
				need(elf.ST_TYPE(s.Info) == elf.STT_FUNC && s.Size == uint64(len(c.body)) && int(s.Section) < len(f.Sections), "expected an ELF function of the proved size: "+c.name)
				sec := f.Sections[s.Section]
				need(sec.Type == elf.SHT_PROGBITS && sec.Flags&elf.SHF_EXECINSTR != 0 && sec.Flags&elf.SHF_ALLOC != 0 && sec.Flags&elf.SHF_WRITE == 0, "expected executable ELF text")
				offset := textMatch(image, c, s.Value, sec.Addr, sec.Size, sec.Offset)
				loads := 0
				for _, p := range f.Progs {
					if p.Type == elf.PT_LOAD && imageOverlap(s.Value, s.Size, p.Vaddr, p.Memsz) {
						need(p.Flags&(elf.PF_X|elf.PF_W) == elf.PF_X && p.Filesz <= p.Memsz,
							"ELF function must have one executable mapping")
						textMatch(image, c, s.Value, p.Vaddr, p.Filesz, p.Off)
						need(p.Off+(s.Value-p.Vaddr) == offset, "ELF load address differs")
						loads++
					}
				}
				need(loads == 1, "missing or ambiguous ELF load address")
				locations = append(locations, linkedLocation{s.Value, offset})
				hits++
			}
			need(hits == 1, "missing or ambiguous linked symbol "+c.name)
		}
		return "linux-" + arch, locations
	}
	f, err := macho.NewFile(bytes.NewReader(image))
	must(err)
	if f.Cpu == macho.CpuAmd64 && len(x86) > 0 {
		codes, arch = x86, "x86_64"
	} else {
		need(f.Cpu == macho.CpuArm64, "no approved library for Mach-O architecture")
	}
	need(f.Magic == macho.Magic64 && f.Type == macho.TypeExec && f.Symtab != nil, "expected an unstripped macOS executable")
	var text *macho.Segment
	var segments []*macho.Segment
	var before, sections int
	for _, load := range f.Loads {
		if table, ok := load.(*macho.Symtab); ok {
			need(table == f.Symtab, "ambiguous Mach-O symbol table")
		}
		if s, ok := load.(*macho.Segment); ok {
			segments = append(segments, s)
			if s.Name == "__TEXT" {
				need(text == nil, "ambiguous Mach-O text segment")
				text, before = s, sections
			}
			sections += int(s.Nsect)
		}
	}
	need(text != nil && text.Prot&6 == 4 && text.Filesz <= text.Memsz, "expected executable Mach-O text")
	var table macho.SymtabCmd
	must(binary.Read(bytes.NewReader(f.Symtab.Raw()), f.ByteOrder, &table))
	need(table.Len == 24 && uint64(table.Nsyms) == uint64(len(f.Symtab.Syms)), "invalid Mach-O symbol table")
	need(uint64(table.Symoff)+16*uint64(table.Nsyms) <= uint64(len(image)), "missing Mach-O symbol")
	base := uint64(table.Stroff)
	limit := base + uint64(table.Strsize)
	need(limit <= uint64(len(image)), "missing Mach-O string table")
	for _, c := range codes {
		hits := 0
		wanted := []byte("_" + c.name + "\x00")
		for j, s := range f.Symtab.Syms {
			if s.Type&0xe != 0xe {
				continue
			}
			pos := uint64(table.Symoff) + 16*uint64(j)
			key := f.ByteOrder.Uint32(image[pos:])
			need(key < table.Strsize, "invalid Mach-O symbol name")
			if !bytes.HasPrefix(image[base+uint64(key):limit], wanted) {
				continue
			}
			need(int(s.Sect) > before && int(s.Sect) <= before+int(text.Nsect) && int(s.Sect) <= len(f.Sections), "missing Mach-O function section")
			sec := f.Sections[s.Sect-1]
			need(sec.Seg == "__TEXT" && sec.Name == "__text", "expected Mach-O function in __text")
			offset := textMatch(image, c, s.Value, sec.Addr, sec.Size, uint64(sec.Offset))
			for _, other := range segments {
				if imageOverlap(s.Value, uint64(len(c.body)), other.Addr, other.Memsz) {
					need(other == text, "ambiguous Mach-O load address")
				}
			}
			textMatch(image, c, s.Value, text.Addr, text.Filesz, text.Offset)
			need(text.Offset+(s.Value-text.Addr) == offset, "Mach-O load address differs")
			locations = append(locations, linkedLocation{s.Value, offset})
			hits++
		}
		need(hits == 1, "missing or ambiguous linked symbol "+c.name)
	}
	return "macos-" + arch, locations
}
