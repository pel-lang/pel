package main

import (
	"bytes"
	"fmt"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
)

type recordMember struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Word int    `json:"word"`
}

type bufferRecord struct {
	Name      string         `json:"name"`
	Position  int            `json:"position"`
	Parameter int            `json:"parameter"`
	Words     int            `json:"words"`
	Fields    []recordMember `json:"fields"`
}

var recordWord = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)

func recordNumber(raw string) (int, string) {
	head, tail, ok := strings.Cut(raw, "_")
	n, err := strconv.ParseUint(head, 10, 16)
	need(ok && err == nil && head == strconv.FormatUint(n, 10), "invalid record layout number")
	return int(n), tail
}

func recordIdentifier(raw string) (string, string) {
	n, raw := recordNumber(raw)
	need(n > 0 && n <= len(raw) && recordWord.MatchString(raw[:n]), "invalid record identifier")
	return raw[:n], raw[n:]
}

func parseRecord(raw string, position, parameter int) bufferRecord {
	words, tail := recordNumber(strings.TrimPrefix(raw, "pel__record_"))
	pos, tail := recordNumber(tail)
	need(pos == position && words >= 3, "wrong owner record position or size")
	name, tail := recordIdentifier(tail)
	record := bufferRecord{Name: name, Words: words, Position: pos, Parameter: parameter}
	seen := map[string]bool{}
	slot, count := 0, 0
	for tail != "" {
		need(len(tail) > 3 && tail[0] == '_' && tail[2] == '_', "invalid record field layout")
		tag := tail[1]
		part, rest := recordIdentifier(tail[3:])
		need(!seen[part], "duplicate owner record field")
		seen[part] = true
		field := recordMember{Name: part, Word: slot}
		switch tag {
		case 'b', 'w':
			field.Type = "own [u8]"
			if tag == 'w' {
				field.Type = "own [u64]"
			}
			slot += 3
			count++
		case 'n', 'u':
			field.Type = "usize"
			if tag == 'u' {
				field.Type = "u64"
			}
			slot++
		default:
			need(false, "unsupported record field")
		}
		record.Fields = append(record.Fields, field)
		tail = rest
	}
	need(slot == words && count > 0, "wrong buffer count or record size")
	if element, ok := record.arena(); ok {
		need(len(record.Fields) == 1 && record.Fields[0] == (recordMember{Name: "storage", Type: "own [" + element + "]"}), "invalid arena layout")
	}
	return record
}

func (r bufferRecord) arena() (string, bool) {
	switch r.Name {
	case "PelArenaU8":
		return "u8", true
	case "PelArenaU64":
		return "u64", true
	}
	return "", false
}

func (r bufferRecord) owners() []recordMember {
	var held []recordMember
	for _, f := range r.Fields {
		if strings.HasPrefix(f.Type, "own [") {
			held = append(held, f)
		}
	}
	return held
}

func (r bufferRecord) key(f recordMember) string {
	return fmt.Sprintf("pel__field_%d_%d_%s", f.Word, r.Position, f.Name)
}

func recordLayouts(params functionParameters, output string) []bufferRecord {
	names := strings.Split(output, ",")
	seen := map[string]bool{}
	for _, name := range names {
		need(word.MatchString(name) && !seen[name], "invalid or duplicate record output")
		seen[name] = true
	}
	var records []bufferRecord
	index, pos := 0, 0
	for i := 0; i < len(params); i++ {
		if strings.HasPrefix(params[i], "&mut ") {
			need(index < len(names), "missing record output")
			name := names[index]
			index++
			if strings.HasPrefix(name, "pel__record_") {
				need(params[i] == "&mut [u64]", "owner header must be an exclusive word slice")
				record := parseRecord(name, pos, i)
				for _, f := range record.owners() {
					i++
					need(i < len(params) && params[i] == "&mut "+strings.TrimPrefix(f.Type, "own "), "wrong owner data parameter")
					need(index < len(names) && names[index] == record.key(f), "wrong owner storage slot or field")
					index++
				}
				records = append(records, record)
			} else {
				need(!strings.HasPrefix(name, "pel__field_"), "record header missing")
			}
		}
		pos++
	}
	need(index == len(names) && len(records) > 0, "owner record layout incomplete")
	return records
}

func (p policy) functionApproval() string {
	text := p.Parameters.approval(p.Result)
	if len(p.Records) == 0 {
		return text
	}
	var owners []string
	for _, n := range strings.Split(p.Output, ",") {
		if strings.HasPrefix(n, "pel__record_") || strings.HasPrefix(n, "pel__field_") {
			owners = append(owners, n)
		}
	}
	return text + " records [" + strings.Join(owners, ", ") + "]"
}

func recordSpare(name string, names, report []string) bool {
	if !strings.HasPrefix(name, "pel__field_") {
		return false
	}
	word, tail := recordNumber(strings.TrimPrefix(name, "pel__field_"))
	pos, _ := recordNumber(tail)
	for _, n := range names {
		if !strings.HasPrefix(n, "pel__record_") {
			continue
		}
		words, raw := recordNumber(strings.TrimPrefix(n, "pel__record_"))
		owner, _ := recordNumber(raw)
		if pos != owner || word+2 >= words {
			continue
		}
		expected := fmt.Sprintf("%s[%s[%d]..]", name, n, word+1)
		for _, s := range report {
			if list, ok := strings.CutPrefix(s, "main: free "); ok && slices.Contains(strings.Split(list, ", "), expected) {
				return true
			}
		}
	}
	return false
}

func recordRegisters(params functionParameters, records []bufferRecord) int {
	num := ta("num")
	mem := fun(num, num)
	r, h := mkVar("r", mem), mkVar("h", mem)
	state := r
	update := mkConst("UPDATE", fun(mem, num, num, mem))
	set := func(dst, v int) { state = apply(update, state, abiNumber(uint64(dst)), v) }
	reg := func(n int) int { return app(r, abiNumber(uint64(n))) }
	var shifts, fill [][2]int
	dst, src, index := 0, 0, 0
	for i := 0; i < len(params); i++ {
		if index < len(records) && records[index].Parameter == i {
			rec := records[index]
			index++
			if dst != src {
				shifts = append(shifts, [2]int{dst, reg(src)})
			}
			fill = append(fill, [2]int{dst + 1, abiNumber(uint64(rec.Words))})
			dst += 2
			for _, f := range rec.owners() {
				for _, at := range []int{f.Word, f.Word + 2} {
					n := abiNumber(uint64(at))
					addr := abiTerm("+", reg(src), abiTerm("*", abiNumber(8), n))
					fill = append(fill, [2]int{dst, n}, [2]int{dst, abiTerm("load", abiNumber(8), h, addr)})
					dst++
				}
				i++
			}
			src++
			continue
		}
		width := 1
		if strings.HasPrefix(params[i], "&") {
			width = 2
		}
		for j := 0; j < width; j++ {
			if dst != src {
				shifts = append(shifts, [2]int{dst, reg(src)})
			}
			src++
			dst++
		}
	}
	need(index == len(records) && dst <= 8, "record register layout exceeds the ABI")
	for i := len(shifts) - 1; i >= 0; i-- {
		set(shifts[i][0], shifts[i][1])
	}
	for _, f := range fill {
		set(f[0], f[1])
	}
	return lams([]int{r, h}, state)
}

func checkRecordImage(data []byte, types functionParameters, records []bufferRecord, stack uint64) {
	need(len(data) > 0 && len(data)%4 == 0 && natural(definition("buffer_size")) == uint64(len(data)), "invalid owner entry size")
	prefix, body := byteList("buffer_stub"), byteList("program_machine")
	need(len(prefix) > 0 && len(prefix)%4 == 0 && len(body) > 0 && natural(definition("program_size")) == uint64(len(body)), "invalid record body size")
	need(len(data) == len(prefix)+len(body) && bytes.Equal(data[:len(prefix)], prefix) && bytes.Equal(data[len(prefix):], body) &&
		bytes.Equal(data, byteList("buffer_machine")), "entry or body differs from the proved owner function")
	need(definition("buffer_regs") == recordRegisters(types, records), "unexpected header addresses, offsets or capacities")
	need(thaw(theorem("buffer_machine_code"))[0] == entryClaim(types, stack, true), "unexpected record entry, return or frame")
}

func contractParts(name string, args []int) map[int]bool {
	t := definition(name)
	for _, a := range args {
		need(items[t].kind == 'l', "invalid record contract binders")
		t = beta(app(t, a))
	}
	parts := map[int]bool{}
	var visit func(int)
	visit = func(goal int) {
		if abiHead(goal, "/\\") {
			xs := abiArgs(goal, "/\\", 2)
			visit(xs[0])
			visit(xs[1])
		} else {
			parts[goal] = true
		}
	}
	visit(t)
	return parts
}

func recordUniqueness(params functionParameters, output string, records []bufferRecord) []string {
	names := strings.Split(output, ",")
	num, seq := ta("num"), ta("seq")
	var args, a, b, original []int
	outputSlot := map[int]int{}
	for i, ty := range params {
		typ := seq
		if ty == "usize" {
			typ = num
		}
		v := mkVar(fmt.Sprintf("in%d", i), typ)
		args = append(args, v)
		if strings.HasPrefix(ty, "&mut ") {
			original = append(original, v)
			outputSlot[i] = len(a)
			a = append(a, mkVar(fmt.Sprintf("a%d", i), seq))
			b = append(b, mkVar(fmt.Sprintf("b%d", i), seq))
		}
	}
	ra, rb := mkVar("ra", num), mkVar("rb", num)
	a, b = append(a, ra), append(b, rb)
	pre := abiTerm("pel_main_requires", args...)
	left := abiTerm("pel_main_ensures", slices.Concat(args, a)...)
	right := abiTerm("pel_main_ensures", slices.Concat(args, b)...)
	start := contractParts("pel_main_requires", args)
	finish := contractParts("pel_main_ensures", slices.Concat(args, a))
	at := func(seq, idx int) int { return abiTerm("sq_at", seq, abiNumber(uint64(idx))) }
	length := func(seq int) int { return abiTerm("sq_len", seq) }
	upper := map[int]int{}
	for _, record := range records {
		k := record.Parameter
		begin, end := args[k], a[outputSlot[k]]
		need(start[mkEq(length(begin), abiNumber(uint64(record.Words)))], "missing exact header size")
		for _, field := range record.owners() {
			k++
			p, n, c := field.Word, field.Word+1, field.Word+2
			need(start[mkEq(at(begin, c), length(args[k]))] && start[op("<=", at(begin, n), at(begin, c))], "missing storage capacity or initialized length bound")
			need(finish[mkEq(at(end, p), at(begin, p))] && finish[mkEq(at(end, c), at(begin, c))] &&
				finish[op("<=", at(end, n), at(end, c))], "pointer, capacity or length frame missing from record contract")
			if _, arena := record.arena(); !arena {
				upper[outputSlot[k]] = at(end, n)
			}
		}
	}
	var claims []string
	check := func(label string, post int) {
		goal := abiBind("!", slices.Concat(args, a, b), op("==>", pre, op("==>", left, op("==>", right, post))))
		need(thaw(theorem(label))[0] == goal, "unexpected record uniqueness theorem "+label)
		claims = append(claims, label)
	}
	check("pel_main_unique", mkEq(ra, rb))
	for i, x := range names {
		label := "pel_main_unique_" + x
		hi := length(original[i])
		if bound, ok := upper[i]; ok {
			label += "_kept"
			hi = bound
		}
		j := mkVar("j", num)
		check(label, forall(j, op("==>", op("<", j, hi), mkEq(abiTerm("sq_at", a[i], j), abiTerm("sq_at", b[i], j)))))
	}
	return claims
}

func (p libraryPolicy) recordTypes() []bufferRecord {
	seen := map[string]bufferRecord{}
	var names []string
	for _, export := range p.Exports {
		if len(export.Records) == 0 {
			continue
		}
		need(export.Parameters != nil && export.Result == "" && len(export.Owners) == 0, "incompatible record function")
		expected := recordLayouts(export.Parameters.types(), export.Output)
		need(bytes.Equal(encoded(expected), encoded(export.Records)), "record layout differs from signature")
		for _, rec := range expected {
			if prev, ok := seen[rec.Name]; ok {
				need(rec.Words == prev.Words && slices.Equal(rec.Fields, prev.Fields), "inconsistent owner record layout across exports")
			} else {
				seen[rec.Name] = rec
				names = append(names, rec.Name)
			}
		}
	}
	sort.Strings(names)
	var types []bufferRecord
	for _, name := range names {
		types = append(types, seen[name])
	}
	return types
}

func (r bufferRecord) cType(library string) string {
	return "Pel_" + library + "_Record_" + r.Name
}

func (r bufferRecord) rustType() string {
	return "PelRecord" + r.Name
}

type bindingField struct {
	name, c, rust string
	word          int
}

func recordBinding(header, rust *strings.Builder, cName, rsName, assertion string, words int, fields []bindingField) {
	header.WriteString("typedef struct {\n")
	fmt.Fprintf(rust, "#[repr(C)]\npub struct %s {\n", rsName)
	for _, f := range fields {
		fmt.Fprintf(header, "    %s %s;\n", f.c, f.name)
		fmt.Fprintf(rust, "    pub %s: %s,\n", f.name, f.rust)
	}
	fmt.Fprintf(header, "} %s;\n", cName)
	rust.WriteString("}\nconst _: () = {\n")
	fmt.Fprintf(header, "%s(sizeof(%s) == %d, \"Pel size\");\n", assertion, cName, words*8)
	fmt.Fprintf(rust, "    assert!(::core::mem::size_of::<%s>() == %d);\n", rsName, words*8)
	for _, f := range fields {
		fmt.Fprintf(header, "%s(offsetof(%s, %s) == %d, \"Pel offset\");\n", assertion, cName, f.name, f.word*8)
		fmt.Fprintf(rust, "    assert!(::core::mem::offset_of!(%s, %s) == %d);\n", rsName, f.name, f.word*8)
	}
	rust.WriteString("};\n")
}

func (p libraryPolicy) recordBindings(header, rust *strings.Builder) {
	records := p.recordTypes()
	if len(records) == 0 {
		return
	}
	assertion := "PEL_" + strings.ToUpper(p.Name) + "_LAYOUT"
	fmt.Fprintf(header, "#ifdef __cplusplus\n#define %s static_assert\n#else\n#define %s _Static_assert\n#endif\n", assertion, assertion)
	seen := map[string]bool{}
	for _, rec := range records {
		var fields []bindingField
		for _, f := range rec.Fields {
			slot := bindingField{name: "field_" + f.Name, word: f.Word}
			switch f.Type {
			case "usize":
				slot.c, slot.rust = "size_t", "usize"
			case "u64":
				slot.c, slot.rust = "uint64_t", "u64"
			case "own [u8]", "own [u64]":
				bits := "8"
				if f.Type == "own [u64]" {
					bits = "64"
				}
				slot.c, slot.rust = "Pel_"+p.Name+"_BufferU"+bits, "PelBufferU"+bits
				if !seen[bits] {
					seen[bits] = true
					recordBinding(header, rust, slot.c, slot.rust, assertion, 3, []bindingField{
						{"data", "uint" + bits + "_t *", "*mut u" + bits, 0},
						{"len", "size_t", "usize", 1},
						{"cap", "size_t", "usize", 2},
					})
				}
			default:
				need(false, "unknown field in checked record")
			}
			fields = append(fields, slot)
		}
		recordBinding(header, rust, rec.cType(p.Name), rec.rustType(), assertion, rec.Words, fields)
	}
	fmt.Fprintf(header, "#undef %s\n", assertion)
}
