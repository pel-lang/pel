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

func (p policy) publicParameters() *functionParameters {
	if pairSignature(p.Result) {
		need((p.Output == pairSlot || strings.HasPrefix(loanSlot(p.Output), "pel__loan_")) && p.StackWords == 0 && len(p.Records) == 0 && len(p.Owners) == 0 && p.Format == functionFormat &&
			p.Stack >= 32 && p.Stack%16 == 0 && p.Law == "" && p.Protocol == "" && p.ReadWindow == "", "invalid public Result layout")
		params := resultParameters(p.Parameters, p.Output)
		source := sliceResult(params, p.Output)
		if source == nil {
			need(strings.HasPrefix(p.Result, "Result<"), "missing public slice source")
		} else {
			need(source.signature() == p.Result, "public slice origin or element type differs")
		}
		return &params
	}
	if p.StackWords == 0 {
		return p.Parameters
	}
	need(p.StackWords <= 254 && stackLayout(p.Parameters.types()) && len(p.Records) == 0 && len(p.Owners) == 0 &&
		p.Format == functionFormat && p.Result == "" && p.Output == "" && p.Stack >= 32 && p.Stack%16 == 0,
		"invalid public stack argument layout")
	params := make(functionParameters, p.StackWords+8)
	for i := range params {
		params[i] = "usize"
	}
	return &params
}

func (p policy) functionApproval() string {
	text := p.publicParameters().approval(p.Result)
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
	aggregateBinding(header, rust, cName, rsName, assertion, words*8, 8, fields)
}

func aggregateBinding(header, rust *strings.Builder, cName, rsName, assertion string, bytes, unit int, fields []bindingField) {
	header.WriteString("typedef struct {\n")
	fmt.Fprintf(rust, "#[repr(C)]\npub struct %s {\n", rsName)
	for _, f := range fields {
		fmt.Fprintf(header, "    %s %s;\n", f.c, f.name)
		fmt.Fprintf(rust, "    pub %s: %s,\n", f.name, f.rust)
	}
	fmt.Fprintf(header, "} %s;\n", cName)
	rust.WriteString("}\nconst _: () = {\n")
	fmt.Fprintf(header, "%s(sizeof(%s) == %d, \"Pel size\");\n", assertion, cName, bytes)
	fmt.Fprintf(rust, "    assert!(::core::mem::size_of::<%s>() == %d);\n", rsName, bytes)
	for _, f := range fields {
		fmt.Fprintf(header, "%s(offsetof(%s, %s) == %d, \"Pel offset\");\n", assertion, cName, f.name, f.word*unit)
		fmt.Fprintf(rust, "    assert!(::core::mem::offset_of!(%s, %s) == %d);\n", rsName, f.name, f.word*unit)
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

type valueField struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type valueSignature struct {
	Parameters []string `json:"parameters"`
	Result     string   `json:"result"`
}

type valueInterface struct {
	Types     map[string][]valueField   `json:"types"`
	Functions map[string]valueSignature `json:"functions"`
	Callbacks map[string][]string       `json:"callbacks,omitempty"`
}

type valueShape struct {
	size, align int
	fields      []bindingField
}

var valueName = regexp.MustCompile(`^[A-Z][A-Za-z0-9]{0,39}$`)

func (v *valueInterface) shape(name string) valueShape {
	fields, ok := v.Types[name]
	need(valueName.MatchString(name) && ok && len(fields) > 0 && len(fields) <= 16, "unknown value type or invalid field count")
	var result valueShape
	seen := map[string]bool{}
	for _, f := range fields {
		need(validIdentifier(f.Name) && !seen[f.Name], "invalid or duplicate value field")
		seen[f.Name] = true
		w := map[string]int{"u8": 1, "u16": 2, "u32": 4, "u64": 8, "usize": 8}[f.Type]
		need(w != 0 && result.size%w == 0, "unsupported value field type or implicit padding")
		c := fmt.Sprintf("uint%d_t", w*8)
		if f.Type == "usize" {
			c = "size_t"
		}
		result.fields = append(result.fields, bindingField{"field_" + f.Name, c, f.Type, result.size})
		result.size += w
		if result.align < w {
			result.align = w
		}
	}
	need(result.size == 8 || result.size == 16, "a value must fill one or two registers without padding")
	return result
}

func (p libraryPolicy) checkValues(dual bool) {
	v := p.Values
	need(len(v.Types) > 0 && len(v.Types) <= 64 && len(v.Functions) == len(p.Exports) && len(v.Callbacks) <= 64, "invalid value interface size")
	used := map[string]bool{}
	for name, sig := range v.Functions {
		export, ok := p.Exports[p.Name+"_"+name]
		need(ok && validIdentifier(name) && (export.Format == functionFormat || export.Format == portableFormat) &&
			len(export.Records) == 0 && len(export.Owners) == 0 && sig.Parameters != nil && len(sig.Parameters) <= 8, "value signature needs a concrete plain function")
		var params functionParameters
		regs := 0
		for _, t := range sig.Parameters {
			switch t {
			case "i32", "usize":
				regs++
				params = append(params, t)
			case "&[u8]", "&mut [u8]", "&[u64]", "&mut [u64]":
				regs += 2
				params = append(params, t)
			default:
				used[t] = true
				words := v.shape(t).size / 8
				for _, field := range v.Types[t] {
					need(field.Type == "usize", "value parameters need word fields")
				}
				for i := 0; i < words; i++ {
					params = append(params, "usize")
				}
				regs += words
			}
		}
		need(regs <= 8 && (!dual || regs <= 6) && slices.Equal(params, export.Parameters.types()), "value parameters differ from proved registers")
		result := sig.Result
		if result != "i32" && result != "usize" {
			need(v.shape(result).size == 8, "value result must fill one register")
			used[result] = true
			result = "usize"
		}
		need((result == "usize" && export.Result == "") || result == export.Result, "value result differs from proved register")
	}
	need(len(used) == len(v.Types), "unused value type")
	for name, targets := range v.Callbacks {
		need(valueName.MatchString(name) && len(targets) > 0 && len(targets) <= len(p.Exports), "invalid callback family")
		first := v.Functions[targets[0]]
		seen := map[string]bool{}
		for _, target := range targets {
			sig, ok := v.Functions[target]
			need(ok && !seen[target] && sig.Result == first.Result && slices.Equal(sig.Parameters, first.Parameters), "unknown, duplicate or incompatible callback")
			seen[target] = true
		}
	}
}

func (p libraryPolicy) valueType(name string) (string, string) {
	switch name {
	case "usize":
		return "size_t", "usize"
	case "i32":
		return "int32_t", "i32"
	}
	return "Pel_" + p.Name + "_Value_" + name, "PelValue" + name
}

type valueDecl struct {
	cArgs, rustArgs, rustTypes, cReturn, rustReturn string
}

func (p libraryPolicy) valueDeclaration(name string) valueDecl {
	sig := p.Values.Functions[name]
	var c, r, types []string
	for i, t := range sig.Parameters {
		if strings.HasPrefix(t, "&") {
			qual, ptr := "const ", "const"
			if strings.HasPrefix(t, "&mut ") {
				qual, ptr = "", "mut"
			}
			bits := "8"
			if strings.HasSuffix(t, "[u64]") {
				bits = "64"
			}
			c = append(c, fmt.Sprintf("%suint%s_t *a%d, size_t n%d", qual, bits, i, i))
			r = append(r, fmt.Sprintf("a%d: *%s u%s, n%d: usize", i, ptr, bits, i))
			types = append(types, "*"+ptr+" u"+bits, "usize")
		} else {
			cname, rname := p.valueType(t)
			c = append(c, fmt.Sprintf("%s a%d", cname, i))
			r = append(r, fmt.Sprintf("a%d: %s", i, rname))
			types = append(types, rname)
		}
	}
	if len(c) == 0 {
		c = append(c, "void")
	}
	cr, rr := p.valueType(sig.Result)
	return valueDecl{strings.Join(c, ", "), strings.Join(r, ", "), strings.Join(types, ", "), cr, rr}
}

func (p libraryPolicy) valueBindings(header, rust *strings.Builder) {
	if p.Values == nil {
		return
	}
	var names []string
	for n := range p.Values.Types {
		names = append(names, n)
	}
	sort.Strings(names)
	assertion := "PEL_" + strings.ToUpper(p.Name) + "_LAYOUT"
	header.WriteString("#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__\n#error Pel values require little endian\n#endif\n")
	fmt.Fprintf(header, "#ifdef __cplusplus\n#define %s static_assert\n#else\n#define %s _Static_assert\n#endif\n", assertion, assertion)
	fmt.Fprintf(header, "%s(sizeof(size_t) == 8, \"Pel word size\");\n", assertion)
	rust.WriteString("#[cfg(not(all(target_pointer_width = \"64\", target_endian = \"little\")))]\ncompile_error!(\"Pel values require 64-bit little endian\");\n")
	for _, name := range names {
		cn, rn := p.valueType(name)
		shape := p.Values.shape(name)
		rust.WriteString("#[derive(Clone, Copy)]\n")
		aggregateBinding(header, rust, cn, rn, assertion, shape.size, 1, shape.fields)
		fmt.Fprintf(header, "#ifdef __cplusplus\n%s(alignof(%s) == %d, \"Pel alignment\");\n#else\n%s(_Alignof(%s) == %d, \"Pel alignment\");\n#endif\n", assertion, cn, shape.align, assertion, cn, shape.align)
		fmt.Fprintf(rust, "const _: () = assert!(::core::mem::align_of::<%s>() == %d);\n", rn, shape.align)
	}
	fmt.Fprintf(header, "#undef %s\n", assertion)
}

func (p libraryPolicy) callbackBindings(header, rust *strings.Builder) {
	if p.Values == nil {
		return
	}
	var names []string
	for name := range p.Values.Callbacks {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		entries := p.Values.Callbacks[name]
		d := p.valueDeclaration(entries[0])
		cn := "Pel_" + p.Name + "_Callback_" + name
		rn := "PelCallback" + name
		fmt.Fprintf(header, "typedef %s (*%s)(%s);\nstatic inline %s %s_get(size_t index) {\n    switch (index) {\n", d.cReturn, cn, d.cArgs, cn, cn)
		fmt.Fprintf(rust, "pub type %s = unsafe extern \"C\" fn(%s) -> %s;\npub struct PelTable%s;\nimpl PelTable%s {\n    pub fn get(index: usize) -> ::core::option::Option<%s> {\n        match index {\n", rn, d.rustTypes, d.rustReturn, name, name, rn)
		for i, target := range entries {
			fmt.Fprintf(header, "        case %d: return %s_%s;\n", i, p.Name, target)
			fmt.Fprintf(rust, "            %d => ::core::option::Option::Some(%s_%s),\n", i, p.Name, target)
		}
		fmt.Fprintf(header, "        default: return (%s)0;\n    }\n}\n", cn)
		rust.WriteString("            _ => ::core::option::Option::None,\n        }\n    }\n}\n")
	}
}
