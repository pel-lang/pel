package main

import (
	"strings"
	"testing"
)

const lineOutput = "pel__record_4_0_4_Line_b_4_text_n_3_cut,pel__field_0_0_text"

func TestBufferLayout(t *testing.T) {
	params := functionParameters{"&mut [u64]", "&mut [u8]", "usize"}
	r := recordLayouts(params, lineOutput)
	if len(r) != 1 || r[0].Words != 4 || r[0].Name != "Line" || r[0].Fields[1] != (recordMember{"cut", "usize", 3}) {
		t.Fatalf("wrong record layout %+v", r)
	}
	c, rust := exportDeclarations("fields", &params, nil, r)
	if c != "Pel_fields_Record_Line *a0, size_t a1" || rust != "a0: *mut PelRecordLine, a1: usize" {
		t.Fatalf("unexpected calling convention %q %q", c, rust)
	}
	params = functionParameters{"usize", "&mut [u64]", "&mut [u8]", "&mut [u64]", "usize"}
	r = recordLayouts(params, "pel__record_6_1_4_Pair_b_1_a_w_1_b,pel__field_0_1_a,pel__field_3_1_b")
	c, rust = exportDeclarations("fields", &params, nil, r)
	if c != "size_t a0, Pel_fields_Record_Pair *a1, size_t a2" || rust != "a0: usize, a1: *mut PelRecordPair, a2: usize" {
		t.Fatalf("unexpected mixed width ABI %q %q", c, rust)
	}
}

func TestMalformedRecordRejections(t *testing.T) {
	params := functionParameters{"&mut [u64]", "&mut [u8]"}
	for _, x := range [][3]string{
		{"4_0_4", "3_0_4", "wrong buffer count"},
		{"4_0_4", "4_1_4", "position or size"},
		{"4_Line", "7_Line", "record field layout"},
		{"4_Line", "4_9ine", "record identifier"},
		{"_n_3_cut", "_b_4_text", "duplicate owner record field"},
		{"_b_4", "_e_4", "unsupported record field"},
		{"_b_4", "_w_4", "wrong owner data parameter"},
		{"field_0", "field_1", "wrong owner storage slot"},
		{"_4_0", "_04_0", "layout number"},
	} {
		ownerRejected(t, x[2], func() { recordLayouts(params, strings.Replace(lineOutput, x[0], x[1], 1)) })
	}
	ownerRejected(t, "missing record output", func() { recordLayouts(params, "other") })
	ownerRejected(t, "record header missing", func() { recordLayouts(params, "other,pel__field_0_0_text") })
	ownerRejected(t, "exclusive word slice", func() { recordLayouts(functionParameters{"&mut [u8]", "&mut [u8]"}, lineOutput) })
	other := strings.Replace(lineOutput, "3_cut", "3_cat", 1)
	p := libraryPolicy{Name: "p", Exports: map[string]policy{
		"p_first":  {Parameters: &params, Output: lineOutput, Records: recordLayouts(params, lineOutput)},
		"p_second": {Parameters: &params, Output: other, Records: recordLayouts(params, other)},
	}}
	ownerRejected(t, "inconsistent owner record layout", func() { p.abi() })
	p.Exports["p_second"].Records[0].Name = "unsafe"
	ownerRejected(t, "record layout differs from signature", func() { p.abi() })
}

func TestRecordExhaustsRegisters(t *testing.T) {
	params := functionParameters{"&mut [u64]", "&mut [u8]", "&mut [u64]", "&mut [u8]"}
	if params.outputs() != 4 {
		t.Fatal("four independent outputs required")
	}
	params = append(params, "usize")
	ownerRejected(t, "unsupported function register layout", func() { params.outputs() })
}

func TestFieldReadPermissions(t *testing.T) {
	clearTerms()
	original := consts
	defer func() {
		clearTerms()
		consts = original
	}()
	consts = map[string]int{
		"=": original["="], "0": IND, "BIT0": fun(IND, IND), "BIT1": fun(IND, IND),
		"+": fun(IND, IND, IND), "*": fun(IND, IND, IND), "MOD": fun(IND, IND, IND),
		"<": fun(IND, IND, BOOL), "<=": fun(IND, IND, BOOL), "/\\": fun(BOOL, BOOL, BOOL),
	}
	r := mkVar("r", fun(IND, IND))
	n := abiNumber
	reg := func(i uint64) int { return app(r, n(i)) }
	scalar := map[int]bool{reg(2): true, reg(3): true, reg(4): true}
	sum := func(a, b int) int { return abiTerm("+", a, b) }
	stride := func(k uint64, i int) int { return abiTerm("*", n(k), i) }
	at := reg(2)
	offset := sum(sum(sum(at, stride(16, reg(3))), stride(2, reg(4))), n(10))
	if got := windowBound(offset, r, scalar); got != "(r 2 + 16 * r 3 + 2 * r 4 + 10)" {
		t.Fatalf("unexpected offset %s", got)
	}
	align := func(x int, k uint64) int { return mkEq(abiTerm("MOD", x, n(k)), n(0)) }
	limit := op("<=", sum(at, n(80)), reg(1))
	row, col := op("<", reg(3), n(4)), op("<", reg(4), n(3))
	guard := abiAll(limit, align(at, 8), row, col)
	want := ` /\ r 2 + 80 <= r 1 /\ MOD (r 2) 8 = 0 /\ r 3 < 4 /\ r 4 < 3`
	if got := fieldGuards(guard, reg(1), 1, scalar); got != want {
		t.Fatalf("unexpected guard %s", got)
	}
	ownerRejected(t, "slice length", func() { fieldGuards(guard, reg(0), 0, scalar) })
	for _, a := range []int{align(at, 0), align(at, 3), align(at, 32), align(reg(3), 8)} {
		ownerRejected(t, "invalid field alignment", func() { fieldGuards(abiAll(limit, a), reg(1), 1, scalar) })
	}
	ownerRejected(t, "empty field array", func() { fieldGuards(abiAll(limit, op("<", reg(3), n(0))), reg(1), 1, scalar) })
	ownerRejected(t, "empty layout", func() { fieldGuards(op("<=", n(0), reg(1)), reg(1), 1, scalar) })
	ownerRejected(t, "scalar register", func() { fieldGuards(abiAll(limit, op("<", reg(0), n(2))), reg(1), 1, scalar) })
	for _, x := range []int{stride(0, reg(2)), stride(8, reg(1)), stride(2, n(4))} {
		ownerRejected(t, "stride and scalar", func() { windowBound(x, r, scalar) })
	}
}

func TestDiscriminatedWindows(t *testing.T) {
	clearTerms()
	original := consts
	defer func() {
		clearTerms()
		consts = original
	}()
	consts = map[string]int{
		"=": original["="], "0": IND, "BIT0": fun(IND, IND), "BIT1": fun(IND, IND),
		"+": fun(IND, IND, IND), "/\\": fun(BOOL, BOOL, BOOL), "\\/": fun(BOOL, BOOL, BOOL),
	}
	h := mkVar("h", fun(IND, IND))
	p := mkVar("p", IND)
	at := abiNumber(20)
	next := abiNumber(21)
	tail := mkEq(at, next)
	guard := func(address, byte int, tag uint64, rest int) int {
		return op("\\/", mkEq(p, address), abiAll(mkEq(app(h, byte), abiNumber(tag)), rest))
	}
	check := func(t int) (int, string, string) {
		return tagConditions(t, p, h, 2, func(idx int) string {
			if idx == at {
				return "20"
			}
			return "21"
		})
	}
	whole := guard(at, at, 255, guard(next, next, 0, tail))
	body, prefix, suffix := check(whole)
	if body != tail || prefix != "(p = r 2 + 20 \\/ h (r 2 + 20) = 255 /\\ (p = r 2 + 21 \\/ h (r 2 + 21) = 0 /\\ " || suffix != "))" {
		t.Fatalf("unexpected tag range %s%s", prefix, suffix)
	}
	ownerRejected(t, "permitted tag byte", func() { check(guard(at, next, 0, tail)) })
	ownerRejected(t, "outside byte range", func() { check(guard(next, next, 256, tail)) })
	for i := 0; i < 31; i++ {
		whole = guard(at, at, 0, whole)
	}
	ownerRejected(t, "too many nested", func() { check(whole) })
}

func sampleValues() libraryPolicy {
	params := functionParameters{"&[u8]", "usize", "usize"}
	fn := policy{Format: portableFormat, X86: "test", Parameters: &params}
	sig := valueSignature{[]string{"&[u8]", "Bounds"}, "Result"}
	return libraryPolicy{Name: "sample", Exports: map[string]policy{"sample_first": fn, "sample_last": fn},
		Values: &valueInterface{
			Types: map[string][]valueField{
				"Bounds": {{"lo", "usize"}, {"hi", "usize"}},
				"Result": {{"a", "u8"}, {"b", "u8"}, {"reason", "u16"}, {"count", "u32"}},
			},
			Functions: map[string]valueSignature{"first": sig, "last": sig},
			Callbacks: map[string][]string{"Seek": {"last", "first"}},
		}}
}

func TestValueLayoutBindings(t *testing.T) {
	p := sampleValues()
	if p.abi() != portableValuesABI {
		t.Fatal("lost second target")
	}
	v := p.Values.shape("Result")
	if v.size != 8 || v.align != 4 || v.fields[2].word != 2 || v.fields[3].word != 4 {
		t.Fatalf("unexpected layout %+v", v)
	}
	var c, r strings.Builder
	p.valueBindings(&c, &r)
	p.callbackBindings(&c, &r)
	if !strings.Contains(c.String(), "case 0: return sample_last;") || !strings.Contains(r.String(), "0 => ::core::option::Option::Some(sample_last)") ||
		!strings.Contains(c.String(), "offsetof(Pel_sample_Value_Result, field_count) == 4") ||
		!strings.Contains(r.String(), "offset_of!(PelValueBounds, field_hi) == 8") {
		t.Fatal("wrong value interface")
	}
	for k, e := range p.Exports {
		e.X86 = ""
		e.Format = functionFormat
		p.Exports[k] = e
	}
	if p.abi() != valuesABI {
		t.Fatal("wrong single target")
	}
}

func TestValueInterfaceRejections(t *testing.T) {
	for _, tc := range []struct {
		reason string
		change func(v *valueInterface)
	}{
		{"implicit padding", func(v *valueInterface) { v.Types["Result"][1].Type = "u32" }},
		{"unknown value type", func(v *valueInterface) { delete(v.Types, "Result") }},
		{"unused value type", func(v *valueInterface) { v.Types["Extra"] = v.Types["Result"] }},
		{"parameters need word fields", func(v *valueInterface) { v.Types["Bounds"][1].Type = "u64" }},
		{"duplicate value field", func(v *valueInterface) { v.Types["Result"][1].Name = "a" }},
		{"parameters differ", func(v *valueInterface) { v.Functions["first"].Parameters[0] = "&mut [u8]" }},
		{"result must fill one register", func(v *valueInterface) { v.Functions["first"] = valueSignature{[]string{"&[u8]", "Bounds"}, "Bounds"} }},
		{"incompatible callback", func(v *valueInterface) { v.Callbacks["Seek"][1] = "last" }},
		{"incompatible callback", func(v *valueInterface) { v.Callbacks["Seek"][0] = "elsewhere" }},
		{"invalid callback family", func(v *valueInterface) { v.Callbacks["Seek"] = []string{} }},
		{"invalid callback family", func(v *valueInterface) { v.Callbacks["not_a_type"] = []string{"first"} }},
		{"invalid value interface size", func(v *valueInterface) { delete(v.Functions, "last") }},
	} {
		p := sampleValues()
		tc.change(p.Values)
		ownerRejected(t, tc.reason, func() { p.abi() })
	}
}

func TestValueCountLimit(t *testing.T) {
	p := sampleValues()
	params := functionParameters{"usize", "usize", "usize", "usize", "usize", "usize", "usize", "usize"}
	for k, e := range p.Exports {
		e.Parameters = &params
		p.Exports[k] = e
	}
	for k := range p.Values.Functions {
		p.Values.Functions[k] = valueSignature{[]string{"Bounds", "Bounds", "Bounds", "Bounds"}, "Result"}
	}
	ownerRejected(t, "parameters differ", func() { p.abi() })
	for k, e := range p.Exports {
		e.X86 = ""
		e.Format = functionFormat
		p.Exports[k] = e
	}
	if p.abi() != valuesABI {
		t.Fatal("should fit exactly on ARM64")
	}
}

func TestNativeStackEntry(t *testing.T) {
	args := functionParameters{"usize", "usize", "usize", "usize", "usize", "usize", "&[u64]"}
	base := policy{Format: functionFormat, Parameters: &args, Stack: 32}
	if base.publicParameters() != &args {
		t.Fatal("ordinary word slice changed")
	}
	for _, tail := range []uint64{1, 2, 8, 12, 254} {
		p := base
		p.StackWords = tail
		external := p.publicParameters()
		n := int(tail) + 8
		c, rust := exportDeclarations("native", external, nil, nil)
		if n != len(*external) || strings.Count(c, "size_t ") != n || strings.Count(rust, ": usize") != n ||
			strings.Contains(c, "*") || strings.Contains(rust, "*") || strings.Count(p.functionApproval(), "usize") != n+1 {
			t.Fatalf("unexpected published signature: %q %q", c, rust)
		}
	}
	base.StackWords = 1
	for _, change := range []func(*policy){
		func(p *policy) { p.StackWords = 255 },
		func(p *policy) { p.StackWords = ^uint64(0) },
		func(p *policy) { p.Stack = 16 },
		func(p *policy) { p.Stack = 40 },
		func(p *policy) { p.Format = portableFormat },
		func(p *policy) { p.Result = "i32" },
		func(p *policy) { p.Output = "write" },
		func(p *policy) { p.Records = []bufferRecord{{}} },
		func(p *policy) { p.Owners = []ownerRecord{{}} },
		func(p *policy) { p.Parameters = nil },
		func(p *policy) { p.Parameters = &functionParameters{"usize", "&[u64]"} },
		func(p *policy) {
			p.Parameters = &functionParameters{"usize", "usize", "usize", "usize", "usize", "usize", "&mut [u64]"}
		},
	} {
		p := base
		change(&p)
		ownerRejected(t, "invalid public stack argument layout", func() { p.publicParameters() })
	}
}

func TestResultEntry(t *testing.T) {
	params := functionParameters{"&[u8]", "&[u64]", "usize", "usize", "&mut [u64]"}
	base := policy{Format: functionFormat, Parameters: &params, Result: pairResult, Output: pairSlot, Stack: 32}
	if got := base.functionApproval(); got != "ARM64 function (&[u8], &[u64], usize, usize) -> "+pairResult {
		t.Fatalf("Result approval exposes hidden storage %q", got)
	}
	for size := 0; size <= 6; size++ {
		p := base
		args := make(functionParameters, size+1)
		for i := 0; i < size; i++ {
			args[i] = "usize"
		}
		args[size] = "&mut [u64]"
		p.Parameters = &args
		published := p.publicParameters()
		c, rs := exportDeclarations("results", published, nil, nil)
		if len(*published) != size || strings.Count(c, "size_t ") != size || strings.Count(rs, ": usize") != size ||
			strings.Contains(c, "*") || strings.Contains(rs, "*") || (size == 0 && (c != "void" || rs != "")) {
			t.Fatalf("wrong arguments %d %q %q", size, c, rs)
		}
	}
	for _, change := range []func(*policy){
		func(p *policy) { p.Stack = 16 },
		func(p *policy) { p.Stack = 40 },
		func(p *policy) { p.StackWords = 1 },
		func(p *policy) { p.Owners = []ownerRecord{{}} },
		func(p *policy) { p.Records = []bufferRecord{{}} },
		func(p *policy) { p.Format = portableFormat },
		func(p *policy) { p.Output = "out" },
		func(p *policy) { p.ReadWindow = "r" },
		func(p *policy) { p.Law = "law" },
		func(p *policy) { p.Protocol = "p" },
	} {
		p := base
		change(&p)
		ownerRejected(t, "invalid public Result layout", func() { p.publicParameters() })
	}
	for _, args := range []functionParameters{{}, {"&[u64]"}, {"&mut [u8]"}, {"&mut [u8]", "&mut [u64]"}, {"&mut [u64]", "usize"}} {
		p := base
		p.Parameters = &args
		ownerRejected(t, "invalid Result storage", func() { p.publicParameters() })
	}
	ownerRejected(t, "invalid Result argument", func() { resultParameters(&functionParameters{"i32", "&mut [u64]"}, pairSlot) })
	ownerRejected(t, "unsupported function register layout", func() {
		resultParameters(&functionParameters{"&[u8]", "&[u8]", "&[u8]", "usize", "&mut [u64]"}, pairSlot)
	})
	if (libraryPolicy{Exports: map[string]policy{"plain": {Format: functionFormat}, "pair": base}}).abi() != pairABI {
		t.Fatal("missing mixed Result library ABI")
	}
}
