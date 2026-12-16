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
