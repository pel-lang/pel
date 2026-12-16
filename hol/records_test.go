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
