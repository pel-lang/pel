package main

import (
	"strings"
	"testing"
)

func ownerRejected(t *testing.T, why string, f func()) {
	t.Helper()
	defer func() {
		r := recover()
		bad, ok := r.(Bad)
		if !ok || !strings.Contains(bad.why, why) {
			t.Fatalf("expected rejection %q, got %v", why, r)
		}
	}()
	f()
}

const ownerRequires = `(\x0. (\x1. (\x2. ((x1 <= (sq_len x0)) /\ (x1 <= x1)))))`
const ownerEnsures = `(\x0. (\x1. (\x2. (\x3. (\x4. ((x4 <= (sq_len x0)) /\ ((x1 <= x4) /\ (x4 <= (sq_len x3)))))))))`

func TestOwnerRecordFromContract(t *testing.T) {
	params := functionParameters{"&mut [u8]", "usize", "&[u8]"}
	r := ownerRecordFrom(params, 0, 3, 4, "pel__own_b", ownerRequires, ownerEnsures)
	if r.Name != "b" || r.Element != "u8" || r.Storage != 0 || r.Length == nil || *r.Length != 1 || r.Result != "length" {
		t.Fatalf("unexpected record %+v", r)
	}
	if got, want := ownerText(r), "owner b: u8 storage 0 length 1 result length; spare pel__own_b[result..]"; got != want {
		t.Fatalf("owner text %q, want %q", got, want)
	}
	c, rust := declarations(&params, r)
	if c != "uint8_t *b_data, size_t b_cap, size_t b_len, const uint8_t *a2, size_t n2" || rust != "b_data: *mut u8, b_cap: usize, b_len: usize, a2: *const u8, n2: usize" {
		t.Fatalf("declarations %q / %q", c, rust)
	}
	made := ownerRecordFrom(functionParameters{"&mut [u64]", "&[u64]"}, 0, 2, 3, "space", `(\x0. (\x1. T))`, `(\x0. (\x1. (\x2. (\x3. (x3 <= (sq_len x2))))))`)
	if made.Name != "space" || made.Length != nil || made.Element != "u64" || ownerOutput(made) != "space" {
		t.Fatalf("unexpected made record %+v", made)
	}
	if marks := spareMarks("pel__own_b"); len(marks) != 2 || marks[0] != "pel__new_b" || marks[1] != "pel__give_b" || spareMarks("space")[0] != "pel__made_space" {
		t.Fatalf("unexpected spare marks %v", marks)
	}
	if plain, _ := declarations(&params); plain != "uint8_t *a0, size_t n0, size_t a1, const uint8_t *a2, size_t n2" {
		t.Fatalf("declarations without owners changed: %q", plain)
	}
}

func TestOwnerRecordRejectsTamperedContracts(t *testing.T) {
	params := functionParameters{"&mut [u8]", "usize", "&[u8]"}
	noRequires := `(\x0. (\x1. (\x2. (x1 <= x1))))`
	ownerRejected(t, "owner length bound missing", func() { ownerRecordFrom(params, 0, 3, 4, "pel__own_b", noRequires, ownerEnsures) })
	weakRequires := `(\x0. (\x1. (\x2. ((x2 = x2) ==> (x1 <= (sq_len x0))))))`
	ownerRejected(t, "owner length bound missing", func() { ownerRecordFrom(params, 0, 3, 4, "pel__own_b", weakRequires, ownerEnsures) })
	noEnsures := `(\x0. (\x1. (\x2. (\x3. (\x4. (x1 <= x4))))))`
	ownerRejected(t, "owner result bound missing", func() { ownerRecordFrom(params, 0, 3, 4, "pel__own_b", ownerRequires, noEnsures) })
	ownerRejected(t, "owner length slot must follow", func() {
		ownerRecordFrom(functionParameters{"&mut [u8]", "&[u8]", "usize"}, 0, 3, 4, "pel__own_b", ownerRequires, ownerEnsures)
	})
	ownerRejected(t, "owner storage must be", func() {
		ownerRecordFrom(functionParameters{"&[u8]", "usize", "&[u8]"}, 0, 3, 4, "pel__own_b", ownerRequires, ownerEnsures)
	})
	ownerRejected(t, "owner result bound missing", func() { ownerRecordFrom(params, 0, 3, 2, "pel__own_b", ownerRequires, ownerEnsures) })
}
