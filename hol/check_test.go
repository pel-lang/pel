package main

import (
	"slices"
	"testing"
)

func fromBits(bits int) []int {
	var values []int
	for n := 0; bits > 0; n++ {
		if bits&1 != 0 {
			values = append(values, n*7)
		}
		bits >>= 1
	}
	return values
}

func TestHypothesesAndFreeVariables(t *testing.T) {
	for a := 0; a < 256; a++ {
		for b := 0; b < 256; b++ {
			x, y := fromBits(a), fromBits(b)
			if !slices.Equal(union(x, y), fromBits(a|b)) || subset(x, y) != (a&b == a) {
				t.Fatalf("invalid set operation on %v and %v", x, y)
			}
			if !slices.Equal(x, fromBits(a)) || !slices.Equal(y, fromBits(b)) {
				t.Fatal("an input set was changed")
			}
		}
	}
}

func TestSubstitutionsHaveSeparateTables(t *testing.T) {
	for i := 0; i < 100; i++ {
		clearTerms()
		x := mkVar("x", BOOL)
		y := mkVar("y", BOOL)
		z := mkVar("z", BOOL)
		term := mkEq(x, y)
		for _, replacement := range []int{z, y, z, x} {
			got := substitute(term, map[int]int{x: replacement}, []int{x})
			if got != mkEq(replacement, y) {
				t.Fatalf("incorrect substitution for %d", replacement)
			}
		}
	}
}

func TestMonomorphismIncludesHiddenArgumentTypes(t *testing.T) {
	for _, ty := range []int{BOOL, A, fun(A, BOOL), fun(BOOL, fun(IND, IND)), B, IND} {
		clearTerms()
		x := mkVar("x", ty)
		f := mkVar("f", fun(ty, BOOL))
		claim := app(f, x)
		wrapped := lam(fun(BOOL, BOOL), claim)
		restored := thaw(freeze(claim, wrapped))
		for _, term := range []int{x, f, claim, wrapped, mkEq(x, x), restored[0], restored[1]} {
			free := map[string]bool{}
			allTypeVars(term, map[int]bool{}, free)
			if monoTerm(term) != (len(free) == 0) {
				t.Fatalf("wrong ground flag on term %d of type %d", term, ty)
			}
		}
	}
}

func TestComputationChecksEachRequiredRule(t *testing.T) {
	for op := range computeArity {
		ids, names := computeRequirements[op], computeNeeds(op)
		if len(ids) == 0 || len(ids) != len(names) {
			t.Fatalf("missing computation requirements for %s", op)
		}
		for j, id := range ids {
			if computeRules[id][0] != names[j] {
				t.Fatalf("wrong equation for %s", op)
			}
		}
	}
}

func TestTermIdentitySurvivesGrowthAndResets(t *testing.T) {
	clearTerms()
	for k := 0; k < 5; k++ {
		clearTerms()
		ty := []int{A, BOOL, IND, B, BOOL}[k]
		f := mkVar("f", fun(ty, ty))
		ids := map[int]int{}
		for i := 0; i < 8192; i++ {
			n := (i * 337) % 8192
			if i == 4096 {
				n = int(^uint(0) >> 1)
			}
			b := bound(n, ty)
			a := app(f, b)
			if items[a].kind != 'a' || items[a].a != f || items[a].b != b || items[b].a != n || termType[a] != ty {
				t.Fatalf("wrong term for %d", n)
			}
			ids[n] = a
		}
		size := len(items)
		for n, want := range ids {
			if got := app(f, bound(n, ty)); got != want {
				t.Fatalf("wanted %d, got %d", want, got)
			}
		}
		if len(items) != size {
			t.Fatal("lookup added terms")
		}
	}
}
