package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"testing/iotest"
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

func TestEditGraphLifetime(t *testing.T) {
	previous := editGraph{"root": &editNode{steps: 1}}
	stage := editStage{"code": {node: previous["root"]}}
	session := editSession{graph: previous, history: editHistory{"saved": {previous["root"]}}, pending: &editCapture{id: "1", prepared: stage}}
	clearTerms()
	mkVar("x", BOOL)
	session.trim()
	if len(session.graph) != 1 || len(session.history) != 1 || len(items) != 0 || len(stage) != 1 {
		t.Fatal("small edit lost its cache or leaked scratch terms")
	}
	old := tv("'temporary")
	mkVar("tmp", old)
	arity["temporary"] = 1
	consts["held"] = old
	for i := len(tyItems); i <= 65536; i++ {
		tv(fmt.Sprintf("'temporary%d", i))
	}
	session.trim()
	if len(session.graph) != 0 || len(session.history) != 0 || len(tyItems) >= 16 || len(arity) != 3 || len(consts) != 2 || len(stage) != 0 || session.pending.prepared == nil {
		t.Fatal("type vocabulary grew beyond the lifetime of its proof cache")
	}
	if BOOL != ta("bool") || IND != ta("ind") || A != tv("'a") || B != tv("'b") ||
		consts["="] != fun(A, A, BOOL) || consts["@"] != fun(fun(A, BOOL), A) {
		t.Fatal("wrong primitives after recycling type vocabulary")
	}
	x := mkVar("x", BOOL)
	if termType[mkEq(x, x)] != BOOL {
		t.Fatal("invalid type after restart")
	}
}

func TestEditHashOrderAndFailures(t *testing.T) {
	dir := t.TempDir()
	var paths, expected []string
	for i := 0; i < 17; i++ {
		name := filepath.Join(dir, fmt.Sprint(i))
		data := bytes.Repeat([]byte{byte(i)}, (i*17681)%280000)
		if err := os.WriteFile(name, data, 0600); err != nil {
			t.Fatal(err)
		}
		paths = append(paths, name)
		expected = append(expected, fmt.Sprintf("%x", sha256.Sum256(data)))
	}
	for i := 0; i < 3; i++ {
		if got, n := editHashes(paths, nil); !slices.Equal(got, expected) || n != 0 {
			t.Fatal("concurrent hash results are out of order")
		}
		slices.Reverse(paths)
		slices.Reverse(expected)
	}
	if err := os.Remove(paths[5]); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if _, ok := recover().(Bad); !ok {
			t.Fatal("missing input did not fail the request")
		}
	}()
	editHashes(paths, nil)
}

func rejectTerm(t *testing.T, f func()) {
	t.Helper()
	defer func() {
		if _, ok := recover().(Bad); !ok {
			t.Errorf("expected a rejected proof")
		}
	}()
	f()
}

func TestEquationsAndPropositions(t *testing.T) {
	clearTerms()
	x, y := mkVar("x", BOOL), mkVar("y", BOOL)
	p, q := mkEq(x, y), mkEq(y, x)
	for _, pair := range [][2]int{{x, y}, {p, q}, {x, x}, {y, y}} {
		a, b := pair[0], pair[1]
		left := equation([]int{p}, a, b)
		right := assertion([]int{q}, mkEq(b, a))
		for _, v := range []thm{left, assertion(left.hyps, left.conclusion())} {
			l, r := v.sides()
			if l != a || r != b || mkEq(a, b) != v.conclusion() {
				t.Fatal("equation differs")
			}
			out := step("TRANS", []string{"0", "1"}, []thm{v, right}, nil, nil)
			if out.conclusion() != mkEq(a, a) || !slices.Equal(out.hyps, union([]int{p}, []int{q})) {
				t.Fatal("wrong transitivity result")
			}
			via := step("EQMP", []string{"0", "1"}, []thm{v, assertion([]int{a}, a)}, nil, nil)
			if via.conclusion() != b || !slices.Equal(via.hyps, union([]int{a}, []int{p})) {
				t.Fatal("wrong equality elimination")
			}
		}
	}
	z := mkVar("z", IND)
	rejectTerm(t, func() { assertion(nil, z) })
	rejectTerm(t, func() { equation(nil, x, z) })
	rejectTerm(t, func() { equation(nil, bound(0, BOOL), x) })
	rejectTerm(t, func() { equation(nil, x, bound(1, BOOL)) })
	rejectTerm(t, func() { assertion(nil, x).sides() })
	rejectTerm(t, func() {
		step("TRANS", []string{"0", "0"}, []thm{equation(nil, p, q)}, nil, nil)
	})
	rejectTerm(t, func() {
		step("EQMP", []string{"0", "1"}, []thm{equation(nil, x, y), assertion(nil, y)}, nil, nil)
	})
}

func TestEquationSubstitution(t *testing.T) {
	clearTerms()
	x, y := mkVar("x", A), mkVar("y", A)
	p := mkEq(x, y)
	for _, v := range []thm{equation([]int{p}, x, y), assertion([]int{p}, p)} {
		r := step("INST", []string{"0", "0", "1"}, []thm{v}, nil, []int{x, y})
		if r.conclusion() != mkEq(y, y) || !slices.Equal(r.hyps, []int{mkEq(y, y)}) {
			t.Fatal("incorrect term substitution")
		}
		retyped := step("INSTTYPE", []string{"0", tyItems[A].name, "0"}, []thm{v}, []int{IND}, nil)
		want := mkEq(mkVar("x", IND), mkVar("y", IND))
		if retyped.conclusion() != want || !slices.Equal(retyped.hyps, []int{want}) {
			t.Fatal("incorrect type substitution")
		}
		rejectTerm(t, func() {
			step("ABS", []string{"0", "0"}, []thm{v}, nil, []int{x})
		})
	}
}

func replayPieces(t *testing.T, path, text string, old *obligations, inputs ...*delta) *reuse {
	t.Helper()
	if err := os.WriteFile(path, []byte(proofHeader+text+"end\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := &reuse{old: old}
	st := &state{axioms: map[string]bool{}, reuse: r}
	_, steps, _, hash := readDelta(path, inputs, st)
	if hash != fmt.Sprintf("%x", sha256.Sum256([]byte(proofHeader+text+"end\n"))) || r.saved > steps || r.hits > r.count {
		t.Fatal("invalid obligation accounting")
	}
	return r
}

func TestObligationDependencies(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "work.holproof")
	start := "begin\nta bool\nv q 0\nASSUME 0\nseal 1 0\n"
	tail := "begin\nSEALED 1\nseal 2 0\nbegin\nSEALED 2\nseal 3 0\n"
	a := replayPieces(t, path, start+tail, nil)
	if a.hits != 0 || len(a.next.proofs) != 2 {
		t.Fatal("did not retain the two used obligations")
	}
	b := replayPieces(t, path, start+tail, a.next)
	if b.hits != 2 || b.saved != 2 {
		t.Fatal("unchanged obligations were not reused")
	}
	different := "begin\nta bool\nta fun 0 0\nta fun 0 1\nv p 0\nv q 0\nc = 2\na 2 0\na 3 1\nASSUME 4\nASSUME 0\nEQMP 0 1\nseal 1 2\n"
	c := replayPieces(t, path, different+tail, b.next)
	if c.hits != 0 || len(c.next.proofs["begin\nSEALED 1\nseal 2 0\n"].result.ends) != 3 {
		t.Fatal("a different hypothesis set was reused for the same conclusion")
	}
	d := replayPieces(t, path, start+tail, c.next)
	if d.hits != 0 || len(d.next.proofs["begin\nSEALED 1\nseal 2 0\n"].result.ends) != 2 {
		t.Fatal("restored assumptions did not invalidate the previous sequent")
	}
	rejectTerm(t, func() { replayPieces(t, path, tail, b.next) })
	rejectTerm(t, func() { replayPieces(t, path, start+start+tail, b.next) })
	rejectTerm(t, func() { replayPieces(t, path, start+"begin\nSEALED 9\nseal 2 0\n", b.next) })
	rejectTerm(t, func() { replayPieces(t, path, start+"REFL 3\n"+tail, b.next) })
	rejectTerm(t, func() { replayPieces(t, path, start+tail+"begin\n", b.next) })
	rejectTerm(t, func() { replayPieces(t, path, start+tail[:len(tail)-1], b.next) })
	if replayPieces(t, path, start+tail, b.next).hits != 2 {
		t.Fatal("a failed replay corrupted the last valid cache")
	}
}

func TestObligationEnvironment(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "work.holproof")
	clearTerms()
	x, y := mkVar("x", BOOL), mkVar("y", BOOL)
	first, second := freeze(mkEq(x, x)), freeze(mkEq(y, y))
	for _, rule := range []string{"DEF", "NAMED", "ABSREP", "REPABS"} {
		env := newDelta()
		ctx := env.named
		switch rule {
		case "DEF":
			env.consts["fact"] = BOOL
			ctx = env.defs
		case "ABSREP", "REPABS":
			ctx = env.typedefs
			first.ends = append(first.ends[:1], first.ends[0])
			second.ends = append(second.ends[:1], second.ends[0])
		}
		ctx["fact"] = first
		text := "begin\n" + rule + " fact\nseal 1 0\nbegin\nSEALED 1\nseal 2 0\n"
		r := replayPieces(t, path, text, nil, env)
		if replayPieces(t, path, text, r.next, env).hits != 1 {
			t.Fatal("missing hit", rule)
		}
		ctx["fact"] = second
		if replayPieces(t, path, text, r.next, env).hits != 0 {
			t.Fatal("a different import was accepted", rule)
		}
		delete(ctx, "fact")
		rejectTerm(t, func() { replayPieces(t, path, text, r.next, env) })
	}
	env := newDelta()
	env.consts["value"] = BOOL
	text := "begin\nta bool\nc value 0\nASSUME 0\nseal 1 0\nbegin\nSEALED 1\nseal 2 0\n"
	a := replayPieces(t, path, text, nil, env)
	env.consts["value"] = IND
	rejectTerm(t, func() { replayPieces(t, path, text, a.next, env) })
	env.consts["value"] = BOOL
	env.arity["added"] = 1
	if replayPieces(t, path, text, a.next, env).hits != 0 {
		t.Fatal("type signature changed")
	}
}

func TestFrozenSharedSubterms(t *testing.T) {
	for i := 0; i < 6; i++ {
		clearTerms()
		ty := []int{A, BOOL, IND}[i%3]
		x := mkVar("x", ty)
		f := mkVar("f", fun(ty, ty))
		p := x
		for k := 0; k < (1 << (2 * i)); k++ {
			p = app(f, p)
		}
		body := mkEq(p, x)
		binder := abstract(x, body)
		roots := []int{p, x, body, binder, body, p}
		frozen := freeze(roots...)
		for j := range 5 {
			if j != 0 {
				clearTerms()
				mkVar(fmt.Sprint("different", j), IND)
			}
			got := thaw(frozen)
			if got[2] != mkEq(got[0], got[1]) || got[3] != abstract(got[1], got[2]) ||
				got[2] != got[4] || got[5] != got[0] || !slices.Equal(thaw(freeze(got...)), got) {
				t.Fatal("shared subterms or binding changed")
			}
		}
	}
}

func TestEditGraphRetention(t *testing.T) {
	dir := t.TempDir()
	path := func(name string) string { return filepath.Join(dir, name) }
	root := &editNode{steps: 4}
	chain := func(dep *editNode) *editNode { return &editNode{uses: []*editNode{dep}, steps: 3, cost: 1024} }
	a := chain(root)
	b := chain(a)
	c := chain(b)
	x := chain(root)
	previous := editGraph{"outside": root, path("z"): a, path("y"): b, path("x"): c, path("t"): x, "other": chain(root)}
	next := editGraph{"outside": root}
	next.extend(previous, dir, 48<<20)
	if len(next) != 5 || next[path("x")] != c || c.age != 1 || next["other"] != nil {
		t.Fatal("lost valid local nodes or imported another workspace")
	}
	fresh := chain(root)
	replaced := editGraph{"outside": root, path("z"): fresh}
	replaced.extend(next, dir, 48<<20)
	if len(replaced) != 3 || replaced[path("t")] != x || replaced[path("z")] != fresh || x.age != 2 {
		t.Fatal("retained transitive descendants with a different dependency identity")
	}
	small := editGraph{"outside": root}
	small.extend(replaced, dir, 1024+len(path("z")))
	if len(small) != 2 || small[path("z")] != fresh || fresh.age != 1 {
		t.Fatal("wrong retained graph over memory budget")
	}
	for range 32 {
		empty := editGraph{"outside": root}
		empty.extend(small, dir, 48<<20)
		small = empty
	}
	if len(small) != 1 {
		t.Fatal("inactive edit survived expiration")
	}
	all := editGraph{}
	for i := range 200 {
		all[path(fmt.Sprint(i))] = chain(root)
	}
	active := editGraph{"outside": root}
	active.extend(all, dir, 48<<20)
	if len(active) != 129 {
		t.Fatal("wrong retained graph size")
	}
}

func TestLocalProofSnapshot(t *testing.T) {
	path := filepath.Join(t.TempDir(), "a.holproof")
	data := proofHeader + "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\nend\n"
	sha := func(text string) string {
		return fmt.Sprintf("%x", sha256.Sum256([]byte(text)))
	}
	check := func(text string, size int64, digest string) string {
		t.Helper()
		if err := os.WriteFile(path, []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
		f, err := os.Open(path)
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		return proofText(f, size, digest)
	}
	n := int64(len(data))
	for _, size := range []int64{-1, n - 1, n + 1, 8<<20 + 1, localSnapshot + 1} {
		rejectTerm(t, func() { check(data, size, sha(data)) })
	}
	rejectTerm(t, func() { check(data[:len(data)-1], n, sha(data)) })
	rejectTerm(t, func() { check(data+"!", n, sha(data)) })
	rejectTerm(t, func() { check(data, n, sha(strings.Replace(data, "p 0", "q 0", 1))) })
	read := check(data, n, sha(data))
	full := strings.Repeat("abcde\n", (8<<20)/6) + "xy"
	if len(full) != 8<<20 || check(full, 8<<20, sha(full)) != full || read != data {
		t.Fatal("the captured proof aliases later reads")
	}
}

func TestEditReplayAgreesWithBatch(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "example.holproof")
	start := "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\n"
	end := "begin\nSEALED 1\nseal 2 0\n"
	saved := replayPieces(t, path, start+end, nil)
	type outcome struct {
		steps  int
		lemmas int
		sha    string
		live   int
	}
	replay := func(text string, reuse *reuse, snapshot bool) (result outcome) {
		t.Helper()
		if err := os.WriteFile(path, []byte(proofHeader+text+"end\n"), 0600); err != nil {
			t.Fatal(err)
		}
		defer func() {
			if e := recover(); e != nil {
				if _, ok := e.(Bad); !ok {
					panic(e)
				}
				result = outcome{}
			}
		}()
		st := &state{axioms: map[string]bool{}, reuse: reuse}
		if snapshot {
			st.digest = fmt.Sprintf("%x", sha256.Sum256([]byte(proofHeader+text+"end\n")))
		}
		_, steps, lemmas, digest := readDelta(path, nil, st)
		return outcome{steps, lemmas, digest, st.live}
	}
	valid := []string{
		start + end,
		strings.Replace(start+end, "v p 0", "v "+strings.Repeat("p", (1<<20)+4)+" 0", 1),
	}
	invalid := []string{start + end[:len(end)-1], start + end + "begin\n", start + end + end, end,
		start + "begin\n\tSEALED\t0001\nseal 2 0\n",
		start + "begin\n\u2003SEALED\u20091\nseal 2 0\n",
		strings.ReplaceAll(start+end, "\n", "\r\n"),
		strings.Replace(start+end, "v p 0", "v p 0000000000000000", 1),
		start + "begin\n" + strings.Repeat(" ", (1<<20)+4) + "SEALED 1\nseal 2 0\n",
		start + end + "end\n", start + "end\n" + end,
		start + "begin\nseal 3 0\n", start + "\n" + end, start + end + "ta bool\n"}
	for _, name := range []string{"0", "9", "١", "１", "1x", "-1", "+1", "00.5", "", "18446744073709551616"} {
		invalid = append(invalid, start+strings.Replace(end, "SEALED 1", "SEALED "+name, 1))
	}
	for _, text := range append(valid, invalid...) {
		want := replay(text, nil, false)
		if (want.sha != "") != slices.Contains(valid, text) {
			t.Fatalf("unexpected batch verdict for %.100q", text)
		}
		for _, capture := range []bool{false, true} {
			for _, r := range []*reuse{{}, {old: saved.next}} {
				if got := replay(text, r, capture); got != want {
					t.Fatalf("replay disagrees for %.100q: %v != %v", text, got, want)
				}
			}
		}
	}
}

func TestEditScratchErasesHypotheses(t *testing.T) {
	var buf tables
	buf.termIds = []int{1, 2}
	buf.thms = []thm{{hyps: []int{7}}, {hyps: []int{8}}}
	buf.thms = buf.thms[:1]
	buf.release()
	if len(buf.thms) != 0 || cap(buf.thms) != 2 || len(buf.termIds) != 0 {
		t.Fatal("lost reusable capacity or kept live terms")
	}
	for _, th := range buf.thms[:cap(buf.thms)] {
		if th.hyps != nil {
			t.Fatal("previous hypotheses are still reachable")
		}
	}
	buf.typeIds = make([]int, 0, 65537)
	buf.release()
	if cap(buf.typeIds)+cap(buf.thms)+cap(buf.termIds) != 0 {
		t.Fatal("oversized scratch was retained")
	}
}

func TestDetachedObligationsDoNotAuthorizeFiles(t *testing.T) {
	defer enter(nil)
	dir := t.TempDir()
	path := filepath.Join(dir, "f_body.holproof")
	start := "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\n"
	tail := "begin\nSEALED 1\nseal 2 0\nbegin\nSEALED 2\nseal 3 0\n"
	seen := replayPieces(t, path, start+tail, nil)
	root := &editNode{hash: "old"}
	body := &editNode{uses: []*editNode{root}, exports: newDelta(), local: seen.next, hash: "digest", evidence: "report", steps: 3}
	previous := editGraph{"source": root, path: body}
	next := editGraph{"source": {hash: "new"}}
	next.extend(previous, dir, 48<<20)
	held := next[path]
	if held == nil || held.age != 1 || held.local != seen.next || held.uses != nil || held.exports != nil ||
		held.hash != "" || held.evidence != "" || held.steps != 0 || held.axioms != nil {
		t.Fatal("detached obligations must not represent a verified file or retain old imports")
	}
	if replayPieces(t, path, start+tail, held.local).hits != 2 {
		t.Fatal("lost unaffected obligations")
	}
	changed := strings.Replace(start, "v p", "v q", 1)
	if replayPieces(t, path, changed+tail, held.local).hits != 0 {
		t.Fatal("accepted obligations from another proof context")
	}
	rejectTerm(t, func() { replayPieces(t, path, tail, held.local) })
	rejectTerm(t, func() { replayPieces(t, path, start+strings.Replace(tail, "SEALED 1", "SEALED 7", 1), held.local) })
	small := editGraph{}
	small.extend(previous, dir, held.weight()+len(path)-1)
	if len(small) != 0 {
		t.Fatal("budget ignored")
	}
	for range 32 {
		other := editGraph{}
		other.extend(next, dir, 48<<20)
		next = other
	}
	if len(next) != 0 {
		t.Fatal("inactive obligations survived eviction")
	}
}

func TestRenumberedProofsTrackActualPremises(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "m.holproof")
	makeProof := func(one, two, id, left, right, who, step string) string {
		return "begin\nta bool\nv p 0\nASSUME 0\nseal " + one + " 0\n" +
			"begin\nta bool\nv " + who + " 0\nASSUME 0\nseal " + two + " 0\n" +
			"begin\nSEALED " + left + "\nSEALED " + right + "\n" + step + "\nseal " + id + " 2\n" +
			"begin\nSEALED " + id + "\nseal 100 0\n"
	}
	first := makeProof("1", "2", "3", "1", "2", "q", "DEDUCT 0 1")
	moved := makeProof("12", "987654321", "4000", "12", "987654321", "q", "DEDUCT 0 1")
	old := replayPieces(t, path, first, nil)
	hit := replayPieces(t, path, moved, old.next)
	if hit.hits != 3 || hit.saved != 5 || len(hit.next.proofs) != 3 {
		t.Fatal("lost a proof after a local numbering change", hit.hits, hit.saved)
	}
	if replayPieces(t, path, first, hit.next).hits != 3 || replayPieces(t, path, first, old.next).hits != 3 {
		t.Fatal("renumbering modified the previous cache")
	}
	tests := []struct {
		text string
		hits int
	}{
		{makeProof("12", "13", "14", "13", "12", "q", "DEDUCT 0 1"), 2},
		{makeProof("12", "13", "14", "12", "13", "r", "DEDUCT 0 1"), 1},
		{makeProof("12", "13", "14", "12", "13", "q", "DEDUCT 1 0"), 2},
		{strings.Replace(moved, "seal 4000 2", "seal 4000 0", 1), 2},
	}
	for _, v := range tests {
		fresh := replayPieces(t, path, v.text, nil)
		got := replayPieces(t, path, v.text, old.next)
		if got.hits != v.hits || len(got.next.proofs) != len(fresh.next.proofs) {
			t.Fatal("wrong number of reused fragments", got.hits, v.hits)
		}
		for raw, want := range fresh.next.proofs {
			o := got.next.proofs[raw]
			if o == nil || o.id != want.id || !slices.Equal(o.result.nodes, want.result.nodes) || !slices.Equal(o.result.ends, want.result.ends) {
				t.Fatal("fresh replay disagrees with renumbered proof")
			}
		}
	}
	for _, damaged := range []string{
		makeProof("11", "12", "13", "11", "14", "q", "DEDUCT 0 1"),
		makeProof("11", "12", "11", "11", "12", "q", "DEDUCT 0 1"),
		makeProof("11", "12", "13", "-11", "12", "q", "DEDUCT 0 1"),
		makeProof("11", "12", "13", "11", "12", "q", "TRANS 0 1"),
		makeProof("11", "12", "13", "11", "12", "q", "DEDUCT 0 5"),
		strings.Replace(moved, "SEALED 12\n", "SEALED 12\t\n", 1),
		strings.Replace(moved, "SEALED 12\n", "SEALED 012\n", 1),
		strings.Replace(moved, "SEALED 12\n", "SEALED 12\nbegin\n", 1),
		strings.Replace(moved, "seal 4000 2", "seal 4000 3", 1),
		strings.Replace(moved, "seal 4000 2", "seal 4000 -1", 1),
		strings.Replace(moved, "seal 4000 2", "seal 4000 2\nASSUME 0", 1),
	} {
		for _, previous := range []*obligations{nil, old.next, hit.next} {
			rejectTerm(t, func() { replayPieces(t, path, damaged, previous) })
		}
	}
}

func TestStagedReplayRechecksBytesAndEveryEdge(t *testing.T) {
	defer enter(nil)
	dir := t.TempDir()
	stem := func(name string) string { return filepath.Join(dir, name) }
	proof := func(name string) string { return stem(name) + ".holproof" }
	write := func(path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	text := func(p string) string {
		return proofHeader + "begin\nta bool\nv " + p + " 0\nASSUME 0\nseal 1 0\nend\n"
	}
	for _, name := range []string{"base", "part", "f_code", "f_body"} {
		write(proof(name), text(name))
	}
	write(stem("part.uses"), stem("base.lib")+"\n")
	write(stem("f_code.uses"), stem("part.lib")+"\n")
	write(stem("f_body.uses"), stem("f_code.lib")+"\n")
	var scratch tables
	previous := editGraph{}
	staged := editStage{}
	plan := planEdit(proof("f_code"), "f")
	plan.collect = staged
	old, _, first := previous.read(plan, &scratch, nil)
	if len(staged) != 3 || first.Steps == 0 || first.Hits != 0 || first.Replayed != first.Steps {
		t.Fatal("incomplete staged work")
	}
	previous.trim()
	finish := func() (editGraph, editReport) {
		plan := planEdit(proof("f_body"), "f")
		plan.prepared = staged
		current, _, result := previous.read(plan, &scratch, nil)
		return current, result
	}
	full, summary := finish()
	if len(previous) != 0 || full[proof("f_code")] != old[proof("f_code")] || summary.Hits != 0 ||
		summary.Replayed != summary.Steps || summary.Steps <= first.Steps {
		t.Fatal("staged nodes must stay private and count once")
	}
	for _, name := range []string{"f_code", "part", "base"} {
		write(proof(name), text("changed"))
		changed, _ := finish()
		if changed[proof("f_code")] == old[proof("f_code")] ||
			changed[proof("f_code")].evidence == old[proof("f_code")].evidence {
			t.Fatal("stale dependency", name)
		}
		write(proof(name), "pel-hol-0\n")
		rejectTerm(t, func() { finish() })
		write(proof(name), text(name))
	}
	write(stem("f_code.uses"), stem("base.lib")+"\n")
	changed, _ := finish()
	if len(changed) != 3 || changed[proof("f_code")] == old[proof("f_code")] {
		t.Fatal("changed dependency list")
	}
	write(stem("f_code.uses"), stem("f_body.lib")+"\n")
	rejectTerm(t, func() { finish() })
}

func TestEditHistoryRestoresExactDependencies(t *testing.T) {
	defer enter(nil)
	dir := t.TempDir()
	files := func(name string) string { return filepath.Join(dir, name) }
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(files(name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	proof := func(name, variable string) {
		write(name+".holproof", proofHeader+"begin\nta bool\nv "+variable+" 0\nASSUME 0\nseal 1 0\nend\n")
	}
	proof("base", "a")
	proof("side", "s")
	write("side.uses", "")
	proof("f_code", "c")
	proof("f_body", "b")
	code, body := files("f_code.holproof"), files("f_body.holproof")
	edges := files("base.lib") + "\n" + files("side.lib") + "\n"
	write("f_code.uses", edges)
	write("f_body.uses", files("f_code.lib")+"\n")
	var scratch tables
	var history editHistory
	current := editGraph{}
	next := func(save bool) (editGraph, editReport) {
		t.Helper()
		graph, _, result := current.read(planEdit(body, "f"), &scratch, history)
		if save {
			graph.extend(current, dir, 48<<20)
			history = history.update(current, graph, dir, 32<<20)
			current = graph
		}
		return graph, result
	}
	old, first := next(true)
	if first.Hits != 0 || first.Replayed != first.Steps {
		t.Fatal("cold request reused evidence")
	}
	proof("f_code", "d")
	changed, second := next(true)
	if second.Hits != 2 || changed[body] == old[body] || changed[code] == old[code] {
		t.Fatal("updated dependency reused an old result")
	}
	write("f_code.holproof", proofHeader+"begin\nASSUME 99\n")
	rejectTerm(t, func() { next(false) })
	proof("f_code", "c")
	write("f_code.uses", files("side.lib")+"\n"+files("base.lib")+"\n")
	reordered, r := next(false)
	if r.Hits != 2 || reordered[code] == old[code] || reordered[body] == old[body] {
		t.Fatal("historical replay ignored dependency order")
	}
	write("f_code.uses", edges)
	proof("base", "w")
	moved, r := next(false)
	if r.Hits != 1 || moved[code] == old[code] || moved[body] == old[body] {
		t.Fatal("historical replay ignored a transitive replacement")
	}
	proof("base", "a")
	restored, r := next(true)
	if r.Hits != 4 || r.Replayed != 0 || restored[code] != old[code] || restored[body] != old[body] {
		t.Fatal("restoring exact bytes failed to recover the checked graph")
	}
	proof("f_code", "d")
	if again, r := next(true); r.Hits != 4 || again[body] != changed[body] {
		t.Fatal("second direction lost its evidence")
	}
}

func TestBoundedEditHistory(t *testing.T) {
	dir := t.TempDir()
	name := func(i int) string { return filepath.Join(dir, fmt.Sprint(i)) }
	base := &editNode{hash: "base", exports: &delta{}}
	active := editGraph{"root": base}
	previous := editGraph{"root": base}
	for i := range 200 {
		p := name(i)
		active[p] = &editNode{hash: "new", exports: &delta{}}
		previous[p] = &editNode{hash: "old", exports: &delta{}, uses: []*editNode{base}, cost: 1024}
	}
	var history editHistory
	if small := history.update(previous, active, dir, 1023); len(small) != 0 {
		t.Fatal("history exceeded byte limit")
	}
	if other := history.update(previous, active, t.TempDir(), 32<<20); len(other) != 0 {
		t.Fatal("history crossed workspace boundary")
	}
	history = history.update(previous, active, dir, 32<<20)
	if len(history) != 128 {
		t.Fatal("wrong historical slot limit")
	}
	for range 32 {
		history = history.update(active, active, dir, 32<<20)
	}
	if len(history) != 0 {
		t.Fatal("oldest versions outlived the retention period")
	}
	p := name(0)
	previous = editGraph{p: {hash: "old", exports: &delta{}, uses: []*editNode{base},
		local: &obligations{source: 1 << 24}}}
	history = history.update(previous, active, dir, 4096)
	entry := history.match(p, "old", []*editNode{base})
	if entry == nil || entry.local != nil || history.match(p, "old", nil) != nil {
		t.Fatal("history kept stale obligation storage or lost the dependency binding")
	}
	delete(active, "root")
	if retained := history.update(active, active, dir, 4096); len(retained) != 0 {
		t.Fatal("kept an orphaned historical proof")
	}
}

func TestObligationWindows(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "large.holproof")
	first := "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\n"
	end := "begin\nSEALED 1\nseal 2 0\nbegin\nSEALED 2\nseal 3 0\n"
	gap := func(n, bytes int) string {
		return fmt.Sprintf("begin\nta bool\nv x%s 0\nASSUME 0\nseal %d 0\n", strings.Repeat("x", bytes), n)
	}
	var prefix strings.Builder
	prefix.WriteString(first)
	for i := 0; i < 8; i++ {
		prefix.WriteString(gap(4+i, 1<<20))
	}
	text := prefix.String() + end
	a := replayPieces(t, path, text, nil)
	b := replayPieces(t, path, text, a.next)
	if !a.windowed || !b.windowed || b.hits != 2 || b.saved != 2 || b.next.source != 0 || b.next.size > 16<<20 {
		t.Fatal("large proof windows were not retained separately", b.hits, b.saved)
	}
	change := strings.Replace(text, "v p 0", "v q 0", 1)
	if c := replayPieces(t, path, change, b.next); c.hits != 0 {
		t.Fatal("ignored a changed hypothesis in an earlier window")
	}
	rejectTerm(t, func() { replayPieces(t, path, strings.Replace(text, "seal 10 0", "seal 10 1", 1), b.next) })
	rejectTerm(t, func() { replayPieces(t, path, text[:len(text)-1], b.next) })
	if c := replayPieces(t, path, text, b.next); c.hits != 2 {
		t.Fatal("a failed window changed the previous proof")
	}
	padded := gap(8, localWindow) + first + end
	d := replayPieces(t, path, padded, b.next)
	if !d.windowed || d.hits != 2 || d.saved != 2 {
		t.Fatal("an oversized block disabled replay of later windows")
	}
	rejectTerm(t, func() { replayPieces(t, path, strings.Replace(padded, "seal 8 0", "seal 8 1", 1), d.next) })
}

func TestCapturedWindowsRevalidateInputAndPremises(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "body.holproof")
	prefix := proofHeader + "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\nbegin\nSEALED 1\nseal 2 0\n"
	tail := "begin\nta bool\nv " + strings.Repeat("p", localWindow) + " 0\nSEALED 2\nseal 3 0\nend\n"
	text := prefix + tail
	changed := strings.Replace(text, "v p 0", "v q 0", 1)
	check := func(data, expected string, old *obligations) *reuse {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
		st := &state{axioms: map[string]bool{}, reuse: &reuse{old: old}, digest: fmt.Sprintf("%x", sha256.Sum256([]byte(expected)))}
		_, steps, _, got := readDelta(path, nil, st)
		if steps != 3 || got != st.digest {
			t.Fatal("wrong snapshot")
		}
		return st.reuse
	}
	saved := check(text, text, nil)
	rejectTerm(t, func() { check(changed, text, saved.next) })
	broken := strings.Replace(text, "seal 3 0", "seal 3 1", 1)
	rejectTerm(t, func() { check(broken, broken, saved.next) })
	if check(changed, changed, saved.next).hits != 0 {
		t.Fatal("retained stale premises")
	}
	if r := check(text, text, saved.next); !r.windowed || r.hits != 2 || r.next.source != 0 || r.next.size > 16<<20 {
		t.Fatal("wrong windowed reuse", r.hits)
	}
}

func TestSmallObligationsShareImmutableStorage(t *testing.T) {
	defer enter(nil)
	enter(nil)
	r := &reuse{}
	f := frozen{nodes: make([]node, 5000), ends: []int{1}}
	p := &obligation{result: f, reads: []premise{{proof: f}, {proof: f}}}
	raw := strings.Repeat("x", 1<<20)
	r.retain(raw, p)
	r.retain(raw[1:], p)
	if r.next.size < 240000 || r.next.size > 242000 || len(r.charged) != 1 {
		t.Fatal("charged shared input repeatedly", r.next.size)
	}
	r.next.size = 8 << 20
	r.retain("c", &obligation{result: frozen{nodes: make([]node, 3), ends: []int{1}}})
	if len(r.charged) != 1 || len(r.next.proofs) != 2 {
		t.Fatal("retained more than the local storage budget")
	}
}

func TestSharedPremisesHaveOneStorageCharge(t *testing.T) {
	defer enter(nil)
	enter(nil)
	f := frozen{nodes: make([]node, 1000), ends: []int{1}}
	r := &reuse{windowed: true}
	p := &obligation{result: f, reads: []premise{{proof: f}, {proof: f}}}
	r.retain("a", p)
	if r.next.size < 48000 || r.next.size > 49000 {
		t.Fatal("charged the same storage more than once", r.next.size)
	}
	used := r.next.size
	r.retain("b", p)
	if r.next.size-used >= 1000 {
		t.Fatal("did not recognize stored premise")
	}
	clone := frozen{nodes: make([]node, 1000), ends: []int{1}}
	r.retain("c", &obligation{result: clone})
	if r.next.size-used < 48000 {
		t.Fatal("equal contents with separate storage need separate charges")
	}
	count := len(r.charged)
	r.next.size = 16 << 20
	r.retain("d", &obligation{result: frozen{nodes: make([]node, 1000), ends: []int{1}}})
	if _, ok := r.next.proofs["d"]; ok || len(r.charged) != count {
		t.Fatal("retained a rejected obligation")
	}
}

func TestBuiltinTypesAreThoseOfTheirLaws(t *testing.T) {
	enter(nil)
	defer enter(nil)
	arity["num"] = 0
	number := ta("num")
	use := func() {
		st := &state{}
		st.termIds = []int{mkConst("T", BOOL)}
		st.compute([]string{"0", "0", "0", "0"})
	}
	for _, name := range builtinNames {
		consts[name], _ = builtinType(name, number)
	}
	consts["COND"] = fun(BOOL, B, B, B)
	use()
	for _, name := range builtinNames {
		right := consts[name]
		for _, wrong := range []int{A, fun(A, number), fun(BOOL, A, B, A), fun(number, BOOL)} {
			consts[name] = wrong
			rejectTerm(t, checkBuiltinTypes)
		}
		consts[name] = right
	}
	use()
	delete(arity, "num")
	rejectTerm(t, checkBuiltinTypes)
}

func TestComputeProgramIsBoundToOneTable(t *testing.T) {
	enter(nil)
	defer enter(nil)
	consts["T"], consts["F"], consts["result"] = BOOL, BOOL, BOOL
	st := &state{}
	fill := func(reverse bool) {
		line("test", 1, "begin", nil, st)
		if st.program != nil || st.parameters != nil {
			t.Fatal("program escaped block")
		}
		yes, no := mkConst("T", BOOL), mkConst("F", BOOL)
		key := mkConst("result", BOOL)
		st.termIds = append(st.termIds, key, yes, no, mkVar("v", BOOL))
		if reverse {
			yes, no = no, yes
		}
		st.thms = append(st.thms, equation(nil, key, yes), equation(nil, key, no), assertion([]int{yes}, mkEq(key, no)))
	}
	check := func(args []string, want int) {
		t.Helper()
		line("test", 2, "COMPUTE", args, st)
		left, right := st.thms[len(st.thms)-1].sides()
		if left != st.termIds[num(args[0])] || right != st.termIds[want] {
			t.Fatal("wrong computation", args, left, right)
		}
	}
	fill(false)
	args := []string{"0", "0", "1", "0", "0"}
	check(args, 1)
	program := st.program
	if program == nil {
		t.Fatal("no checked equations")
	}
	program.fuel, program.cells = 0, 0
	args[0] = "2"
	check(args, 2)
	if st.program != program || program.fuel != 39999999 || program.cells != 4000000 {
		t.Fatal("equations were discarded or evaluation budgets carried over")
	}
	args[0] = "3"
	rejectTerm(t, func() { line("test", 3, "COMPUTE", args, st) })
	args[0], args[3] = "0", "1"
	check(args, 2)
	if st.program == program {
		t.Fatal("changed theorem did not invalidate program")
	}
	for _, bad := range [][]string{
		{"0", "0", "1", "2", "0"},
		{"0", "0", "1", "1", "0", "0"},
		{"0", "0", "1", "1"},
		{"0", "0", "0", "0"},
		{"0", "1", "1", "0", "0"},
		{"0", "0", "1", "1", "1", "2"},
	} {
		rejectTerm(t, func() { line("test", 4, "COMPUTE", bad, st) })
	}
	check(args, 2)
	fill(true)
	check(args, 1)
	st.resetBlock()
	if st.program != nil || st.parameters != nil {
		t.Fatal("program escaped trace")
	}
}

func TestComputeProgramChecksConstructorsAndArguments(t *testing.T) {
	enter(nil)
	defer enter(nil)
	consts["left"], consts["right"] = IND, IND
	consts["wrap"] = fun(IND, IND)
	st := &state{}
	st.resetBlock()
	x := mkConst("left", IND)
	y := mkConst("right", IND)
	f := mkConst("wrap", fun(IND, IND))
	st.termIds = []int{x, y, f, app(f, x)}
	use := func(key ...string) { line("test", 1, "COMPUTE", key, st) }
	use("0", "0", "0", "2", "2", "0")
	first := st.program
	use("3", "0", "0", "2", "2", "0")
	if st.program != first {
		t.Fatal("identical constructor references did not reuse a program")
	}
	rejectTerm(t, func() { use("1", "0", "0", "2", "2", "0") })
	rejectTerm(t, func() { use("2", "0", "0", "2", "2", "0") })
	rejectTerm(t, func() { use("0", "0", "0", "2", "2", "1") })
	rejectTerm(t, func() { use("0", "0", "0", "2", "0", "0") })
	rejectTerm(t, func() { use("0", "0", "0", "2", "2", "3") })
	use("1", "0", "0", "2", "2", "1")
	if st.program == first {
		t.Fatal("new constructor list used old program")
	}
}

func TestEarlyObligationsOnlyCoverFinalBytesAndPremises(t *testing.T) {
	defer enter(nil)
	dir := t.TempDir()
	path := filepath.Join(dir, "f_body.holproof")
	start := "begin\nta bool\nv q 0\nASSUME 0\nseal 1 0\n"
	next := "begin\nSEALED 1\nseal 2 0\n"
	end := "begin\nSEALED 2\nseal 3 0\n"
	base, side := &editNode{hash: "a"}, &editNode{hash: "b"}
	uses := []*editNode{base, side}
	build := func(parts ...string) *editPreview {
		enter(nil)
		local := &reuse{windowed: true, previewing: true}
		st := &state{reuse: local, axioms: map[string]bool{}}
		st.startProof()
		for _, raw := range parts {
			previewBlock(path, st, raw)
		}
		return &editPreview{path: path, uses: uses, local: local.next}
	}
	checked := build(start, next)
	replay := func(early *editPreview, where, text string, deps []*editNode) *reuse {
		t.Helper()
		raw := []byte(proofHeader + text + "end\n")
		if err := os.WriteFile(path, raw, 0600); err != nil {
			t.Fatal(err)
		}
		local := &reuse{}
		early.bind(where, deps, local)
		want := fmt.Sprintf("%x", sha256.Sum256(raw))
		st := &state{reuse: local, axioms: map[string]bool{}, digest: want}
		_, steps, _, got := readDelta(path, nil, st)
		if got != want || local.hits != 0 || local.saved != 0 || local.prechecked > steps {
			t.Fatal("wrong replay accounting")
		}
		return local
	}
	text := start + next + end
	if got := replay(checked, path, text, uses); got.prechecked != 2 || got.count != 3 {
		t.Fatal("missing early work", got)
	}
	if got := replay(build(start), path, text, uses); got.prechecked != 1 {
		t.Fatal("unfinished prefix", got)
	}
	for _, deps := range [][]*editNode{nil, {base}, {side, base}, {base, side, base}, {base, {hash: "b"}}} {
		if got := replay(checked, path, text, deps); got.prechecked != 0 {
			t.Fatal("different imports", deps)
		}
	}
	if replay(checked, path+".old", text, uses).prechecked != 0 {
		t.Fatal("different body")
	}
	changed := strings.Replace(text, "v q 0", "v r 0", 1)
	if replay(checked, path, changed, uses).prechecked != 0 {
		t.Fatal("changed premise")
	}
	if replay(checked, path, strings.Replace(text, "SEALED 1", "tv 'a\nSEALED 1", 1), uses).prechecked != 1 {
		t.Fatal("nonidentical bytes")
	}
	for _, damaged := range []string{
		next + end, start + next + next, text[:len(text)-1], text + "begin\n", start + next + "begin\nSEALED 4\nseal 3 0\n",
		strings.Replace(text, "ASSUME 0", "ASSUME 1", 1),
		strings.Replace(text, "SEALED 1", "SEALED  1", 1),
		strings.Replace(text, "seal 2 0", "seal 2 9", 1),
	} {
		rejectTerm(t, func() { replay(checked, path, damaged, uses) })
	}
	for _, invalid := range []string{start + next, start[:len(start)-1], next, "begin\nseal 1 0\n", strings.Replace(start, "ASSUME 0", "define d 0", 1),
		strings.Replace(start, "ta bool", "begin \nta bool", 1), strings.Replace(start, "seal 1 0", "seal 1 0 1", 1)} {
		rejectTerm(t, func() { build(invalid) })
	}
	if replay(checked, path, text, uses).prechecked != 2 {
		t.Fatal("invalid attempt changed good preview")
	}
}

func TestPreviewStopsAtRequestBoundaries(t *testing.T) {
	var session editSession
	dir := t.TempDir()
	body := filepath.Join(dir, "f_body.holproof")
	defer session.trim()
	for _, payload := range []string{"", "begin\n", "begin\nta bool\nv a 0\nASSUME 0\nseal 1 0\n", "begin\nseal 1 0\n"} {
		if err := os.WriteFile(body+".part", []byte(payload), 0600); err != nil {
			t.Fatal(err)
		}
		session.pending = &editCapture{body: body, name: "f", id: "1", prepared: editStage{}}
		stop := session.startPreview()
		stop()
		got, ok := session.request([]byte(`["finish","wrong","f","1"]`)).(editReport)
		if !ok || got.OK || got.Error != "wrong or expired input capture" || session.pending != nil || len(session.graph) != 0 {
			t.Fatal("leaked preview", got)
		}
	}
}

func TestPreviewMatchesDefinitionsBeforeReusingSeals(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "f_operand.holproof")
	prefix := "begin\nta bool\nta fun 0 0\nb 0 0\nl 1 0\ndefine ident 1\n"
	altered := "begin\nta bool\nta fun 0 0\nb 0 0\nl 1 0\na 1 0\nl 1 2\ndefine ident 3\n"
	first := "begin\nDEF ident\nseal 1 0\n"
	last := "begin\nSEALED 1\nseal 2 0\n"
	stream := func(text string) *editPreview {
		t.Helper()
		enter(nil)
		local := &reuse{previewing: true, windowed: true}
		st := &state{reuse: local, axioms: map[string]bool{}}
		st.startProof()
		reader := io.MultiReader(iotest.OneByteReader(strings.NewReader(text)), iotest.ErrReader(io.ErrClosedPipe))
		streamBlocks(path, reader, st, nil, nil, nil)
		return &editPreview{path: path, local: local.next, headers: local.headers}
	}
	pending := stream(prefix + first + last[:len(last)-1])
	if len(pending.headers) != 1 || len(pending.local.proofs) != 1 {
		t.Fatal("partial block consumed")
	}
	completed := stream(prefix + first + last)
	if len(completed.local.proofs) != 2 {
		t.Fatal("missed complete block")
	}
	replay := func(preview *editPreview, definition string) int {
		t.Helper()
		text := []byte(proofHeader + definition + first + last + "end\n")
		if err := os.WriteFile(path, text, 0600); err != nil {
			t.Fatal(err)
		}
		local := &reuse{transient: true}
		preview.bind(path, nil, local)
		st := &state{reuse: local, axioms: map[string]bool{}, digest: fmt.Sprintf("%x", sha256.Sum256(text))}
		out, n, _, _ := readDelta(path, nil, st)
		if n != 2 || len(out.defs) != 1 || local.next != nil {
			t.Fatal("preview leaked into dependency graph", n)
		}
		return local.prechecked
	}
	if replay(pending, prefix) != 1 || replay(completed, prefix) != 2 || replay(completed, altered) != 0 ||
		replay(completed, strings.Replace(prefix, "ta fun 0 0", "ta fun 0 0\ntv 'a", 1)) != 0 {
		t.Fatal("wrong declaration binding")
	}
	rejectTerm(t, func() { replay(completed, "") })
	rejectTerm(t, func() { replay(completed, prefix+prefix) })
	rejectTerm(t, func() { stream(prefix + prefix + first) })
	if replay(completed, prefix) != 2 {
		t.Fatal("changed preview state")
	}
}

func TestPreviewCannotPublishOrSurviveChangedInputs(t *testing.T) {
	dir := t.TempDir()
	file := func(name string) string { return filepath.Join(dir, name) }
	write := func(path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	body := file("f_body.holproof")
	start := "begin\nta bool\nv p 0\nASSUME 0\nseal 1 0\n"
	tail := "begin\nSEALED 1\nseal 2 0\n"
	whole := proofHeader + start + tail + "end\n"
	for _, name := range []string{"base", "f_code", "side", "f_body"} {
		write(file(name+".holproof"), whole)
	}
	write(file("side.uses"), "")
	write(file("f_code.uses"), file("base.lib")+"\n")
	edges := file("f_code.lib") + "\n" + file("side.lib") + "\n"
	write(file("f_body.uses"), edges)
	write(body+".part", start+tail+"begin\nlemma output 0 0\n")
	var session editSession
	defer session.trim()
	stage := func() {
		t.Helper()
		if session.request([]byte(fmt.Sprintf(`["capture",%q,"f","7"]`, body))) != "captured" ||
			session.request([]byte(`["stage","7","code"]`)) != "staged" {
			t.Fatal("request did not stage")
		}
		session.trim()
		session.preview(nil)
		if len(session.graph) != 0 || len(session.history) != 0 || cur != nil {
			t.Fatal("published speculative state")
		}
	}
	stage()
	p := session.pending
	if p.early == nil || len(p.early.local.proofs) != 2 || len(p.prepared) != 3 {
		t.Fatal("missing early obligations")
	}
	finish := func() editReport {
		plan := planEdit(body, "f")
		plan.early, plan.prepared, plan.pre = p.early, p.prepared, p.pre
		current, _, result := session.graph.read(plan, &session.scratch, session.history)
		if len(current) != 4 || result.Steps != result.Replayed || result.SavedSteps != 0 || result.Hits != 0 {
			t.Fatal("incorrect work totals", result)
		}
		return result
	}
	if finish().Prechecked != 2 {
		t.Fatal("no early replay")
	}
	for _, name := range []string{"f_body", "side", "f_code", "base"} {
		path := file(name + ".holproof")
		stamp, err := os.Stat(path)
		if err != nil {
			t.Fatal(err)
		}
		for _, mutation := range []string{strings.Replace(whole, "v p 0", "v q 0", 1), strings.Replace(whole, "SEALED 1", "SEALED 2", 1)} {
			write(path, mutation)
			if err := os.Chtimes(path, stamp.ModTime(), stamp.ModTime()); err != nil {
				t.Fatal(err)
			}
			if strings.Contains(mutation, "v q 0") {
				if finish().Prechecked != 0 {
					t.Fatal("stale early work", name)
				}
			} else {
				rejectTerm(t, func() { finish() })
			}
		}
		write(path, whole)
	}
	write(file("f_body.uses"), file("side.lib")+"\n"+file("f_code.lib")+"\n")
	if finish().Prechecked != 0 {
		t.Fatal("new import order retained early proofs")
	}
	write(file("f_body.uses"), edges)
	if finish().Prechecked != 2 {
		t.Fatal("valid preview lost")
	}
	got := session.request([]byte(fmt.Sprintf(`["finish",%q,"f","7"]`, body))).(editReport)
	if got.OK || got.Error == "" || session.pending != nil || len(session.graph) != 0 {
		t.Fatal("missing final statement accepted")
	}
	write(body+".part", "begin\nSEALED 1\nseal 1 0\n")
	stage()
	if session.pending.early != nil {
		t.Fatal("invalid preview retained")
	}
	if err := os.Remove(body + ".part"); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(body, body+".part"); err != nil {
		t.Fatal(err)
	}
	stage()
	if session.pending.early != nil {
		t.Fatal("symbolic link followed")
	}
}

func TestTermCollisionsAndGenerationRollover(t *testing.T) {
	clearTerms()
	defer clearTerms()
	var indices []int
	for n := 0; n < termSlots*100 && len(indices) < termProbes+3; n++ {
		if termBucket('b', n, BOOL) == termSlots-1 {
			indices = append(indices, n)
		}
	}
	if len(indices) != termProbes+3 {
		t.Fatal("insufficient collisions")
	}
	for i, n := range indices {
		if got := bound(n, BOOL); got != i {
			t.Fatalf("collision for %d mapped to %d", n, got)
		}
	}
	if len(plainIndex['b']) != 3 {
		t.Fatal("unused secondary index")
	}
	for i, n := range indices {
		if bound(n, BOOL) != i || bound(n, IND) == i {
			t.Fatal("lost a bound variable or confused its type")
		}
		if _, ok := termLookup('l', n, BOOL); ok {
			t.Fatal("crossed term kinds")
		}
	}
	clearTerms()
	for _, n := range indices {
		if _, ok := termLookup('b', n, BOOL); ok {
			t.Fatal("retained variable after reset")
		}
	}
	termGeneration = ^uint64(0)
	bound(0, BOOL)
	termTable[termBucket('b', 1, IND)] = termEntry{1, 99}
	clearTerms()
	if termGeneration != 1 {
		t.Fatal("invalid generation after rollover")
	}
	for _, pair := range [][2]int{{0, BOOL}, {1, IND}} {
		if _, ok := termLookup('b', pair[0], pair[1]); ok {
			t.Fatal("retained an old generation")
		}
	}
}

func TestTemporarySlotsStayDisjoint(t *testing.T) {
	clearTerms()
	defer clearTerms()
	a := append(looseSlots(2), slot{3, IND})
	b := append(looseSlots(1), slot{4, BOOL})
	if cap(a) != 2 || cap(b) != 1 {
		t.Fatal("unbounded capacity")
	}
	a = append(a, slot{2, BOOL}, slot{1, IND})
	if b[0] != (slot{4, BOOL}) {
		t.Fatal("an adjacent reservation was overwritten")
	}
	looseSlots(len(slotSpace) - usedSlots)
	x := bound(1, BOOL)
	y := bound(0, BOOL)
	z := mkEq(x, y)
	abstracted := lam(fun(BOOL, BOOL), z)
	if usedSlots != len(slotSpace) || !slices.Equal(termLoose[z], []slot{{0, BOOL}, {1, BOOL}}) || !slices.Equal(termLoose[abstracted], []slot{{0, BOOL}}) {
		t.Fatal("incorrect slots after overflow")
	}
	wrong := bound(0, fun(BOOL, BOOL))
	rejectTerm(t, func() { app(wrong, y) })
	rejectTerm(t, func() { lam(fun(IND, BOOL), y) })
	f := freeze(abstracted)
	clearTerms()
	if usedSlots != 0 {
		t.Fatal("storage was not released")
	}
	bound(0, IND)
	n := thaw(f)[0]
	if !slices.Equal(termLoose[n], []slot{{0, BOOL}}) {
		t.Fatal("a sealed term depended on temporary slots")
	}
	rejectTerm(t, func() { closed(n) })
	closed(lam(fun(BOOL, termType[n]), n))
}

func TestThawAcrossScratchSizes(t *testing.T) {
	clearTerms()
	defer clearTerms()
	for _, count := range []int{1, 60, 61, 62, 63, 64, 65, 256} {
		clearTerms()
		f := mkVar("f", fun(BOOL, BOOL))
		x := mkVar("x", BOOL)
		cur := x
		for i := 0; i < count; i++ {
			cur = app(f, cur)
		}
		frozen := freeze(cur, f, x)
		clearTerms()
		fresh := thaw(frozen)
		if items[fresh[1]].name != "f" || items[fresh[2]].name != "x" {
			t.Fatal("missing symbol in restored term")
		}
		cur = fresh[2]
		for i := 0; i < count; i++ {
			cur = app(fresh[1], cur)
		}
		if cur != fresh[0] {
			t.Fatal("restored term changed")
		}
	}
}

func TestReuseAcrossDeclarations(t *testing.T) {
	defer enter(nil)
	path := filepath.Join(t.TempDir(), "candidate.holproof")
	plain := "begin\nta bool\nv q 0\n" + strings.Repeat("ASSUME 0\n", 9) + "seal 1 8\n"
	prefix := "begin\nta bool\nta fun 0 0\nb 0 0\nl 1 0\ndefine ident 1\n"
	changed := "begin\nta bool\nta fun 0 0\nb 0 0\nl 1 0\na 1 0\nl 1 2\ndefine ident 3\n"
	step := "begin\n" + strings.Repeat("DEF ident\n", 9) + "seal 2 8\n"
	used := "begin\nSEALED 1\nSEALED 2\nseal 3 1\n"
	run := func(text string, old *obligations, inputs ...*delta) *reuse {
		t.Helper()
		data := []byte(proofHeader + text + "end\n")
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		r := &reuse{sequence: true, old: old}
		st := &state{reuse: r, axioms: map[string]bool{}, digest: fmt.Sprintf("%x", sha256.Sum256(data))}
		_, steps, _, digest := readDelta(path, inputs, st)
		if steps != 20 || r.saved != 9*r.hits || digest != st.digest {
			t.Fatalf("wrong accounting for %d steps (%d hits)", steps, r.hits)
		}
		return r
	}
	text := plain + prefix + step + used
	a := run(text, nil)
	if a.hits != 0 || len(a.next.proofs) != 2 {
		t.Fatal("did not retain both used blocks")
	}
	b := run(text, a.next)
	if b.hits != 2 {
		t.Fatal("unchanged blocks were replayed")
	}
	if run(plain+changed+step+used, b.next).hits != 1 {
		t.Fatal("a changed definition must invalidate DEF")
	}
	if run(prefix+plain+step+used, b.next).hits != 1 {
		t.Fatal("used a block under different declarations")
	}
	env := newDelta()
	env.consts["extra"] = BOOL
	if run(text, b.next, env).hits != 0 {
		t.Fatal("reused a changed input signature")
	}
	rejectTerm(t, func() { run(plain+step+used, b.next) })
	rejectTerm(t, func() { run(plain+strings.ReplaceAll(prefix, "ident", "other")+step+used, b.next) })
	rejectTerm(t, func() { run(plain+prefix+step+strings.Replace(used, "SEALED 2", "SEALED 4", 1), b.next) })
	rejectTerm(t, func() { run(plain+prefix+strings.Replace(step, "seal 2 8", "seal 2 9", 1)+used, b.next) })
	typed := "begin\nta bool\nta fun 0 0\nc ident 1\n" + strings.Repeat("REFL 0\n", 9) + "seal 2 8\n"
	c := run(plain+prefix+typed+used, nil)
	rejectTerm(t, func() { run(plain+strings.Replace(prefix, "ta bool", "ta ind", 1)+typed+used, c.next) })
	if run(plain+prefix+typed+used, c.next).hits != 2 {
		t.Fatal("failure invalidated a previously checked result")
	}
}
