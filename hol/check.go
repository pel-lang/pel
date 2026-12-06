package main

import (
	"bufio"
	"crypto/sha256"
	"fmt"
	"math/big"
	"os"
	"regexp"
	"runtime/debug"
	"sort"
	"strconv"
	"strings"
	"time"
)

type Bad struct{ why string }

func need(ok bool, why string) {
	if !ok {
		panic(Bad{why})
	}
}

func num(text string) int {
	ok := text != ""
	for _, c := range []byte(text) {
		if c < '0' || c > '9' {
			ok = false
		}
	}
	need(ok, text+" is not a number (a negative or malformed reference)")
	n, err := strconv.Atoi(text)
	need(err == nil, text+" is too large")
	return n
}

type tyItem struct {
	isVar bool
	name  string
	args  []int
}

var tyItems []tyItem
var tyIndex = map[string]int{}

func tyAdd(item tyItem) int {
	var sb strings.Builder
	if item.isVar {
		sb.WriteString("v ")
	} else {
		sb.WriteString("a ")
	}
	sb.WriteString(item.name)
	for _, a := range item.args {
		sb.WriteByte(' ')
		sb.WriteString(strconv.Itoa(a))
	}
	key := sb.String()
	if n, ok := tyIndex[key]; ok {
		return n
	}
	tyIndex[key] = len(tyItems)
	tyItems = append(tyItems, item)
	return len(tyItems) - 1
}

var arity = map[string]int{"bool": 0, "ind": 0, "fun": 2}

func tv(name string) int {
	return tyAdd(tyItem{true, name, nil})
}

func ta(name string, args ...int) int {
	n, ok := arity[name]
	need(ok && n == len(args), "bad type "+name)
	return tyAdd(tyItem{false, name, append([]int(nil), args...)})
}

var BOOL, IND, A, B = ta("bool"), ta("ind"), tv("'a"), tv("'b")

func fun(parts ...int) int {
	out := parts[len(parts)-1]
	for i := len(parts) - 2; i >= 0; i-- {
		out = ta("fun", parts[i], out)
	}
	return out
}

func destFun(t int) (int, int) {
	item := tyItems[t]
	need(!item.isVar && item.name == "fun", "expected a function type")
	return item.args[0], item.args[1]
}

type frozen struct {
	nodes []node
	ends  []int
}

var consts = map[string]int{"=": fun(A, A, BOOL), "@": fun(fun(A, BOOL), A)}
var defs = map[string]frozen{}
var typedefs = map[string]frozen{}
var sealed = map[int]frozen{}
var named = map[string]frozen{}

func addVars(t int, out map[string]bool) {
	item := tyItems[t]
	if item.isVar {
		out[item.name] = true
		return
	}
	for _, a := range item.args {
		addVars(a, out)
	}
}

func typeSubst(t int, env map[string]int) int {
	item := tyItems[t]
	if item.isVar {
		if u, ok := env[item.name]; ok {
			return u
		}
		return t
	}
	args := make([]int, len(item.args))
	for i, a := range item.args {
		args[i] = typeSubst(a, env)
	}
	return ta(item.name, args...)
}

func typeMatch(pattern, t int, env map[string]int) bool {
	p := tyItems[pattern]
	if p.isVar {
		if u, ok := env[p.name]; ok {
			return u == t
		}
		env[p.name] = t
		return true
	}
	q := tyItems[t]
	if q.isVar || p.name != q.name {
		return false
	}
	for i := range p.args {
		if i >= len(q.args) {
			break
		}
		if !typeMatch(p.args[i], q.args[i], env) {
			return false
		}
	}
	return true
}

type node struct {
	kind byte
	name string
	a, b int
}

type nameKey struct {
	kind byte
	name string
	ty   int
}

type slot struct{ i, ty int }

var items []node
var plainIndex = map[[3]int]int{}
var nameIndex = map[nameKey]int{}
var termType []int
var termLoose [][]slot
var termFree [][]int

func clearTerms() {
	items = items[:0]
	plainIndex = map[[3]int]int{}
	nameIndex = map[nameKey]int{}
	termType = termType[:0]
	termLoose = termLoose[:0]
	termFree = termFree[:0]
}

func find(item node) (int, bool) {
	if item.kind == 'v' || item.kind == 'c' {
		n, ok := nameIndex[nameKey{item.kind, item.name, item.b}]
		return n, ok
	}
	n, ok := plainIndex[[3]int{int(item.kind), item.a, item.b}]
	return n, ok
}

func put(item node, ty int, loose []slot, free []int) int {
	if n, ok := find(item); ok {
		return n
	}
	n := len(items)
	if item.kind == 'v' || item.kind == 'c' {
		nameIndex[nameKey{item.kind, item.name, item.b}] = n
	} else {
		plainIndex[[3]int{int(item.kind), item.a, item.b}] = n
	}
	items = append(items, item)
	termType = append(termType, ty)
	termLoose = append(termLoose, loose)
	termFree = append(termFree, free)
	return n
}

func mkVar(name string, ty int) int {
	item := node{'v', name, 0, ty}
	if n, ok := find(item); ok {
		return n
	}
	return put(item, ty, nil, []int{len(items)})
}

func mkConst(name string, ty int) int {
	general, ok := consts[name]
	need(ok && typeMatch(general, ty, map[string]int{}), "bad constant "+name)
	return put(node{'c', name, 0, ty}, ty, nil, nil)
}

func bound(i, ty int) int {
	need(i >= 0, "bad index")
	return put(node{'b', "", i, ty}, ty, []slot{{i, ty}}, nil)
}

func union(a, b []int) []int {
	if len(a) == 0 {
		return b
	}
	if len(b) == 0 {
		return a
	}
	out := make([]int, 0, len(a)+len(b))
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		switch {
		case a[i] < b[j]:
			out = append(out, a[i])
			i++
		case a[i] > b[j]:
			out = append(out, b[j])
			j++
		default:
			out = append(out, a[i])
			i++
			j++
		}
	}
	out = append(out, a[i:]...)
	out = append(out, b[j:]...)
	if len(out) == len(a) {
		return a
	}
	if len(out) == len(b) {
		return b
	}
	return out
}

func has(set []int, x int) bool {
	i := sort.SearchInts(set, x)
	return i < len(set) && set[i] == x
}

func without(set []int, x int) []int {
	if !has(set, x) {
		return set
	}
	out := make([]int, 0, len(set)-1)
	for _, y := range set {
		if y != x {
			out = append(out, y)
		}
	}
	return out
}

func meets(a, b []int) bool {
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		switch {
		case a[i] < b[j]:
			i++
		case a[i] > b[j]:
			j++
		default:
			return true
		}
	}
	return false
}

func looseAt(t, i int) (int, bool) {
	for _, s := range termLoose[t] {
		if s.i == i {
			return s.ty, true
		}
	}
	return 0, false
}

func app(f, x int) int {
	if n, ok := plainIndex[[3]int{'a', f, x}]; ok {
		return n
	}
	a, r := destFun(termType[f])
	need(a == termType[x], "ill-typed application")
	lf, lx := termLoose[f], termLoose[x]
	loose := lf
	if len(lx) > 0 {
		if len(lf) == 0 {
			loose = lx
		} else {
			loose = make([]slot, 0, len(lf)+len(lx))
			i, j := 0, 0
			for i < len(lf) && j < len(lx) {
				switch {
				case lf[i].i < lx[j].i:
					loose = append(loose, lf[i])
					i++
				case lf[i].i > lx[j].i:
					loose = append(loose, lx[j])
					j++
				default:
					need(lf[i].ty == lx[j].ty, "one index has two types")
					loose = append(loose, lf[i])
					i++
					j++
				}
			}
			loose = append(loose, lf[i:]...)
			loose = append(loose, lx[j:]...)
		}
	}
	return put(node{'a', "", f, x}, r, loose, union(termFree[f], termFree[x]))
}

func lam(ty, body int) int {
	if n, ok := plainIndex[[3]int{'l', ty, body}]; ok {
		return n
	}
	a, r := destFun(ty)
	need(r == termType[body], "ill-typed abstraction")
	if t, ok := looseAt(body, 0); ok {
		need(t == a, "a bound variable has the wrong type")
	}
	var loose []slot
	for _, s := range termLoose[body] {
		if s.i > 0 {
			loose = append(loose, slot{s.i - 1, s.ty})
		}
	}
	return put(node{'l', "", ty, body}, ty, loose, termFree[body])
}

func closed(t int) int {
	need(len(termLoose[t]) == 0, "loose bound variable")
	return t
}

func freeze(roots ...int) frozen {
	var nodes []node
	place := map[int]int{}
	var visit func(t int) int
	visit = func(t int) int {
		if p, ok := place[t]; ok {
			return p
		}
		item := items[t]
		switch item.kind {
		case 'a':
			a := visit(item.a)
			b := visit(item.b)
			item.a, item.b = a, b
		case 'l':
			item.b = visit(item.b)
		}
		place[t] = len(nodes)
		nodes = append(nodes, item)
		return place[t]
	}
	ends := make([]int, len(roots))
	for i, t := range roots {
		ends[i] = visit(t)
	}
	return frozen{nodes, ends}
}

func thaw(f frozen) []int {
	made := make([]int, 0, len(f.nodes))
	for _, n := range f.nodes {
		switch n.kind {
		case 'a':
			made = append(made, app(made[n.a], made[n.b]))
		case 'l':
			made = append(made, lam(n.a, made[n.b]))
		case 'v':
			made = append(made, mkVar(n.name, n.b))
		case 'c':
			made = append(made, mkConst(n.name, n.b))
		default:
			made = append(made, bound(n.a, n.b))
		}
	}
	out := make([]int, len(f.ends))
	for i, e := range f.ends {
		out[i] = made[e]
	}
	return out
}

func apply(f int, args ...int) int {
	for _, a := range args {
		f = app(f, a)
	}
	return f
}

func mkEq(a, b int) int {
	ty := termType[a]
	return apply(mkConst("=", fun(ty, ty, BOOL)), a, b)
}

func destEq(t int) (int, int) {
	item := items[t]
	need(item.kind == 'a', "expected an equation")
	left := items[item.a]
	need(left.kind == 'a', "expected an equation")
	head := items[left.a]
	need(head.kind == 'c' && head.name == "=", "expected an equation")
	return left.b, item.b
}

type rebuilder struct {
	leaf func(t, depth int) int
	skip func(t, depth int) bool
	memo map[[2]int]int
}

func (r *rebuilder) run(t, depth int) int {
	if r.skip(t, depth) {
		return t
	}
	key := [2]int{t, depth}
	if n, ok := r.memo[key]; ok {
		return n
	}
	item := items[t]
	var out int
	switch item.kind {
	case 'a':
		f := r.run(item.a, depth)
		out = app(f, r.run(item.b, depth))
	case 'l':
		out = lam(item.a, r.run(item.b, depth+1))
	default:
		out = r.leaf(t, depth)
	}
	r.memo[key] = out
	return out
}

func rebuild(t int, leaf func(t, depth int) int, skip func(t, depth int) bool) int {
	r := rebuilder{leaf, skip, map[[2]int]int{}}
	return r.run(t, 0)
}

func abstract(x, body int) int {
	ty := termType[x]
	inner := rebuild(body,
		func(t, d int) int {
			if t == x {
				return bound(d, ty)
			}
			return t
		},
		func(t, d int) bool { return !has(termFree[t], x) })
	return lam(fun(ty, termType[body]), inner)
}

func beta(t int) int {
	item := items[closed(t)]
	need(item.kind == 'a', "expected a redex")
	f := items[item.a]
	need(f.kind == 'l', "expected a redex")
	arg := item.b
	return rebuild(f.b,
		func(t, d int) int {
			if items[t].kind == 'b' && items[t].a == d {
				return arg
			}
			return t
		},
		func(t, d int) bool {
			_, ok := looseAt(t, d)
			return !ok
		})
}

func substitute(t int, env map[int]int, keys []int) int {
	return rebuild(t,
		func(u, d int) int {
			if v, ok := env[u]; ok {
				return v
			}
			return u
		},
		func(u, d int) bool { return !meets(keys, termFree[u]) })
}

func retype(t int, env map[string]int, memo map[int]int) int {
	if n, ok := memo[t]; ok {
		return n
	}
	item := items[t]
	var out int
	switch item.kind {
	case 'a':
		f := retype(item.a, env, memo)
		out = app(f, retype(item.b, env, memo))
	case 'l':
		ty := typeSubst(item.a, env)
		out = lam(ty, retype(item.b, env, memo))
	case 'v':
		out = mkVar(item.name, typeSubst(item.b, env))
	case 'c':
		out = mkConst(item.name, typeSubst(item.b, env))
	default:
		out = bound(item.a, typeSubst(item.b, env))
	}
	memo[t] = out
	return out
}

func allTypeVars(t int, seen map[int]bool, out map[string]bool) {
	if seen[t] {
		return
	}
	seen[t] = true
	item := items[t]
	addVars(termType[t], out)
	switch item.kind {
	case 'a':
		allTypeVars(item.a, seen, out)
		allTypeVars(item.b, seen, out)
	case 'l':
		allTypeVars(item.b, seen, out)
	}
}

func sameNames(a, b map[string]bool) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !b[k] {
			return false
		}
	}
	return true
}

func define(name string, t int) int {
	_, exists := consts[name]
	need(!exists, name+" already exists")
	need(len(termFree[closed(t)]) == 0, name+" has free variables")
	all, own := map[string]bool{}, map[string]bool{}
	allTypeVars(t, map[int]bool{}, all)
	addVars(termType[t], own)
	need(sameNames(all, own), name+" hides a type variable")
	consts[name] = termType[t]
	defs[name] = freeze(t)
	return mkEq(mkConst(name, termType[t]), t)
}

type thm struct {
	hyps  []int
	concl int
}

func defineType(name, absName, repName string, th thm) {
	need(len(th.hyps) == 0, "the witness has hypotheses")
	_, exists := arity[name]
	need(!exists, "type "+name+" already exists")
	need(absName != repName, "the two constants need different names")
	_, hasAbs := consts[absName]
	_, hasRep := consts[repName]
	need(!hasAbs && !hasRep, "a constant already exists")
	item := items[th.concl]
	need(item.kind == 'a' && len(termFree[item.a]) == 0, "bad predicate")
	found := map[string]bool{}
	allTypeVars(item.a, map[int]bool{}, found)
	params := make([]string, 0, len(found))
	for p := range found {
		params = append(params, p)
	}
	sort.Strings(params)
	old := termType[item.b]
	arity[name] = len(params)
	args := make([]int, len(params))
	for i, p := range params {
		args[i] = tv(p)
	}
	fresh := ta(name, args...)
	consts[absName], consts[repName] = fun(old, fresh), fun(fresh, old)
	ab, rep := mkConst(absName, fun(old, fresh)), mkConst(repName, fun(fresh, old))
	a, r := mkVar("a", fresh), mkVar("r", old)
	first := mkEq(app(ab, app(rep, a)), a)
	second := mkEq(app(item.a, r), mkEq(app(rep, app(ab, r)), r))
	typedefs[name] = freeze(first, second)
}

func op(name string, args ...int) int {
	parts := make([]int, 0, len(args)+1)
	for _, a := range args {
		parts = append(parts, termType[a])
	}
	parts = append(parts, BOOL)
	return apply(mkConst(name, fun(parts...)), args...)
}

func lams(variables []int, body int) int {
	for i := len(variables) - 1; i >= 0; i-- {
		body = abstract(variables[i], body)
	}
	return body
}

func forall(x, body int) int {
	return op("!", abstract(x, body))
}

var logicNames = []string{"T", "/\\", "==>", "!", "?", "\\/", "F", "~", "ONE_ONE", "ONTO"}

func standard(name string) int {
	p, q, r := mkVar("p", BOOL), mkVar("q", BOOL), mkVar("r", BOOL)
	f := mkVar("f", fun(BOOL, BOOL, BOOL))
	pred, x, y := mkVar("P", fun(A, BOOL)), mkVar("x", A), mkVar("y", A)
	g, z := mkVar("f", fun(A, B)), mkVar("y", B)
	truth := func() int { return mkConst("T", BOOL) }
	switch name {
	case "T":
		identity := abstract(p, p)
		return mkEq(identity, identity)
	case "/\\":
		left := abstract(f, apply(f, p, q))
		return lams([]int{p, q}, mkEq(left, abstract(f, apply(f, truth(), truth()))))
	case "==>":
		return lams([]int{p, q}, mkEq(op("/\\", p, q), p))
	case "!":
		return abstract(pred, mkEq(pred, abstract(x, truth())))
	case "?":
		return abstract(pred, forall(q, op("==>", forall(x, op("==>", app(pred, x), q)), q)))
	case "\\/":
		return lams([]int{p, q}, forall(r, op("==>", op("==>", p, r), op("==>", op("==>", q, r), r))))
	case "F":
		return forall(p, p)
	case "~":
		return abstract(p, op("==>", p, mkConst("F", BOOL)))
	case "ONE_ONE":
		return abstract(g, forall(x, forall(y, op("==>", mkEq(app(g, x), app(g, y)), mkEq(x, y)))))
	default:
		return abstract(g, forall(z, op("?", abstract(x, mkEq(z, app(g, x))))))
	}
}

func checkLogic() {
	for _, name := range logicNames {
		d, ok := defs[name]
		good := false
		if ok {
			got := thaw(d)
			good = len(got) == 1 && got[0] == standard(name)
		}
		need(good, name+" is not the standard definition")
	}
}

func axiom(name string) int {
	checkLogic()
	switch name {
	case "eta":
		f, x := mkVar("f", fun(A, B)), mkVar("x", A)
		return mkEq(abstract(x, app(f, x)), f)
	case "select":
		p, x := mkVar("P", fun(A, BOOL)), mkVar("x", A)
		return op("==>", app(p, x), app(p, app(mkConst("@", fun(fun(A, BOOL), A)), p)))
	case "infinity":
		f := mkVar("f", fun(IND, IND))
		return op("?", abstract(f, op("/\\", op("ONE_ONE", f), op("~", op("ONTO", f)))))
	}
	panic(Bad{"unknown axiom " + name})
}

func addTo(set []int, x int) []int {
	return union(set, []int{x})
}

func step(rule string, args []string, thms []thm, typeIds, termIds []int) thm {
	th := func(i int) thm { return thms[num(args[i])] }
	tm := func(i int) int { return termIds[num(args[i])] }
	switch rule {
	case "REFL":
		return thm{nil, mkEq(closed(tm(0)), tm(0))}
	case "TRANS":
		t1, t2 := th(0), th(1)
		a, b := destEq(t1.concl)
		c, d := destEq(t2.concl)
		need(b == c, "TRANS: the middle terms differ")
		return thm{union(t1.hyps, t2.hyps), mkEq(a, d)}
	case "COMB":
		t1, t2 := th(0), th(1)
		f, g := destEq(t1.concl)
		x, y := destEq(t2.concl)
		left := app(f, x)
		return thm{union(t1.hyps, t2.hyps), mkEq(left, app(g, y))}
	case "ABS":
		x, t := tm(0), th(1)
		need(items[x].kind == 'v', "ABS: expected a variable")
		for _, h := range t.hyps {
			need(!has(termFree[h], x), "ABS: free in a hypothesis")
		}
		a, b := destEq(t.concl)
		left := abstract(x, a)
		return thm{t.hyps, mkEq(left, abstract(x, b))}
	case "BETA":
		return thm{nil, mkEq(tm(0), beta(tm(0)))}
	case "ASSUME":
		need(termType[closed(tm(0))] == BOOL, "ASSUME: expected a proposition")
		return thm{[]int{tm(0)}, tm(0)}
	case "EQMP":
		t1, t2 := th(0), th(1)
		a, b := destEq(t1.concl)
		need(a == t2.concl, "EQMP: the propositions differ")
		return thm{union(t1.hyps, t2.hyps), b}
	case "DEDUCT":
		t1, t2 := th(0), th(1)
		return thm{union(without(t1.hyps, t2.concl), without(t2.hyps, t1.concl)), mkEq(t1.concl, t2.concl)}
	case "INSTTYPE":
		t := th(0)
		env := map[string]int{}
		for i := 1; i+1 < len(args); i += 2 {
			if _, ok := env[args[i]]; !ok {
				env[args[i]] = typeIds[num(args[i+1])]
			}
		}
		memo := map[int]int{}
		var hyps []int
		for _, h := range t.hyps {
			hyps = addTo(hyps, retype(h, env, memo))
		}
		return thm{hyps, retype(t.concl, env, memo)}
	case "INST":
		t := th(0)
		env := map[int]int{}
		var keys []int
		for i := 1; i+1 < len(args); i += 2 {
			x := termIds[num(args[i])]
			v := closed(termIds[num(args[i+1])])
			need(items[x].kind == 'v', "INST: expected a variable")
			need(termType[x] == termType[v], "INST: the types differ")
			if _, ok := env[x]; !ok {
				env[x] = v
				keys = addTo(keys, x)
			}
		}
		var hyps []int
		for _, h := range t.hyps {
			hyps = addTo(hyps, substitute(h, env, keys))
		}
		return thm{hyps, substitute(t.concl, env, keys)}
	case "DEF":
		d, ok := defs[args[0]]
		need(ok, "unknown definition")
		return thm{nil, mkEq(mkConst(args[0], consts[args[0]]), thaw(d)[0])}
	case "ABSREP", "REPABS":
		d, ok := typedefs[args[0]]
		need(ok, "unknown type definition")
		both := thaw(d)
		if rule == "REPABS" {
			return thm{nil, both[1]}
		}
		return thm{nil, both[0]}
	case "AXIOM":
		return thm{nil, axiom(args[0])}
	case "NAMED":
		d, ok := named[args[0]]
		need(ok, args[0]+" is not proved in an earlier file")
		return thm{nil, thaw(d)[0]}
	case "SEALED":
		d, ok := sealed[num(args[0])]
		need(ok, "unknown sealed theorem")
		all := thaw(d)
		var hyps []int
		for _, h := range all[1:] {
			hyps = addTo(hyps, h)
		}
		return thm{hyps, all[0]}
	}
	panic(Bad{"unknown rule " + rule})
}

var infix = map[string]bool{"=": true, "==>": true, "/\\": true, "\\/": true, "<": true, "<=": true, "+": true, "*": true, ",": true}
var symbols = map[string]bool{"!": true, "?": true, "@": true, "~": true, "0": true}
var word = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*$`)
var hidden = regexp.MustCompile(`^x[0-9]+$`)

func plain(name string) string {
	ok := word.MatchString(name) && !hidden.MatchString(name) && !strings.HasSuffix(name, "\n")
	need(ok || infix[name] || symbols[name], "the name "+name+" could mislead a reader")
	return name
}

func numeral(t int) (*big.Int, bool) {
	var bits []bool
	for items[t].kind == 'a' {
		head := items[items[t].a]
		if head.kind != 'c' || head.name != "BIT0" && head.name != "BIT1" {
			return nil, false
		}
		bits = append(bits, head.name == "BIT1")
		t = items[t].b
	}
	if len(bits) == 0 || !bits[len(bits)-1] || items[t].kind != 'c' || items[t].name != "0" {
		return nil, false
	}
	out := new(big.Int)
	for i, bit := range bits {
		if bit {
			out.SetBit(out, i, 1)
		}
	}
	return out, true
}

func show(t int, names []string) string {
	item := items[t]
	if value, ok := numeral(t); ok {
		return value.String()
	}
	switch item.kind {
	case 'v', 'c':
		return plain(item.name)
	case 'b':
		return names[len(names)-1-item.a]
	case 'l':
		x := "x" + strconv.Itoa(len(names))
		return "(\\" + x + ". " + show(item.b, append(names[:len(names):len(names)], x)) + ")"
	}
	var args []int
	for items[t].kind == 'a' {
		args = append(args, items[t].b)
		t = items[t].a
	}
	for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
		args[i], args[j] = args[j], args[i]
	}
	head := items[t]
	if head.kind == 'c' && strings.Contains("!?@", head.name) && len(args) == 1 && items[args[0]].kind == 'l' {
		return "(" + head.name + show(args[0], names)[2:]
	}
	if head.kind == 'c' && infix[head.name] && len(args) == 2 {
		return "(" + show(args[0], names) + " " + head.name + " " + show(args[1], names) + ")"
	}
	parts := []string{show(t, names)}
	for _, a := range args {
		parts = append(parts, show(a, names))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

func byteList(name string) []byte {
	d, ok := defs[name]
	need(ok, name+" is not defined")
	t := thaw(d)[0]
	var out []byte
	for items[t].kind == 'a' {
		head, rest := items[t].a, items[t].b
		need(items[head].kind == 'a', "expected a byte list")
		cons, b := items[head].a, items[head].b
		need(items[cons].kind == 'c' && items[cons].name == "Byte", "expected a byte list")
		value := big.NewInt(0)
		if !(items[b].kind == 'c' && items[b].name == "0") {
			v, ok := numeral(b)
			need(ok, "expected a byte")
			value = v
		}
		need(value.Cmp(big.NewInt(256)) < 0, "expected a byte")
		out = append(out, byte(value.Int64()))
		t = rest
	}
	need(items[t].kind == 'c' && items[t].name == "End", "expected a byte list")
	return out
}

type labelled struct {
	label string
	concl frozen
}

func line(path string, number int, kind string, args []string, st *state) {
	defer func() {
		if e := recover(); e != nil {
			why := fmt.Sprint(e)
			if b, ok := e.(Bad); ok {
				why = b.why
			}
			panic(Bad{fmt.Sprintf("%s: line %d: %s: %s", path, number, kind, why)})
		}
	}()
	switch kind {
	case "begin":
		need(len(args) == 0, "unexpected argument")
		st.typeIds, st.termIds, st.thms = st.typeIds[:0], st.termIds[:0], st.thms[:0]
		clearTerms()
	case "seal":
		_, exists := sealed[num(args[0])]
		need(!exists, "the theorem is already sealed")
		t := st.thms[num(args[1])]
		sealed[num(args[0])] = freeze(append([]int{t.concl}, t.hyps...)...)
	case "tv":
		st.typeIds = append(st.typeIds, tv(args[0]))
	case "ta":
		parts := make([]int, len(args)-1)
		for i, a := range args[1:] {
			parts[i] = st.typeIds[num(a)]
		}
		st.typeIds = append(st.typeIds, ta(args[0], parts...))
	case "v":
		st.termIds = append(st.termIds, mkVar(args[0], st.typeIds[num(args[1])]))
	case "c":
		st.termIds = append(st.termIds, mkConst(args[0], st.typeIds[num(args[1])]))
	case "b":
		st.termIds = append(st.termIds, bound(num(args[0]), st.typeIds[num(args[1])]))
	case "a":
		st.termIds = append(st.termIds, app(st.termIds[num(args[0])], st.termIds[num(args[1])]))
	case "l":
		st.termIds = append(st.termIds, lam(st.typeIds[num(args[0])], st.termIds[num(args[1])]))
	case "define":
		define(args[0], st.termIds[num(args[1])])
	case "deftype":
		defineType(args[0], args[1], args[2], st.thms[num(args[3])])
	case "theorem", "lemma":
		t := st.thms[num(args[1])]
		need(len(t.hyps) == 0, "the theorem has hypotheses")
		need(t.concl == st.termIds[num(args[2])], "the statement differs")
		need(len(termFree[t.concl]) == 0, "the theorem has free variables")
		if kind == "theorem" {
			st.proved = append(st.proved, labelled{args[0], freeze(t.concl)})
		} else {
			_, old := named[args[0]]
			_, new := st.fresh[args[0]]
			need(!old && !new, args[0]+" is already proved")
			st.fresh[args[0]] = freeze(t.concl)
		}
	default:
		st.thms = append(st.thms, step(kind, args, st.thms, st.typeIds, st.termIds))
		st.steps++
		if kind == "AXIOM" {
			st.axioms[args[0]] = true
		}
	}
}

type state struct {
	typeIds, termIds []int
	thms             []thm
	fresh            map[string]frozen
	proved           []labelled
	axioms           map[string]bool
	steps            int
}

func read(path string, st *state) (int, int, string) {
	st.typeIds, st.termIds, st.thms = nil, nil, nil
	st.fresh = map[string]frozen{}
	st.steps = 0
	sealed = map[int]frozen{}
	clearTerms()
	f, err := os.Open(path)
	need(err == nil, "cannot open "+path)
	defer f.Close()
	hash := sha256.New()
	in := bufio.NewReaderSize(f, 1<<20)
	first, err := in.ReadString('\n')
	need(err == nil && first == "pel-hol-3\n", "unknown format")
	hash.Write([]byte(first))
	number := 1
	for {
		text, err := in.ReadString('\n')
		if text == "" && err != nil {
			break
		}
		hash.Write([]byte(text))
		number++
		parts := strings.Fields(text)
		need(len(parts) > 0, fmt.Sprintf("%s: line %d: an empty line", path, number))
		line(path, number, parts[0], parts[1:], st)
		if err != nil {
			break
		}
	}
	for k, v := range st.fresh {
		named[k] = v
	}
	return st.steps, len(st.fresh), fmt.Sprintf("%x", hash.Sum(nil))
}

func run(args []string) {
	var paths []string
	for _, a := range args {
		if strings.HasSuffix(a, ".holproof") {
			paths = append(paths, a)
		}
	}
	outputs := args[len(paths):]
	ok := len(paths) > 0
	for i, p := range paths {
		ok = ok && args[i] == p
	}
	need(ok, "proof files must come first")
	need(len(outputs)%2 == 0, "each output needs a constant and a file")
	st := &state{axioms: map[string]bool{}}
	steps := 0
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for _, path := range paths {
		start := time.Now()
		count, lemmas, digest := read(path, st)
		steps += count
		if len(paths) > 1 {
			fmt.Fprintf(out, "file %s: %d steps, %d lemmas, %.1f s, sha256 %s\n", path, count, lemmas, time.Since(start).Seconds(), digest)
			out.Flush()
		}
	}
	need(len(st.proved) > 0, "the file proves nothing")
	clearTerms()
	shown := make([]string, len(st.proved))
	for i, p := range st.proved {
		shown[i] = show(thaw(p.concl)[0], nil)
	}
	checkLogic()
	fmt.Fprintf(out, "ok: %d inference steps, %d constants, %d types\n", steps, len(defs), len(typedefs))
	var names []string
	for a := range st.axioms {
		names = append(names, a)
	}
	sort.Strings(names)
	fmt.Fprintf(out, "axioms: %s\n", strings.Join(names, ", "))
	for i, p := range st.proved {
		fmt.Fprintf(out, "%s: %s\n", p.label, shown[i])
	}
	for i := 0; i+1 < len(outputs); i += 2 {
		code := byteList(outputs[i])
		need(os.WriteFile(outputs[i+1], code, 0o644) == nil, "cannot write "+outputs[i+1])
		fmt.Fprintf(out, "wrote %d bytes of %s to %s\n", len(code), outputs[i], outputs[i+1])
	}
}

func main() {
	debug.SetMaxStack(4 << 30)
	debug.SetGCPercent(400)
	code := 0
	func() {
		defer func() {
			if e := recover(); e != nil {
				why := fmt.Sprint(e)
				if b, ok := e.(Bad); ok {
					why = b.why
				}
				fmt.Printf("rejected: %s\n", why)
				code = 1
			}
		}()
		run(os.Args[1:])
	}()
	os.Exit(code)
}
