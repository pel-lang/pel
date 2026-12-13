package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"regexp"
	"runtime/debug"
	"sort"
	"strconv"
	"strings"
	"sync"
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
	if !ok {
		panic(Bad{text + " is not a number (a negative or malformed reference)"})
	}
	n, err := strconv.Atoi(text)
	if err != nil {
		panic(Bad{text + " is too large"})
	}
	return n
}

type tyItem struct {
	isVar  bool
	ground bool
	name   string
	args   []int
}

var tyItems []tyItem
var tyIndex = map[string]int{}
var funIndex = map[[2]int]int{}

func tyAdd(isVar bool, name string, args []int) int {
	var sb strings.Builder
	if isVar {
		sb.WriteString("v ")
	} else {
		sb.WriteString("a ")
	}
	sb.WriteString(name)
	for _, a := range args {
		sb.WriteByte(' ')
		sb.WriteString(strconv.Itoa(a))
	}
	key := sb.String()
	if n, ok := tyIndex[key]; ok {
		return n
	}
	tyIndex[key] = len(tyItems)
	ground := !isVar
	for _, arg := range args {
		ground = ground && tyItems[arg].ground
	}
	tyItems = append(tyItems, tyItem{isVar, ground, name, append([]int(nil), args...)})
	return len(tyItems) - 1
}

var arity = map[string]int{"bool": 0, "ind": 0, "fun": 2}

func tv(name string) int {
	return tyAdd(true, name, nil)
}

func ta(name string, args ...int) int {
	n, ok := arity[name]
	if !ok || n != len(args) {
		panic(Bad{"bad type " + name})
	}
	if name == "fun" {
		key := [2]int{args[0], args[1]}
		if id, known := funIndex[key]; known {
			return id
		}
		id := tyAdd(false, name, args)
		funIndex[key] = id
		return id
	}
	return tyAdd(false, name, args)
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

type delta struct {
	consts, arity         map[string]int
	defs, typedefs, named map[string]frozen
}

var cur *delta

func newDelta() *delta {
	return &delta{map[string]int{}, map[string]int{}, map[string]frozen{}, map[string]frozen{}, map[string]frozen{}}
}

func enter(parts []*delta) {
	characteristicTerms = nil
	clear(consts)
	clear(arity)
	clear(defs)
	clear(typedefs)
	clear(named)
	arity["bool"], arity["ind"], arity["fun"] = 0, 0, 2
	consts["="], consts["@"] = fun(A, A, BOOL), fun(fun(A, BOOL), A)
	for _, d := range parts {
		for k, v := range d.arity {
			if _, ok := arity[k]; ok {
				panic(Bad{"type " + k + " is defined in two files"})
			}
			arity[k] = v
		}
		for k, v := range d.consts {
			if _, ok := consts[k]; ok {
				panic(Bad{k + " is defined in two files"})
			}
			consts[k] = v
		}
		for k, v := range d.defs {
			defs[k] = v
		}
		for k, v := range d.typedefs {
			typedefs[k] = v
		}
		for k, v := range d.named {
			if _, ok := named[k]; ok {
				panic(Bad{k + " is proved in two files"})
			}
			named[k] = v
		}
	}
}

type idTable struct {
	dense  []int32
	sparse map[int]int32
}

func (t *idTable) get(id int) int32 {
	if id < len(t.dense) {
		return t.dense[id]
	}
	return t.sparse[id]
}

func (t *idTable) set(id int, v int32) {
	if id < 1<<24 {
		if id >= len(t.dense) {
			n := min(max(id+1, 2*len(t.dense)), 1<<24)
			t.dense = append(t.dense, make([]int32, n-len(t.dense))...)
		}
		t.dense[id] = v
		return
	}
	if t.sparse == nil {
		t.sparse = map[int]int32{}
	}
	t.sparse[id] = v
}

var lastUse, everSealed idTable
var block int32
var dropAfter []int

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
	if q.isVar || p.name != q.name || len(p.args) != len(q.args) {
		return false
	}
	for i := range p.args {
		if !typeMatch(p.args[i], q.args[i], env) {
			return false
		}
	}
	return true
}

type node struct {
	kind   byte
	ground bool
	name   string
	a, b   int
}

type nameKey struct {
	kind byte
	name string
	ty   int
}

type slot struct{ i, ty int }

var items []node

type index map[[2]int]int

var plainIndex = [...]index{'a': {}, 'b': {}, 'l': {}}
var nameIndex = map[nameKey]int{}
var termType []int
var termLoose [][]slot
var termFree [][]int
var characteristicTerms map[int]int

func clearTerms() {
	characteristicTerms = nil
	items = items[:0]
	for _, kind := range "abl" {
		if len(plainIndex[kind]) > 4096 {
			plainIndex[kind] = index{}
		} else {
			clear(plainIndex[kind])
		}
	}
	if len(nameIndex) > 2048 {
		nameIndex = map[nameKey]int{}
	} else {
		clear(nameIndex)
	}
	termType = termType[:0]
	termLoose = termLoose[:0]
	termFree = termFree[:0]
}

func find(item node) (int, bool) {
	if item.kind == 'v' || item.kind == 'c' {
		n, ok := nameIndex[nameKey{item.kind, item.name, item.b}]
		return n, ok
	}
	n, ok := plainIndex[item.kind][[2]int{item.a, item.b}]
	return n, ok
}

func put(item node, ty int, loose []slot, free []int) int {
	item.ground = tyItems[ty].ground
	switch item.kind {
	case 'a':
		item.ground = item.ground && items[item.a].ground && items[item.b].ground
	case 'l':
		item.ground = item.ground && items[item.b].ground
	}
	n := len(items)
	if item.kind == 'v' || item.kind == 'c' {
		nameIndex[nameKey{item.kind, item.name, item.b}] = n
	} else {
		plainIndex[item.kind][[2]int{item.a, item.b}] = n
	}
	items = append(items, item)
	termType = append(termType, ty)
	termLoose = append(termLoose, loose)
	termFree = append(termFree, free)
	return n
}

func mkVar(name string, ty int) int {
	item := node{kind: 'v', name: name, b: ty}
	if n, ok := find(item); ok {
		return n
	}
	return put(item, ty, nil, []int{len(items)})
}

func mkConst(name string, ty int) int {
	general, ok := consts[name]
	if !ok || !typeMatch(general, ty, map[string]int{}) {
		panic(Bad{"bad constant " + name})
	}
	item := node{kind: 'c', name: name, b: ty}
	if n, known := find(item); known {
		return n
	}
	return put(item, ty, nil, nil)
}

func bound(i, ty int) int {
	need(i >= 0, "bad index")
	item := node{kind: 'b', a: i, b: ty}
	if n, ok := find(item); ok {
		return n
	}
	return put(item, ty, []slot{{i, ty}}, nil)
}

func subset(a, b []int) bool {
	if len(a) == 1 {
		return has(b, a[0])
	}
	j := 0
	for _, x := range a {
		for j < len(b) && b[j] < x {
			j++
		}
		if j == len(b) || b[j] != x {
			return false
		}
		j++
	}
	return true
}

func union(a, b []int) []int {
	if len(a) == 0 {
		return b
	}
	if len(b) == 0 {
		return a
	}
	if len(a) < len(b) {
		a, b = b, a
	}
	if subset(b, a) {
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
	if n, ok := plainIndex['a'][[2]int{f, x}]; ok {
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
	return put(node{kind: 'a', a: f, b: x}, r, loose, union(termFree[f], termFree[x]))
}

func lam(ty, body int) int {
	if n, ok := plainIndex['l'][[2]int{ty, body}]; ok {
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
	return put(node{kind: 'l', a: ty, b: body}, ty, loose, termFree[body])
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

var rewriteTables = sync.Pool{New: func() any { return map[[2]int]int{} }}

func rebuild(t int, leaf func(t, depth int) int, skip func(t, depth int) bool) int {
	if skip(t, 0) {
		return t
	}
	r := rebuilder{leaf, skip, rewriteTables.Get().(map[[2]int]int)}
	out := r.run(t, 0)
	if len(r.memo) <= 4096 {
		clear(r.memo)
		rewriteTables.Put(r.memo)
	}
	return out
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
	characteristicTerms = nil
	_, exists := consts[name]
	need(!exists, name+" already exists")
	need(len(termFree[closed(t)]) == 0, name+" has free variables")
	all, own := map[string]bool{}, map[string]bool{}
	allTypeVars(t, map[int]bool{}, all)
	addVars(termType[t], own)
	need(sameNames(all, own), name+" hides a type variable")
	consts[name] = termType[t]
	defs[name] = freeze(t)
	if cur != nil {
		cur.consts[name], cur.defs[name] = consts[name], defs[name]
	}
	return mkEq(mkConst(name, termType[t]), t)
}

type thm struct {
	hyps  []int
	concl int
}

func defineType(name, absName, repName string, th thm) {
	characteristicTerms = nil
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
	if cur != nil {
		cur.arity[name], cur.typedefs[name] = arity[name], typedefs[name]
		cur.consts[absName], cur.consts[repName] = consts[absName], consts[repName]
	}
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
	case "COMPUTE":
		return compute(args, thms, termIds)
	case "SEALED":
		id := num(args[0])
		d, ok := sealed[id]
		need(ok || everSealed.get(id) == 0, "sealed theorem "+args[0]+" is used after the last use the first pass saw (the file changed while it was read)")
		need(ok, "unknown sealed theorem")
		if lastUse.get(id) == block+1 {
			dropAfter = append(dropAfter, id)
		}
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
		for _, id := range dropAfter {
			delete(sealed, id)
		}
		dropAfter = dropAfter[:0]
		need(block < 1<<31-2, "too many blocks")
		block++
	case "seal":
		id := num(args[0])
		need(everSealed.get(id) == 0, "the theorem is already sealed")
		t := st.thms[num(args[1])]
		everSealed.set(id, 1)
		if lastUse.get(id) >= block+1 {
			sealed[id] = freeze(append([]int{t.concl}, t.hyps...)...)
			st.live = max(st.live, len(sealed))
		}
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

type tables struct {
	typeIds, termIds []int
	thms             []thm
}

type state struct {
	tables
	fresh  map[string]frozen
	proved []labelled
	axioms map[string]bool
	steps  int
	live   int
	open   []string
}

func readLine(in *bufio.Reader, keep []byte) ([]byte, error) {
	text, err := in.ReadSlice('\n')
	if err != bufio.ErrBufferFull {
		return text, err
	}
	keep = append(keep[:0], text...)
	for err == bufio.ErrBufferFull {
		text, err = in.ReadSlice('\n')
		keep = append(keep, text...)
	}
	return keep, err
}

func plainNum(b []byte) (int, bool) {
	if len(b) == 0 {
		return 0, false
	}
	for _, c := range b {
		if c < '0' || c > '9' {
			return 0, false
		}
	}
	n, err := strconv.Atoi(string(b))
	return n, err == nil
}

var inputBuffers = sync.Pool{New: func() any { return bufio.NewReaderSize(nil, 1<<20) }}

func buffered(f *os.File) *bufio.Reader {
	in := inputBuffers.Get().(*bufio.Reader)
	in.Reset(f)
	return in
}

func releaseBuffer(in *bufio.Reader) {
	in.Reset(nil)
	inputBuffers.Put(in)
}

func scan(path string) string {
	f, err := os.Open(path)
	need(err == nil, "cannot open "+path)
	defer f.Close()
	hash := sha256.New()
	in := buffered(f)
	defer releaseBuffer(in)
	var keep []byte
	var b int32
	for {
		text, err := readLine(in, keep)
		hash.Write(text)
		if i := bytes.IndexFunc(text, func(r rune) bool { return r > ' ' }); i >= 0 && (text[i] == 'b' || text[i] == 'S') {
			parts := bytes.Fields(text)
			if len(parts) == 1 && string(parts[0]) == "begin" && b < 1<<31-2 {
				b++
			}
			if len(parts) >= 2 && string(parts[0]) == "SEALED" {
				if id, ok := plainNum(parts[1]); ok {
					lastUse.set(id, b+1)
				}
			}
		}
		if err != nil {
			break
		}
	}
	return fmt.Sprintf("%x", hash.Sum(nil))
}

var closing = map[string]bool{"seal": true, "define": true, "deftype": true, "theorem": true, "lemma": true}

func read(path string, st *state) (int, int, string) {
	st.typeIds, st.termIds, st.thms = st.typeIds[:0], st.termIds[:0], st.thms[:0]
	st.fresh = map[string]frozen{}
	st.steps, st.live = 0, 0
	sealed = map[int]frozen{}
	lastUse, everSealed, block, dropAfter = idTable{}, idTable{}, 0, nil
	clearTerms()
	before := scan(path)
	f, err := os.Open(path)
	need(err == nil, "cannot open "+path)
	defer f.Close()
	hash := sha256.New()
	in := buffered(f)
	defer releaseBuffer(in)
	first, err := in.ReadString('\n')
	need(err == nil && first == "pel-hol-3\n", "unknown format")
	hash.Write([]byte(first))
	number := 1
	last := ""
	var parts []string
	for {
		raw, err := readLine(in, nil)
		if len(raw) == 0 && err != nil {
			break
		}
		hash.Write(raw)
		number++
		if raw[len(raw)-1] != '\n' {
			panic(Bad{fmt.Sprintf("%s: line %d: the last line has no newline (the file was cut short)", path, number)})
		}
		parts = parts[:0]
		for word := range strings.FieldsSeq(string(raw)) {
			parts = append(parts, word)
		}
		if len(parts) == 0 {
			panic(Bad{fmt.Sprintf("%s: line %d: an empty line", path, number)})
		}
		line(path, number, parts[0], parts[1:], st)
		last = parts[0]
		if err != nil {
			break
		}
	}
	digest := fmt.Sprintf("%x", hash.Sum(nil))
	need(digest == before, path+": the file changed while it was read")
	if last != "" && !closing[last] {
		st.open = append(st.open, path)
	}
	sealed, lastUse, everSealed, dropAfter = map[int]frozen{}, idTable{}, idTable{}, nil
	for k, v := range st.fresh {
		named[k] = v
	}
	return st.steps, len(st.fresh), digest
}

func closure(p string, deps map[string][]string, out map[string]bool, order *[]string) {
	for _, d := range deps[p] {
		if !out[d] {
			out[d] = true
			closure(d, deps, out, order)
			*order = append(*order, d)
		}
	}
}

func graph(list string) {
	data, err := os.ReadFile(list)
	need(err == nil, "cannot read "+list)
	deps := map[string][]string{}
	var listed []string
	for _, l := range strings.Split(string(data), "\n") {
		var parts []string
		if strings.HasPrefix(l, `["`) {
			need(json.Unmarshal([]byte(l), &parts) == nil, "bad proof list in "+list)
		} else {
			parts = strings.Fields(l)
		}
		if len(parts) == 0 {
			continue
		}
		for _, p := range parts {
			need(strings.HasSuffix(p, ".holproof"), p+" is not a proof file")
		}
		_, twice := deps[parts[0]]
		need(!twice, parts[0]+" is listed twice")
		deps[parts[0]] = parts[1:]
		listed = append(listed, parts[0])
	}
	need(len(listed) > 0, "the list is empty")
	mark := map[string]int{}
	var topo []string
	var visit func(p string)
	visit = func(p string) {
		_, ok := deps[p]
		need(ok, p+" is used but not listed")
		need(mark[p] != 1, "the files use each other: "+p)
		if mark[p] == 2 {
			return
		}
		mark[p] = 1
		for _, d := range deps[p] {
			visit(d)
		}
		mark[p] = 2
		topo = append(topo, p)
	}
	for _, p := range listed {
		visit(p)
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	done := map[string]*delta{}
	axioms := map[string]bool{}
	steps, size, failed := 0, int64(0), 0
	var scratch tables
	for _, p := range topo {
		var order []string
		closure(p, deps, map[string]bool{}, &order)
		parts := make([]*delta, len(order))
		skip := ""
		for i, d := range order {
			parts[i] = done[d]
			if parts[i] == nil && skip == "" {
				skip = d
			}
		}
		if skip != "" {
			fmt.Fprintf(out, "skipped %s: it uses %s, which was rejected\n", p, skip)
			failed++
			continue
		}
		func() {
			defer func() {
				if e := recover(); e != nil {
					why := fmt.Sprint(e)
					if b, ok := e.(Bad); ok {
						why = b.why
					}
					if !strings.HasPrefix(why, p+": ") {
						why = p + ": " + why
					}
					fmt.Fprintf(out, "rejected: %s\n", why)
					out.Flush()
					cur = nil
					failed++
				}
			}()
			enter(parts)
			cur = newDelta()
			start := time.Now()
			st := &state{axioms: axioms, tables: scratch}
			count, lemmas, digest := read(p, st)
			scratch = st.tables
			need(len(st.open) == 0, "the file ends inside a block (it was cut short)")
			steps += count
			info, err := os.Stat(p)
			need(err == nil, "cannot read "+p)
			size += info.Size()
			var names []string
			for k, v := range st.fresh {
				cur.named[k] = v
				names = append(names, k)
			}
			clearTerms()
			shown := make([]string, len(st.proved))
			for i, q := range st.proved {
				shown[i] = show(thaw(q.concl)[0], nil)
				names = append(names, q.label)
			}
			for _, name := range logicNames {
				if _, ok := defs[name]; ok {
					checkLogic()
					break
				}
			}
			sort.Strings(names)
			fmt.Fprintf(out, "file %s: %d steps, %d lemmas, %d theorems, %d bytes, %d sealed kept at most, %.1f s, sha256 %s\n", p, count, lemmas, len(st.proved), info.Size(), st.live, time.Since(start).Seconds(), digest)
			fmt.Fprintf(out, "names %s:%s\n", p, " "+strings.Join(names, " "))
			for i, q := range st.proved {
				fmt.Fprintf(out, "theorem %s %s: %s\n", p, q.label, shown[i])
			}
			out.Flush()
			done[p] = cur
			cur = nil
		}()
	}
	var names []string
	for a := range axioms {
		names = append(names, a)
	}
	sort.Strings(names)
	need(failed == 0, fmt.Sprintf("%d of %d files were not accepted", failed, len(topo)))
	fmt.Fprintf(out, "ok: %d files, %d inference steps, %d bytes\n", len(topo), steps, size)
	fmt.Fprintf(out, "axioms: %s\n", strings.Join(names, ", "))
}

var deliveryCommand func([]string)
var deliveryError func(string)

func run(args []string) {
	if deliveryCommand == nil && len(args) == 1 {
		switch args[0] {
		case "--help", "-h":
			fmt.Println("pel-check PROOF.holproof ... [CONSTANT OUT] ...\npel-check --graph LIST")
			return
		case "--version", "-V":
			fmt.Println("pel-check 0.1.0  pel-hol-3")
			return
		}
	}
	if deliveryCommand != nil {
		deliveryCommand(args)
		return
	}
	if len(args) == 2 && args[0] == "--graph" {
		graph(args[1])
		return
	}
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
			fmt.Fprintf(out, "file %s: %d steps, %d lemmas, %.1f s, sha256 %s, %d sealed kept at most\n", path, count, lemmas, time.Since(start).Seconds(), digest, st.live)
			out.Flush()
		}
	}
	need(len(st.proved) > 0, "the file proves nothing")
	need(len(st.open) == 0, strings.Join(st.open, ", ")+": the file ends inside a block (it was cut short)")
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
	debug.SetGCPercent(150)
	debug.SetMemoryLimit(1 << 30)
	code := 0
	func() {
		defer func() {
			if e := recover(); e != nil {
				why := fmt.Sprint(e)
				if b, ok := e.(Bad); ok {
					why = b.why
				}
				if deliveryError != nil {
					deliveryError(why)
				} else {
					fmt.Printf("rejected: %s\n", why)
				}
				code = 1
			}
		}()
		run(os.Args[1:])
	}()
	os.Exit(code)
}

var computeRules = [...][2]string{
	{"suc_0", "(= (SUC 0) (BIT1 0))"},
	{"suc_b0", "(= (SUC (BIT0 n)) (BIT1 n))"},
	{"suc_b1", "(= (SUC (BIT1 n)) (BIT0 (SUC n)))"},
	{"b0_0", "(= (BIT0 0) 0)"},
	{"add_0l", "(= (+ 0 n) n)"},
	{"add_0r", "(= (+ n 0) n)"},
	{"add_00", "(= (+ (BIT0 m) (BIT0 n)) (BIT0 (+ m n)))"},
	{"add_01", "(= (+ (BIT0 m) (BIT1 n)) (BIT1 (+ m n)))"},
	{"add_10", "(= (+ (BIT1 m) (BIT0 n)) (BIT1 (+ m n)))"},
	{"add_11", "(= (+ (BIT1 m) (BIT1 n)) (BIT0 (SUC (+ m n))))"},
	{"mult_0l", "(= (* 0 n) 0)"},
	{"mult_00", "(= (* (BIT0 m) n) (BIT0 (* m n)))"},
	{"mult_11", "(= (* (BIT1 m) n) (+ n (BIT0 (* m n))))"},
	{"lt_true", "(==> (= (+ a (SUC d)) b) (<=> (< a b) T))"},
	{"lt_false", "(==> (= (+ b d) a) (<=> (< a b) F))"},
	{"le_true", "(==> (= (+ a d) b) (<=> (<= a b) T))"},
	{"le_false", "(==> (= (+ b (SUC d)) a) (<=> (<= a b) F))"},
	{"eq_lt", "(==> (= (+ a (SUC d)) b) (<=> (= a b) F))"},
	{"eq_gt", "(==> (= (+ b (SUC d)) a) (<=> (= a b) F))"},
	{"eq_refl", "(<=> (= n n) T)"},
	{"diff", "(==> (= (+ b d) a) (= (DIFF a b) d))"},
	{"div", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (DIV a b) q)))"},
	{"mod", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (MOD a b) r)))"},
	{"cond_t", "(= (COND T a:a b:a) a:a)"},
	{"cond_f", "(= (COND F a:a b:a) b:a)"},
	{"and_t", "(<=> (/\\ T p:b) p:b)"},
	{"and_f", "(<=> (/\\ F p:b) F)"},
	{"or_t", "(<=> (\\/ T p:b) T)"},
	{"or_f", "(<=> (\\/ F p:b) p:b)"},
	{"not_t", "(<=> (~ T) F)"},
	{"not_f", "(<=> (~ F) T)"},
}

var computeArity = map[string]int{"SUC": 1, "+": 2, "*": 2, "DIFF": 2, "DIV": 2, "MOD": 2, "<": 2, "<=": 2, "=": 2, "COND": 3, "/\\": 2, "\\/": 2, "~": 1}

var computeRequirements = func() map[string][]int {
	ids := map[string]int{}
	for i, rule := range computeRules {
		_, duplicate := ids[rule[0]]
		need(!duplicate, "duplicate characteristic theorem")
		ids[rule[0]] = i
	}
	m := map[string][]int{}
	for op := range computeArity {
		for _, name := range computeNeeds(op) {
			id, ok := ids[name]
			need(ok, "unknown characteristic theorem")
			m[op] = append(m[op], id)
		}
	}
	return m
}()

func computeNeeds(op string) []string {
	suc := []string{"suc_0", "suc_b0", "suc_b1"}
	add := append(suc, "add_0l", "add_0r", "add_00", "add_01", "add_10", "add_11")
	mul := append(append([]string{}, add...), "b0_0", "mult_0l", "mult_00", "mult_11")
	cmp := []string{"lt_true", "lt_false", "le_true", "le_false", "eq_lt", "eq_gt", "eq_refl"}
	switch op {
	case "SUC":
		return suc
	case "+":
		return add
	case "*":
		return mul
	case "<", "<=", "=":
		return append(append([]string{}, add...), cmp...)
	case "DIFF":
		return append(append([]string{}, add...), "diff")
	case "DIV":
		return append(append(append([]string{}, mul...), cmp...), "div")
	case "MOD":
		return append(append(append([]string{}, mul...), cmp...), "mod")
	case "COND":
		return []string{"cond_t", "cond_f"}
	case "/\\":
		return []string{"and_t", "and_f"}
	case "\\/":
		return []string{"or_t", "or_f"}
	}
	return []string{"not_t", "not_f"}
}

var ruleTokens = func() [][]string {
	split := strings.NewReplacer("(", " ( ", ")", " ) ")
	tokens := make([][]string, len(computeRules))
	for i, rule := range computeRules {
		tokens[i] = strings.Fields(split.Replace(rule[1]))
	}
	return tokens
}()

func ruleTerm(toks []string) (int, bool) {
	at := 0
	ok := true
	NUM := 0
	if _, has := arity["num"]; has {
		NUM = ta("num")
	} else {
		return 0, false
	}
	var atom func(tok string, first int) int
	atom = func(tok string, first int) int {
		var ty int
		switch tok {
		case "0":
			ty = NUM
		case "T", "F":
			ty = BOOL
		case "SUC", "BIT0", "BIT1":
			ty = fun(NUM, NUM)
		case "+", "*", "DIFF", "DIV", "MOD":
			ty = fun(NUM, NUM, NUM)
		case "<", "<=":
			ty = fun(NUM, NUM, BOOL)
		case "=":
			ty = fun(first, first, BOOL)
		case "<=>", "/\\", "\\/", "==>":
			ty = fun(BOOL, BOOL, BOOL)
		case "~":
			ty = fun(BOOL, BOOL)
		case "COND":
			ty = fun(BOOL, A, A, A)
		default:
			name, kind, _ := strings.Cut(tok, ":")
			switch kind {
			case "b":
				return mkVar(name, BOOL)
			case "a":
				return mkVar(name, A)
			}
			return mkVar(name, NUM)
		}
		name := tok
		if tok == "<=>" {
			name = "="
		}
		general, has := consts[name]
		if !has || !typeMatch(general, ty, map[string]int{}) {
			ok = false
			return mkVar("bad", ty)
		}
		return mkConst(name, ty)
	}
	var read func() int
	read = func() int {
		tok := toks[at]
		at++
		if tok != "(" {
			return atom(tok, 0)
		}
		head := toks[at]
		at++
		var args []int
		for toks[at] != ")" {
			args = append(args, read())
		}
		at++
		f := atom(head, termType[args[0]])
		if !ok {
			return f
		}
		return apply(f, args...)
	}
	t := read()
	return t, ok
}

type cval struct {
	kind byte
	n    *big.Int
	b    bool
	c    int
	args []cval
}

type computeCode struct {
	have  [len(computeRules)]bool
	funs  map[string][3]int
	pars  map[string][]int
	ctors map[string]int
	fuel  int
	cells int
	num   int
}

func monoTerm(t int) bool {
	return items[t].ground
}

func stripApp(t int) (int, []int) {
	var args []int
	for items[t].kind == 'a' {
		args = append(args, items[t].b)
		t = items[t].a
	}
	for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
		args[i], args[j] = args[j], args[i]
	}
	return t, args
}

func resultType(ty int) int {
	for {
		item := tyItems[ty]
		if item.isVar || item.name != "fun" {
			return ty
		}
		ty = item.args[1]
	}
}

func typeArity(ty int) int {
	n := 0
	for {
		item := tyItems[ty]
		if item.isVar || item.name != "fun" {
			return n
		}
		ty = item.args[1]
		n++
	}
}

func isFun(ty int) bool {
	item := tyItems[ty]
	return !item.isVar && item.name == "fun"
}

func reservedName(name string) bool {
	_, op := computeArity[name]
	return op || name == "0" || name == "BIT0" || name == "BIT1" || name == "T" || name == "F"
}

func cnum(t int) (*big.Int, bool) {
	if items[t].kind == 'c' && items[t].name == "0" {
		return new(big.Int), true
	}
	if items[t].kind == 'a' {
		h := items[items[t].a]
		if h.kind == 'c' && (h.name == "BIT0" || h.name == "BIT1") {
			v, ok := numeral(t)
			need(ok, "COMPUTE: the numeral is not normal")
			need(v.BitLen() <= 128, "COMPUTE: the numeral is too large")
			return v, true
		}
	}
	return nil, false
}

func (code *computeCode) check(t int, params []int) {
	if _, ok := cnum(t); ok {
		return
	}
	head, args := stripApp(t)
	item := items[head]
	switch item.kind {
	case 'v':
		found := false
		for _, p := range params {
			found = found || p == head
		}
		if !found {
			panic(Bad{"COMPUTE: free variable " + item.name})
		}
		need(len(args) == 0, "COMPUTE: a variable is applied")
		return
	case 'c':
	default:
		panic(Bad{"COMPUTE: abstractions are not computed"})
	}
	name := item.name
	switch {
	case name == "T" || name == "F":
		need(len(args) == 0, "COMPUTE: T or F applied")
	case computeArity[name] > 0:
		if len(args) != computeArity[name] {
			panic(Bad{"COMPUTE: wrong number of arguments for " + name})
		}
		if name == "=" {
			need(termType[args[0]] == code.num, "COMPUTE: equality is built in only on numbers")
		}
		for _, r := range computeRequirements[name] {
			if !code.have[r] {
				panic(Bad{"COMPUTE: " + name + " needs the theorem " + computeRules[r][0]})
			}
		}
	default:
		if f, ok := code.funs[name]; ok {
			if f[0] != item.b {
				panic(Bad{"COMPUTE: " + name + " is used at another type"})
			}
			if len(code.pars[name]) != len(args) {
				panic(Bad{"COMPUTE: " + name + " is not fully applied"})
			}
		} else if ty, ok := code.ctors[name]; ok {
			if ty != item.b {
				panic(Bad{"COMPUTE: " + name + " is used at another type"})
			}
			if typeArity(ty) != len(args) {
				panic(Bad{"COMPUTE: " + name + " is not fully applied"})
			}
		} else {
			panic(Bad{"COMPUTE: " + name + " is neither built in nor given"})
		}
	}
	for _, a := range args {
		code.check(a, params)
	}
}

func (code *computeCode) eval(t int, env map[int]cval, depth int) cval {
	need(code.fuel > 0, "COMPUTE: out of fuel")
	code.fuel--
	need(depth < 4000, "COMPUTE: too deep")
	d := depth + 1
	if v, ok := cnum(t); ok {
		return cval{kind: 'n', n: v}
	}
	head, args := stripApp(t)
	item := items[head]
	if item.kind == 'v' {
		v, ok := env[head]
		need(ok, "COMPUTE: free variable")
		return v
	}
	name := item.name
	truth := func(t int) bool {
		v := code.eval(t, env, d)
		need(v.kind == 'b', "COMPUTE: expected a truth value")
		return v.b
	}
	number := func(t int) *big.Int {
		v := code.eval(t, env, d)
		need(v.kind == 'n', "COMPUTE: expected a number")
		return v.n
	}
	small := func(v *big.Int) cval {
		need(v.BitLen() <= 128, "COMPUTE: overflow")
		return cval{kind: 'n', n: v}
	}
	switch name {
	case "T", "F":
		return cval{kind: 'b', b: name == "T"}
	case "COND":
		if truth(args[0]) {
			return code.eval(args[1], env, d)
		}
		return code.eval(args[2], env, d)
	case "/\\":
		return cval{kind: 'b', b: truth(args[0]) && truth(args[1])}
	case "\\/":
		return cval{kind: 'b', b: truth(args[0]) || truth(args[1])}
	case "~":
		return cval{kind: 'b', b: !truth(args[0])}
	case "SUC":
		return small(new(big.Int).Add(number(args[0]), big.NewInt(1)))
	case "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "=":
		a := number(args[0])
		b := number(args[1])
		switch name {
		case "+":
			return small(new(big.Int).Add(a, b))
		case "*":
			return small(new(big.Int).Mul(a, b))
		case "DIFF":
			need(a.Cmp(b) >= 0, "COMPUTE: DIFF below zero is not known")
			return small(new(big.Int).Sub(a, b))
		case "DIV":
			need(b.Sign() > 0, "COMPUTE: division by zero is not known")
			return small(new(big.Int).Div(a, b))
		case "MOD":
			need(b.Sign() > 0, "COMPUTE: division by zero is not known")
			return small(new(big.Int).Mod(a, b))
		case "<":
			return cval{kind: 'b', b: a.Cmp(b) < 0}
		case "<=":
			return cval{kind: 'b', b: a.Cmp(b) <= 0}
		}
		return cval{kind: 'b', b: a.Cmp(b) == 0}
	}
	vals := make([]cval, len(args))
	for i, a := range args {
		vals[i] = code.eval(a, env, d)
	}
	if f, ok := code.funs[name]; ok {
		inner := map[int]cval{}
		for i, p := range code.pars[name] {
			inner[p] = vals[i]
		}
		return code.eval(f[1], inner, d)
	}
	code.cells -= 1 + len(vals)
	need(code.cells >= 0, "COMPUTE: out of memory")
	return cval{kind: 'd', c: head, args: vals}
}

func (code *computeCode) term(v cval) int {
	switch v.kind {
	case 'n':
		out := mkConst("0", code.num)
		for i := v.n.BitLen() - 1; i >= 0; i-- {
			name := "BIT0"
			if v.n.Bit(i) == 1 {
				name = "BIT1"
			}
			out = app(mkConst(name, fun(code.num, code.num)), out)
		}
		return out
	case 'b':
		if v.b {
			return mkConst("T", BOOL)
		}
		return mkConst("F", BOOL)
	}
	out := v.c
	for _, a := range v.args {
		out = app(out, code.term(a))
	}
	return out
}

func compute(args []string, thms []thm, termIds []int) thm {
	at := 0
	next := func() int {
		need(at < len(args), "COMPUTE: too few arguments")
		at++
		return num(args[at-1])
	}
	t := closed(termIds[next()])
	code := &computeCode{funs: map[string][3]int{}, pars: map[string][]int{}, ctors: map[string]int{}, fuel: 40000000, cells: 4000000, num: -1}
	if _, hasNum := arity["num"]; hasNum {
		code.num = ta("num")
	}
	if characteristicTerms == nil {
		characteristicTerms = make(map[int]int, len(computeRules))
		for i := range computeRules {
			if e, ok := ruleTerm(ruleTokens[i]); ok {
				characteristicTerms[e] = i
			}
		}
	}
	nr := next()
	for i := 0; i < nr; i++ {
		th := thms[next()]
		need(len(th.hyps) == 0, "COMPUTE: a characteristic theorem has hypotheses")
		id, ok := characteristicTerms[th.concl]
		need(ok, "COMPUTE: not a characteristic theorem")
		code.have[id] = true
	}
	ne := next()
	var bodies [][2]int
	var parsList [][]int
	for i := 0; i < ne; i++ {
		th := thms[next()]
		need(len(th.hyps) == 0, "COMPUTE: a code equation has hypotheses")
		l, r := destEq(th.concl)
		need(monoTerm(l) && monoTerm(r), "COMPUTE: a code equation has type variables")
		head, params := stripApp(l)
		need(items[head].kind == 'c', "COMPUTE: a code equation must define a constant")
		name := items[head].name
		need(!reservedName(name), "COMPUTE: "+name+" is built in")
		for j, x := range params {
			need(items[x].kind == 'v', "COMPUTE: an argument is not a variable")
			for _, y := range params[:j] {
				need(x != y, "COMPUTE: a variable is repeated")
			}
			need(!isFun(termType[x]), "COMPUTE: a function argument")
		}
		need(!isFun(termType[r]), "COMPUTE: "+name+" gives a function")
		_, twice := code.funs[name]
		need(!twice, "COMPUTE: "+name+" is given twice")
		code.funs[name] = [3]int{items[head].b, r, 0}
		code.pars[name] = params
		bodies = append(bodies, [2]int{r, 0})
		parsList = append(parsList, params)
	}
	nc := next()
	for i := 0; i < nc; i++ {
		c := termIds[next()]
		item := items[c]
		need(item.kind == 'c' && !reservedName(item.name) && monoTerm(c), "COMPUTE: bad constructor")
		res := resultType(item.b)
		need(res != code.num && res != BOOL, "COMPUTE: a constructor makes a number or a truth value")
		_, a := code.funs[item.name]
		_, b := code.ctors[item.name]
		need(!a && !b, "COMPUTE: "+item.name+" is given twice")
		code.ctors[item.name] = item.b
	}
	need(at == len(args), "COMPUTE: too many arguments")
	for i, b := range bodies {
		code.check(b[0], parsList[i])
	}
	code.check(t, nil)
	v := code.eval(t, map[int]cval{}, 0)
	return thm{nil, mkEq(t, code.term(v))}
}
