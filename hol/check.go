package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"runtime/debug"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
)

type Bad struct{ why string }

func need(ok bool, why string) {
	if !ok {
		panic(Bad{why})
	}
}

func plainNum[T string | []byte](text T) (int, bool) {
	if len(text) == 0 || len(text) > 9 || text[0] == '0' && len(text) > 1 {
		return 0, false
	}
	n := 0
	for i := 0; i < len(text); i++ {
		c := text[i] - '0'
		if c > 9 {
			return 0, false
		}
		n = n*10 + int(c)
	}
	return n, true
}

func num(text string) int {
	n, ok := plainNum(text)
	if ok {
		return n
	}
	for _, c := range []byte(text) {
		if c < '0' || c > '9' {
			panic(Bad{text + " is not a number (a negative or malformed reference)"})
		}
	}
	panic(Bad{text + " is not a number of one to nine digits without leading zeros"})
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

var slotSpace [1 << 16]slot
var usedSlots int

func looseSlots(size int) []slot {
	if size == 0 {
		return nil
	}
	if size > len(slotSpace)-usedSlots {
		return make([]slot, 0, size)
	}
	start := usedSlots
	usedSlots += size
	return slotSpace[start:start:usedSlots]
}

var items []node

type index map[[2]int]int

type termEntry struct {
	generation uint64
	id         int
}

const (
	termBits   = 15
	termSlots  = 1 << termBits
	termProbes = 6
)

var termTable [termSlots]termEntry
var termGeneration uint64 = 1

func termBucket(kind byte, a, b int) int {
	key := uint64(a)*0x9e3779b97f4a7c15 ^ uint64(b)*0xbf58476d1ce4e5b9 ^ uint64(kind)*0x94d049bb133111eb
	return int(key >> (64 - termBits))
}

func termLookup(kind byte, a, b int) (int, bool) {
	start := termBucket(kind, a, b)
	for step := 0; step < termProbes; step++ {
		cell := termTable[(start+step)&(termSlots-1)]
		if cell.generation != termGeneration {
			return 0, false
		}
		item := items[cell.id]
		if item.kind == kind && item.a == a && item.b == b {
			return cell.id, true
		}
	}
	n, ok := plainIndex[kind][[2]int{a, b}]
	return n, ok
}

func indexTerm(item node, n int) {
	start := termBucket(item.kind, item.a, item.b)
	for step := 0; step < termProbes; step++ {
		cell := &termTable[(start+step)&(termSlots-1)]
		if cell.generation != termGeneration {
			*cell = termEntry{termGeneration, n}
			return
		}
	}
	plainIndex[item.kind][[2]int{item.a, item.b}] = n
}

var plainIndex = [...]index{'a': {}, 'b': {}, 'l': {}}
var nameIndex = map[nameKey]int{}
var termType []int
var termLoose [][]slot
var termFree [][]int
var characteristicTerms map[int]int

func clearTerms() {
	usedSlots = 0
	termGeneration++
	if termGeneration == 0 {
		clear(termTable[:])
		termGeneration = 1
	}

	if cap(frozenIDs.index) > 500000 || cap(frozenIDs.order) > 500000 {
		frozenIDs = numbering{}
	}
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
	return termLookup(item.kind, item.a, item.b)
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
		indexTerm(item, n)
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
	return put(item, ty, append(looseSlots(1), slot{i, ty}), nil)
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
	if n, ok := termLookup('a', f, x); ok {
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
			loose = looseSlots(len(lf) + len(lx))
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
	if n, ok := termLookup('l', ty, body); ok {
		return n
	}
	a, r := destFun(ty)
	need(r == termType[body], "ill-typed abstraction")
	if t, ok := looseAt(body, 0); ok {
		need(t == a, "a bound variable has the wrong type")
	}
	loose := looseSlots(len(termLoose[body]))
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

type numbering struct {
	order []int
	index []int
}

var frozenIDs numbering

func (n *numbering) visit(t int) int {
	if id := n.index[t]; id != 0 {
		return id - 1
	}
	item := items[t]
	switch item.kind {
	case 'a':
		n.visit(item.a)
		n.visit(item.b)
	case 'l':
		n.visit(item.b)
	}
	n.order = append(n.order, t)
	n.index[t] = len(n.order)
	return len(n.order) - 1
}

func (n *numbering) release() {
	for _, t := range n.order {
		n.index[t] = 0
	}
	n.order = n.order[:0]
}

func freeze(roots ...int) frozen {
	n := &frozenIDs
	defer n.release()
	if len(n.index) < len(items) {
		n.index = append(n.index, make([]int, len(items)-len(n.index))...)
	}
	ends := make([]int, len(roots))
	for i, t := range roots {
		ends[i] = n.visit(t)
	}
	nodes := make([]node, len(n.order))
	for i, t := range n.order {
		q := items[t]
		switch q.kind {
		case 'a':
			q.a = n.index[q.a] - 1
			q.b = n.index[q.b] - 1
		case 'l':
			q.b = n.index[q.b] - 1
		}
		nodes[i] = q
	}
	return frozen{nodes, ends}
}

func thaw(f frozen) []int {
	var local [64]int
	made := local[:0]
	if len(f.nodes) > len(local) {
		made = make([]int, 0, len(f.nodes))
	}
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
	memo := rewriteTables.Get().(map[[2]int]int)
	r := rebuilder{leaf, skip, memo}
	out := r.run(t, 0)
	if len(memo) <= 4096 {
		clear(memo)
		rewriteTables.Put(memo)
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
	hyps        []int
	left, right int
}

func assertion(hyps []int, p int) thm {
	need(termType[closed(p)] == BOOL, "expected a proposition")
	return thm{hyps, p, -1}
}

func equation(hyps []int, a, b int) thm {
	need(termType[closed(a)] == termType[closed(b)], "equation has different types")
	return thm{hyps, a, b}
}

func (t thm) conclusion() int {
	if t.right < 0 {
		return t.left
	}
	return mkEq(t.left, t.right)
}

func (t thm) sides() (int, int) {
	if t.right < 0 {
		return destEq(t.left)
	}
	return t.left, t.right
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
	item := items[th.conclusion()]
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
		return equation(nil, tm(0), tm(0))
	case "TRANS":
		t1, t2 := th(0), th(1)
		a, b := t1.sides()
		c, d := t2.sides()
		need(b == c, "TRANS: the middle terms differ")
		return equation(union(t1.hyps, t2.hyps), a, d)
	case "COMB":
		t1, t2 := th(0), th(1)
		f, g := t1.sides()
		x, y := t2.sides()
		left := app(f, x)
		return equation(union(t1.hyps, t2.hyps), left, app(g, y))
	case "ABS":
		x, t := tm(0), th(1)
		need(items[x].kind == 'v', "ABS: expected a variable")
		for _, h := range t.hyps {
			need(!has(termFree[h], x), "ABS: free in a hypothesis")
		}
		a, b := t.sides()
		left := abstract(x, a)
		return equation(t.hyps, left, abstract(x, b))
	case "BETA":
		return equation(nil, tm(0), beta(tm(0)))
	case "ASSUME":
		need(termType[closed(tm(0))] == BOOL, "ASSUME: expected a proposition")
		return assertion([]int{tm(0)}, tm(0))
	case "EQMP":
		t1, t2 := th(0), th(1)
		a, b := t1.sides()
		need(a == t2.conclusion(), "EQMP: the propositions differ")
		return assertion(union(t1.hyps, t2.hyps), b)
	case "DEDUCT":
		t1, t2 := th(0), th(1)
		p, q := t1.conclusion(), t2.conclusion()
		return equation(union(without(t1.hyps, q), without(t2.hyps, p)), p, q)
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
		return assertion(hyps, retype(t.conclusion(), env, memo))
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
		return assertion(hyps, substitute(t.conclusion(), env, keys))
	case "DEF":
		d, ok := defs[args[0]]
		need(ok, "unknown definition")
		return equation(nil, mkConst(args[0], consts[args[0]]), thaw(d)[0])
	case "ABSREP", "REPABS":
		d, ok := typedefs[args[0]]
		need(ok, "unknown type definition")
		both := thaw(d)
		if rule == "REPABS" {
			return assertion(nil, both[1])
		}
		return assertion(nil, both[0])
	case "AXIOM":
		return assertion(nil, axiom(args[0]))
	case "NAMED":
		d, ok := named[args[0]]
		if !ok {
			panic(Bad{args[0] + " is not proved in an earlier file"})
		}
		return assertion(nil, thaw(d)[0])
	case "SEALED":
		id := num(args[0])
		d, ok := sealed[id]
		if !ok && everSealed.get(id) != 0 {
			panic(Bad{"sealed theorem " + args[0] + " is used after the last use the first pass saw (the file changed while it was read)"})
		}
		need(ok, "unknown sealed theorem")
		if lastUse.get(id) == block+1 {
			dropAfter = append(dropAfter, id)
		}
		all := thaw(d)
		var hyps []int
		for _, h := range all[1:] {
			hyps = addTo(hyps, h)
		}
		return assertion(hyps, all[0])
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

func checkByteJoin() {
	checkLogic()
	seq, num := ta("bytes"), ta("num")
	need(consts["join"] == fun(seq, seq, seq) && consts["End"] == seq && consts["Byte"] == fun(num, seq, seq), "unexpected byte constructors")
	e := mkConst("End", seq)
	b, x, y := mkVar("b", num), mkVar("x", seq), mkVar("y", seq)
	join := func(l, r int) int { return apply(mkConst("join", fun(seq, seq, seq)), l, r) }
	cons := func(t int) int { return apply(mkConst("Byte", fun(num, seq, seq)), b, t) }
	base := forall(y, mkEq(join(e, y), y))
	step := forall(b, forall(x, forall(y, mkEq(join(cons(x), y), cons(join(x, y))))))
	def, ok := named["join_def"]
	need(ok && slices.Equal(thaw(def), []int{op("/\\", base, step)}), "missing checked byte concatenation equations")
}

func byteList(name string) []byte {
	d, ok := defs[name]
	need(ok, name+" is not defined")
	t := thaw(d)[0]
	var out []byte
	var pending []int
	joined, leaf := false, false
	for {
		switch items[t].kind {
		case 'c':
			n := items[t].name
			if n == "End" {
				if len(pending) == 0 {
					return out
				}
				t = pending[len(pending)-1]
				pending = pending[:len(pending)-1]
				leaf = false
			} else {
				part, ok := defs[n]
				need(joined && !leaf && ok && consts[n] == ta("bytes"), "expected a literal byte fragment")
				t = thaw(part)[0]
				leaf = true
			}
		case 'a':
			head, rest := items[t].a, items[t].b
			need(items[head].kind == 'a', "expected a byte list")
			cons, b := items[head].a, items[head].b
			need(items[cons].kind == 'c', "expected a byte list")
			if items[cons].name == "join" {
				need(!leaf && len(pending) < 3, "expected a list of blocks of byte fragments")
				if !joined {
					checkByteJoin()
					joined = true
				}
				pending = append(pending, rest)
				t = b
				continue
			}
			need(items[cons].name == "Byte", "expected a byte list")
			value := big.NewInt(0)
			if !(items[b].kind == 'c' && items[b].name == "0") {
				v, ok := numeral(b)
				need(ok, "expected a byte")
				value = v
			}
			need(value.Cmp(big.NewInt(256)) < 0, "expected a byte")
			out = append(out, byte(value.Int64()))
			t = rest
		default:
			panic(Bad{"expected a byte list"})
		}
	}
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
	case "end":
	case "begin":
		st.resetBlock()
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
			sealed[id] = freeze(append([]int{t.conclusion()}, t.hyps...)...)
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
	case "COMPUTE":
		st.thms = append(st.thms, st.compute(args))
		st.steps++
	case "define":
		st.program, st.parameters = nil, nil
		define(args[0], st.termIds[num(args[1])])
	case "deftype":
		st.program, st.parameters = nil, nil
		witness := st.thms[num(args[3])]
		need(witness.conclusion() == st.termIds[num(args[4])], "the statement differs")
		defineType(args[0], args[1], args[2], witness)
	case "theorem", "lemma":
		t := st.thms[num(args[1])]
		need(len(t.hyps) == 0, "the theorem has hypotheses")
		conclusion := t.conclusion()
		need(conclusion == st.termIds[num(args[2])], "the statement differs")
		need(len(termFree[conclusion]) == 0, "the theorem has free variables")
		saved := freeze(conclusion)
		if old, ok := st.stated[args[0]]; ok {
			need(old.equal(saved), args[0]+" names another statement in this file")
		}
		st.stated[args[0]] = saved
		if kind == "theorem" {
			st.proved = append(st.proved, labelled{args[0], saved})
		} else {
			_, old := named[args[0]]
			_, new := st.fresh[args[0]]
			need(!old && !new, args[0]+" is already proved")
			st.fresh[args[0]] = saved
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
	program    *computeCode
	parameters []string
	reuse      *reuse
	digest     string
	fresh      map[string]frozen
	stated     map[string]frozen
	proved     []labelled
	axioms     map[string]bool
	steps      int
	live       int
}

func (st *state) resetBlock() {
	st.typeIds, st.termIds, st.thms = st.typeIds[:0], st.termIds[:0], st.thms[:0]
	st.program, st.parameters = nil, nil
	clearTerms()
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

const localWindow = 8 << 20
const toolVersion = "0.2.0-dev"
const proofFormat = "pel-hol-4"
const proofHeader = proofFormat + "\n"

func scopeLine[T string | []byte](text T, b int32) int32 {
	if string(text) == "begin\n" && b < 1<<31-2 {
		return b + 1
	}
	if len(text) > 8 && string(text[:7]) == "SEALED " {
		if id, ok := plainNum(text[7 : len(text)-1]); ok {
			lastUse.set(id, b+1)
		}
	}
	return b
}

func checkHeader(path, first string) {
	if first == proofHeader {
		return
	}
	why := "unknown format"
	first = strings.TrimSuffix(first, "\n")
	if old, ok := strings.CutPrefix(first, "pel-hol-"); ok && first != proofFormat {
		if _, ok := plainNum(old); ok {
			why = "the old format " + first + ", make the proof again"
		}
	}
	panic(Bad{path + ": line 1: " + why + " (expected " + proofFormat + ")"})
}

type shape struct{ least, more int }

var shapes = map[string]shape{
	"begin": {}, "end": {},
	"tv": {1, 0}, "REFL": {1, 0}, "BETA": {1, 0}, "ASSUME": {1, 0}, "DEF": {1, 0}, "ABSREP": {1, 0},
	"REPABS": {1, 0}, "AXIOM": {1, 0}, "NAMED": {1, 0}, "SEALED": {1, 0},
	"v": {2, 0}, "c": {2, 0}, "b": {2, 0}, "a": {2, 0}, "l": {2, 0}, "seal": {2, 0}, "define": {2, 0},
	"TRANS": {2, 0}, "COMB": {2, 0}, "ABS": {2, 0}, "EQMP": {2, 0}, "DEDUCT": {2, 0},
	"theorem": {3, 0}, "lemma": {3, 0}, "deftype": {5, 0},
	"ta": {1, 1}, "COMPUTE": {1, 1}, "INST": {1, 2}, "INSTTYPE": {1, 2},
}

func words(path string, number int, text, last string, whole bool, parts []string) []string {
	bad := func(why string) {
		panic(Bad{fmt.Sprintf("%s: line %d: %s", path, number, why)})
	}
	if !whole {
		bad("the last line has no newline (the file was cut short)")
	}
	if text == "" {
		bad("an empty line")
	}
	parts = parts[:0]
	start := 0
	for i := 0; i <= len(text); i++ {
		if i < len(text) && text[i] > ' ' && text[i] < 127 {
			continue
		}
		if i == start || i < len(text) && text[i] != ' ' {
			bad("expected words of plain ASCII with one blank between them")
		}
		parts = append(parts, text[start:i])
		start = i + 1
	}
	follows(path, number, parts[0], last)
	form, ok := shapes[parts[0]]
	if !ok {
		bad(parts[0] + ": unknown kind of line")
	}
	if rest := len(parts) - 1 - form.least; rest != 0 && (form.more == 0 || rest < 0 || rest%form.more != 0) {
		bad(parts[0] + ": the number of words does not fit this kind of line")
	}
	return parts
}

func follows(path string, number int, kind, last string) {
	if last == "end" {
		panic(Bad{fmt.Sprintf("%s: line %d: a line after the last line `end`", path, number)})
	}
	if kind == "end" && last != "" && !closing[last] {
		panic(Bad{fmt.Sprintf("%s: line %d: end: the file ends inside a block", path, number)})
	}
}

func scan(path string, windows *[]int64) string {
	f, err := os.Open(path)
	need(err == nil, "cannot open "+path)
	defer f.Close()
	hash := sha256.New()
	in := buffered(f)
	defer releaseBuffer(in)
	var keep []byte
	var b int32
	var position int64
	start := int64(len(proofHeader))
	if windows != nil {
		if info, err := f.Stat(); err != nil || info.Size() <= localWindow {
			windows = nil
		}
	}
	for {
		text, err := readLine(in, keep)
		if windows != nil {
			if position-start >= 1<<20 && string(text) == "begin\n" {
				*windows = append(*windows, position)
				start = position
				if len(*windows) == 4096 {
					windows = nil
				}
			}
			position += int64(len(text))
		}
		hash.Write(text)
		b = scopeLine(text, b)
		if err != nil {
			break
		}
	}
	if windows != nil && position > start {
		*windows = append(*windows, position)
	}
	return fmt.Sprintf("%x", hash.Sum(nil))
}

var closing = map[string]bool{"seal": true, "define": true, "deftype": true, "theorem": true, "lemma": true}

type premise struct {
	kind  string
	name  string
	proof frozen
}

func (p premise) current() (frozen, bool) {
	var f frozen
	var ok bool
	switch p.kind {
	case "DEF":
		f, ok = defs[p.name]
	case "ABSREP", "REPABS":
		f, ok = typedefs[p.name]
	case "NAMED":
		f, ok = named[p.name]
	case "SEALED":
		f, ok = sealed[num(p.name)]
	}
	return f, ok
}

type obligation struct {
	epoch            int
	reads            []premise
	result           frozen
	id, lines, steps int
}

func (f frozen) equal(g frozen) bool {
	return slices.Equal(f.ends, g.ends) && slices.Equal(f.nodes, g.nodes)
}

func (o *obligation) valid() bool {
	for _, p := range o.reads {
		f, ok := p.current()
		if !ok || !f.equal(p.proof) {
			return false
		}
	}
	return true
}

func (o *obligation) apply(st *state) {
	need(everSealed.get(o.id) == 0, "the theorem is already sealed")
	everSealed.set(o.id, 1)
	for _, p := range o.reads {
		if p.kind == "SEALED" {
			id := num(p.name)
			if lastUse.get(id) == block+1 {
				dropAfter = append(dropAfter, id)
			}
		}
	}
	if lastUse.get(o.id) >= block+1 {
		sealed[o.id] = o.result
		st.live = max(st.live, len(sealed))
	}
	st.steps += o.steps
}

func sealKey(raw string) string {
	body, _, _ := strings.Cut(raw, "\nseal ")
	first, _, found := strings.Cut(body, "\nSEALED ")
	if !found || len(first) >= len(body)/2 {
		return first
	}
	_, last, _ := strings.Cut(body[strings.LastIndex(body, "\nSEALED ")+len("\nSEALED "):], "\n")
	if len(last) > len(first) {
		return last
	}
	return first
}

func matchSealNumber(old, fresh, prefix string, delimiter byte) (string, string, string, string, bool) {
	i := strings.Index(old, prefix)
	if i < 0 || !strings.HasPrefix(fresh, old[:i+len(prefix)]) {
		return "", "", "", "", false
	}
	old = old[i+len(prefix):]
	fresh = fresh[i+len(prefix):]
	x, y := strings.IndexByte(old, delimiter), strings.IndexByte(fresh, delimiter)
	if x < 1 || y < 1 {
		return "", "", "", "", false
	}
	if _, ok := plainNum(fresh[:y]); !ok {
		return "", "", "", "", false
	}
	return old[x:], fresh[y:], old[:x], fresh[:y], true
}

func (o *obligation) relabel(old, fresh string) *obligation {
	updated := *o
	updated.reads = slices.Clone(o.reads)
	for i, p := range updated.reads {
		if p.kind != "SEALED" {
			continue
		}
		a, b, x, y, ok := matchSealNumber(old, fresh, "\nSEALED ", '\n')
		if !ok || x != p.name {
			return nil
		}
		old, fresh = a, b
		updated.reads[i].name = strings.Clone(y)
	}
	a, b, x, y, ok := matchSealNumber(old, fresh, "\nseal ", ' ')
	if !ok || x != strconv.Itoa(o.id) || a != b {
		return nil
	}
	updated.id = num(y)
	return &updated
}

type declaredConstant struct {
	name string
	kind int
}

type obligations struct {
	extends          []declaredConstant
	signature, types map[string]int
	proofs           map[string]*obligation
	aliases          map[string]string
	size, source     int
}

type reuse struct {
	sequence           bool
	early              *reuse
	prechecked         int
	previewing         bool
	headers            []string
	transient          bool
	old                *obligations
	next               *obligations
	matching           bool
	count, hits, saved int
	windowed           bool
	charged            map[*node]bool
	added              []*node
}

func (r *reuse) stopSequence() {
	r.sequence, r.transient = false, true
	r.old, r.next, r.charged = nil, nil, nil
}

func snapshotSignature() *obligations {
	return &obligations{signature: maps.Clone(consts), types: maps.Clone(arity), proofs: map[string]*obligation{}, aliases: map[string]string{}}
}

func (r *reuse) beginSequence() {
	if len(consts)+len(arity) > 8192 {
		r.stopSequence()
		return
	}
	if r.old != nil && maps.Equal(consts, r.old.signature) && maps.Equal(arity, r.old.types) {
		r.matching = true
	} else {
		r.old = nil
	}
	r.next = snapshotSignature()
}

func (r *reuse) extend(name string) {
	t := declaredConstant{name, consts[name]}
	k := len(r.next.extends)
	if r.old != nil && (k >= len(r.old.extends) || t != r.old.extends[k]) {
		r.old = nil
	}
	r.next.extends = append(r.next.extends, t)
}

func (r *reuse) retain(raw string, o *obligation) {
	if r.transient || len(consts)+len(arity) > 8192 || len(o.result.ends) == 0 {
		return
	}
	budget := 8 << 20
	if r.sequence {
		if o.steps <= 8 {
			return
		}
		budget = 16 << 20
	}
	cost := 160 + 80*cap(o.reads)
	if r.windowed {
		budget = 16 << 20
		if r.previewing {
			budget = 48 << 20
		}
		cost += len(raw)
	}
	if r.charged == nil {
		r.charged = make(map[*node]bool)
	}
	r.added = r.added[:0]
	account := func(f frozen) {
		cost += 8 * cap(f.ends)
		if len(f.nodes) > 0 {
			k := &f.nodes[0]
			if r.charged[k] {
				return
			}
			r.charged[k] = true
			r.added = append(r.added, k)
		}
		cost += 48 * cap(f.nodes)
	}
	account(o.result)
	for _, p := range o.reads {
		account(p.proof)
	}
	if r.next == nil {
		r.next = snapshotSignature()
	}
	if len(r.next.proofs) < 4096 && cost <= budget-r.next.size {
		if r.windowed && !r.previewing {
			raw = strings.Clone(raw)
		}
		r.next.size += cost
		r.next.proofs[raw] = o
		if !r.previewing {
			r.next.aliases[sealKey(raw)] = raw
		}
	} else {
		for _, key := range r.added {
			delete(r.charged, key)
		}
	}
	clear(r.added)
}

func (r *reuse) find(raw string) *obligation {
	if r.old == nil {
		return nil
	}
	if !r.matching {
		if !maps.Equal(consts, r.old.signature) || !maps.Equal(arity, r.old.types) {
			return nil
		}
		r.matching = true
	}
	o := r.old.proofs[raw]
	if o == nil {
		old, ok := r.old.aliases[sealKey(raw)]
		if !ok {
			return nil
		}
		o = r.old.proofs[old].relabel(old, raw)
		if o != nil && lastUse.get(o.id) < block+1 {
			return nil
		}
	}
	if o == nil || (r.sequence && o.epoch != len(r.next.extends)) || !o.valid() {
		return nil
	}
	return o
}

var proofBuffers = sync.Pool{New: func() any { return new([64 << 10]byte) }}

const localSnapshot = 32 << 20

func proofText(f *os.File, size int64, before string) string {
	path := f.Name()
	need(size >= 0 && size <= localSnapshot, "invalid local proof size "+path)
	var text strings.Builder
	text.Grow(int(size))
	hash := sha256.New()
	buffer := proofBuffers.Get().(*[64 << 10]byte)
	n, err := io.CopyBuffer(io.MultiWriter(&text, hash), io.LimitReader(f, size+1), buffer[:])
	proofBuffers.Put(buffer)
	need(err == nil && n == size && fmt.Sprintf("%x", hash.Sum(nil)) == before, path+": the file changed while it was read")
	return text.String()
}

func readObligations(f *os.File, st *state, size int64, before string) (int, int, string) {
	raw := proofText(f, size, before)
	path := f.Name()
	first, data, whole := strings.Cut(raw, "\n")
	if whole {
		first += "\n"
	}
	checkHeader(path, first)
	if st.digest != "" {
		var b int32
		for row := range strings.Lines(data) {
			b = scopeLine(row, b)
		}
		st.reuse.windowed = !st.reuse.sequence && size > localWindow
	}
	number, last := checkBlocks(path, st, data, 1, "")
	if st.reuse.next != nil && !st.reuse.windowed {
		st.reuse.next.source = len(raw)
	}
	return finishRead(path, st, number, last, before)
}

func checkBlocks(path string, st *state, data string, number int, last string) (int, string) {
	var parts []string
	var ok, whole bool
	r := st.reuse
	for len(data) > 0 {
		end := strings.Index(data, "\nbegin\n") + 1
		if end == 0 {
			end = len(data)
			if strings.HasSuffix(data, "\nend\n") {
				end -= len("end\n")
			}
		}
		text := data[:end]
		data = data[end:]
		body, started := strings.CutPrefix(text, "begin\n")
		if started {
			number++
			follows(path, number, "begin", last)
			line(path, number, "begin", nil, st)
			last = "begin"
			o := r.find(text)
			if o != nil {
				r.hits++
				r.saved += o.steps
			} else if r.early != nil && len(r.early.headers) == 0 && r.early.old.proofs[text] != nil {
				o = r.early.find(text)
				if o != nil {
					r.prechecked += o.steps
				}
			}
			if o != nil {
				o.apply(st)
				number += o.lines
				last = "seal"
				r.count++
				if !r.previewing {
					r.retain(text, o)
				}
				continue
			}
		}
		candidate := started
		var o obligation
		steps, first := st.steps, number
		for len(body) > 0 {
			var input string
			input, body, whole = strings.Cut(body, "\n")
			number++
			parts = words(path, number, input, last, whole, parts)
			switch parts[0] {
			case "b", "a", "l", "REFL", "TRANS", "COMB", "ABS", "BETA", "ASSUME", "EQMP", "DEDUCT", "INST", "INSTTYPE", "COMPUTE", "seal":
			default:
				for i := range parts {
					parts[i] = strings.Clone(parts[i])
				}
			}
			last = parts[0]
			if r.previewing {
				switch last {
				case "begin", "end", "deftype", "theorem", "lemma":
					panic(Bad{"unexpected command in preview"})
				case "seal", "define":
					need(body == "", "premature preview terminator")
				}
			}
			line(path, number, last, parts[1:], st)
			switch last {
			case "define", "deftype":
				if r.sequence && last == "define" && len(r.next.extends) < 1024 {
					r.extend(parts[1])
					candidate = false
					break
				}
				if r.sequence {
					r.stopSequence()
				}
				r.next, r.matching, r.charged = nil, false, nil
				if r.previewing {
					need(last == "define" && len(r.headers) < 16 && len(text) <= 256<<10, "unexpected preview declaration")
					r.headers = append(r.headers, strings.Clone(text))
				}
				if r.early != nil {
					if len(r.early.headers) > 0 && r.early.headers[0] == text {
						r.early.headers = r.early.headers[1:]
					} else {
						r.early = nil
					}
				}
				candidate = false
			case "tv", "ta", "v", "c", "b", "a", "l", "REFL", "TRANS", "COMB", "ABS", "BETA", "ASSUME", "EQMP", "DEDUCT", "INSTTYPE", "INST", "COMPUTE":
			case "DEF", "NAMED", "SEALED", "ABSREP", "REPABS":
				if candidate {
					p := premise{kind: last, name: parts[1]}
					p.proof, ok = p.current()
					if !ok {
						candidate = false
					} else {
						o.reads = append(o.reads, p)
					}
				}
			case "seal":
				if candidate && len(body) == 0 && st.steps > steps {
					if r.sequence {
						o.epoch = len(r.next.extends)
					}
					o.id = num(parts[1])
					o.result = sealed[o.id]
					o.lines, o.steps = number-first, st.steps-steps
					r.count++
					r.retain(text, &o)
				}
				candidate = false
			default:
				candidate = false
			}
		}
	}
	return number, last
}

func (st *state) startProof() {
	st.resetBlock()
	st.fresh, st.stated = map[string]frozen{}, map[string]frozen{}
	st.steps, st.live = 0, 0
	sealed = map[int]frozen{}
	lastUse, everSealed, block, dropAfter = idTable{}, idTable{}, 0, nil
}

func read(path string, st *state) (int, int, string) {
	st.startProof()
	if st.reuse != nil && st.digest != "" {
		f, err := os.Open(path)
		need(err == nil, "cannot open "+path)
		if info, err := f.Stat(); err == nil && info.Mode().IsRegular() && info.Size() <= localSnapshot {
			defer f.Close()
			if st.reuse.sequence {
				st.reuse.beginSequence()
			}
			return readObligations(f, st, info.Size(), st.digest)
		}
		f.Close()
		if st.reuse.sequence {
			st.reuse = nil
		}
	}
	var windows []int64
	var plan *[]int64
	if st.reuse != nil {
		plan = &windows
	}
	before := scan(path, plan)
	f, err := os.Open(path)
	need(err == nil, "cannot open "+path)
	defer f.Close()
	if st.reuse != nil {
		if info, err := f.Stat(); err == nil && info.Size() <= localWindow {
			return readObligations(f, st, info.Size(), before)
		}
	}
	hash := sha256.New()
	in := buffered(f)
	defer releaseBuffer(in)
	first, err := in.ReadString('\n')
	need(err == nil || err == io.EOF, "cannot read "+path)
	checkHeader(path, first)
	hash.Write([]byte(first))
	number := 1
	last := ""
	var parts []string
	position := int64(len(first))
	start := position
	for {
		if len(windows) > 0 && position == start {
			n := windows[0] - start
			start, windows = windows[0], windows[1:]
			if n > 0 && n <= localWindow {
				var chunk strings.Builder
				chunk.Grow(int(n))
				buffer := proofBuffers.Get().(*[64 << 10]byte)
				got, err := io.CopyBuffer(io.MultiWriter(&chunk, hash), io.LimitReader(in, n), buffer[:])
				proofBuffers.Put(buffer)
				need(err == nil && got == n, path+": truncated proof window")
				st.reuse.windowed = true
				number, last = checkBlocks(path, st, chunk.String(), number, last)
				position += n
				continue
			}
		}
		raw, err := readLine(in, nil)
		position += int64(len(raw))
		if len(raw) == 0 && err != nil {
			break
		}
		hash.Write(raw)
		number++
		text, whole := strings.CutSuffix(string(raw), "\n")
		parts = words(path, number, text, last, whole, parts)
		line(path, number, parts[0], parts[1:], st)
		last = parts[0]
		if err != nil {
			break
		}
	}
	digest := fmt.Sprintf("%x", hash.Sum(nil))
	need(digest == before, path+": the file changed while it was read")
	return finishRead(path, st, number, last, digest)
}

func finishRead(path string, st *state, number int, last, digest string) (int, int, string) {
	if last != "end" {
		panic(Bad{fmt.Sprintf("%s: line %d: the file has no last line `end` (it was cut short)", path, number)})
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

func editApp(t int, name string, n int) []int {
	head, args := stripApp(t)
	need(items[head].kind == 'c' && items[head].name == name && len(args) == n, "expected "+name+" in the function statement")
	return args
}

func editBound(t, index int) {
	need(items[t].kind == 'b' && items[t].a == index, "wrong bound variable in the function statement")
}

func editAll(t int) (int, int) {
	count := 0
	for {
		head, args := stripApp(t)
		if items[head].kind != 'c' || items[head].name != "!" {
			return t, count
		}
		need(len(args) == 1 && items[args[0]].kind == 'l', "expected a universally quantified statement")
		t = items[args[0]].b
		count++
	}
}

func editInstalled(base string, installed frozen) {
	t, n := editAll(thaw(installed)[0])
	need(n == 2, "expected an installation theorem")
	implication := editApp(t, "==>", 2)
	premise := editApp(implication[0], "/\\", 2)
	editBound(editApp(premise[0], "aligned", 1)[0], 0)
	loaded := editApp(premise[1], "loaded", 3)
	editApp(loaded[0], base+"_machine", 0)
	editBound(loaded[1], 1)
	editBound(loaded[2], 0)
	conclusion := editApp(implication[1], "installed", 3)
	editApp(conclusion[0], base+"_code", 0)
	editBound(editApp(conclusion[1], "fetch", 1)[0], 1)
	editBound(conclusion[2], 0)
}

func editStack(t int) uint64 {
	var bytes uint64
	for items[t].kind != 'b' {
		args := editApp(t, "+", 2)
		n, ok := numeral(args[1])
		need(ok && n.IsUint64() && n.Uint64() <= ^uint64(0)-bytes, "invalid stack bound")
		bytes += n.Uint64()
		t = args[0]
	}
	editBound(t, 0)
	return bytes
}

func editCallees(base string, writes, specs int, recursive bool) []string {
	var result []string
	names := func(w, z int) {
		need(items[w].kind == 'c', "expected the writes of a callee")
		if items[w].name == "none_writes" {
			editApp(z, "none_spec", 0)
			return
		}
		prefix, ok := strings.CutSuffix(items[w].name, "_writes")
		need(ok && strings.HasPrefix(prefix, "pel_"), "expected callee writes")
		head, args := stripApp(z)
		need(items[head].kind == 'c', "expected a callee contract")
		if items[head].name == prefix+"_specd" {
			need(recursive && len(args) == 1, "unexpected recursive callee")
			editBound(args[0], 3)
		} else {
			editApp(z, prefix+"_spec", 0)
		}
		if prefix != base {
			result = append(result, strings.TrimPrefix(prefix, "pel_"))
		}
	}
	mask := ""
	for {
		head, pair := stripApp(writes)
		if items[head].kind != 'c' || (items[head].name != "pickm" && items[head].name != "pickm8") {
			names(writes, specs)
			break
		}
		need(len(pair) == 2, "expected two write predicates")
		need(mask == "" || mask == items[head].name, "inconsistent dispatch selectors")
		mask = items[head].name
		choice := "pick"
		if items[head].name == "pickm8" {
			choice = "pick8"
		}
		other := editApp(specs, choice, 2)
		names(pair[0], other[0])
		writes, specs = pair[1], other[1]
	}
	sort.Strings(result)
	return slices.Compact(result)
}

func editEvidence(hash string, deps []*editNode) string {
	h := sha256.New()
	io.WriteString(h, "pel-edit-deps-1")
	io.WriteString(h, hash)
	for _, node := range deps {
		io.WriteString(h, node.evidence)
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

func editStatement(base string, t int, report *editReport) {
	body, n := editAll(t)
	need(n == 3 || n == 4, "unexpected controller or entry parameters")
	implication := editApp(body, "==>", 2)
	post := editApp(implication[1], "meets", 5)
	editBound(post[0], 2)
	editBound(post[1], 1)
	report.LocalStack = editStack(post[2])
	editApp(post[3], base+"_writes", 0)
	if n == 3 {
		editApp(post[4], base+"_spec", 0)
	} else {
		depth := editApp(post[4], base+"_specd", 1)[0]
		step := editApp(depth, "+", 2)
		one, ok := numeral(step[0])
		need(ok && one.Cmp(big.NewInt(1)) == 0, "wrong recursive step")
		editBound(step[1], 3)
	}
	clauses := editApp(implication[0], "/\\", 2)
	head, _ := stripApp(clauses[0])
	if items[head].kind == 'c' && items[head].name == "!" {
		tame, k := editAll(clauses[0])
		need(k == 1, "expected one address for tame")
		fetch := editApp(tame, "tame", 1)[0]
		need(items[fetch].kind == 'a', "expected an instruction fetch")
		editBound(items[fetch].a, 3)
		editBound(items[fetch].b, 0)
		clauses = editApp(clauses[1], "/\\", 2)
	}
	code := editApp(clauses[0], "installed", 3)
	editApp(code[0], base+"_code", 0)
	editBound(code[1], 2)
	editBound(code[2], 1)
	limit := clauses[1]
	head, _ = stripApp(limit)
	if items[head].kind == 'c' && items[head].name == "/\\" {
		pair := editApp(limit, "/\\", 2)
		limit = pair[0]
		calls := editApp(pair[1], "meets", 5)
		editBound(calls[0], 2)
		start := editApp(calls[1], "+", 2)
		editBound(start[0], 1)
		editApp(start[1], base+"_size", 0)
		editBound(calls[2], 0)
		report.Calls = append(report.Calls, editCallees(base, calls[3], calls[4], n == 4)...)
	}
	bound := editApp(limit, "<", 2)
	end := editApp(bound[0], "+", 2)
	editBound(end[0], 1)
	editApp(end[1], base+"_size", 0)
	editApp(bound[1], "WORD", 0)
}

type editNode struct {
	evidence  string
	hash      string
	uses      []*editNode
	exports   *delta
	steps     int
	axioms    map[string]bool
	local     *obligations
	age, cost int
}

type editGraph map[string]*editNode

func (n *editNode) weight() int {
	if n.cost != 0 {
		return n.cost
	}
	total := 512 + 8*len(n.uses)
	if d := n.exports; d != nil {
		total += 128 * (len(d.consts) + len(d.arity))
		for _, terms := range []map[string]frozen{d.defs, d.typedefs, d.named} {
			for key, value := range terms {
				total += 128 + len(key) + 48*cap(value.nodes) + 8*cap(value.ends)
				for _, item := range value.nodes {
					total += len(item.name)
				}
			}
		}
	}
	if o := n.local; o != nil {
		total += o.size + o.source + 128*(len(o.signature)+len(o.types))
	}
	n.cost = total
	return total
}

func (current editGraph) extend(previous editGraph, dir string, budget int) {
	if len(previous) == 0 {
		return
	}
	kept := make(map[*editNode]bool, len(current))
	for _, node := range current {
		kept[node] = true
		node.age = 0
	}
	var paths []string
	for path, node := range previous {
		if current[path] == nil && filepath.Dir(path) == dir && node.age < 32 {
			paths = append(paths, path)
		}
	}
	sort.Slice(paths, func(i, j int) bool {
		a, b := previous[paths[i]], previous[paths[j]]
		if a.age != b.age {
			return a.age < b.age
		}
		return paths[i] < paths[j]
	})
	slots := 128
	for len(paths) > 0 {
		waiting := paths[:0]
		for _, path := range paths {
			node := previous[path]
			if slices.ContainsFunc(node.uses, func(dep *editNode) bool { return !kept[dep] }) {
				waiting = append(waiting, path)
				continue
			}
			if cost := node.weight() + len(path); cost <= budget {
				budget -= cost
				node.age++
				kept[node] = true
				current[path] = node
				slots--
				if slots == 0 {
					return
				}
			}
		}
		if len(waiting) == len(paths) {
			for _, path := range waiting {
				stale := previous[path]
				if stale.local == nil {
					continue
				}
				candidate := &editNode{local: stale.local, age: stale.age + 1}
				if cost := candidate.weight() + len(path); cost <= budget {
					budget -= cost
					current[path] = candidate
					slots--
					if slots == 0 {
						return
					}
				}
			}
			return
		}
		paths = waiting
	}
}

type editHistory map[string][]*editNode

func (history editHistory) match(path, digest string, uses []*editNode) *editNode {
	for _, node := range history[path] {
		if node.hash == digest && node.exports != nil && slices.Equal(node.uses, uses) {
			return node
		}
	}
	return nil
}

func (history editHistory) update(previous, current editGraph, dir string, budget int) editHistory {
	type version struct {
		path string
		node *editNode
	}
	var pending []version
	kept := make(map[*editNode]bool, len(current))
	for _, node := range current {
		kept[node] = true
	}
	add := func(path string, node *editNode) {
		if !kept[node] && node.exports != nil && node.age < 32 && filepath.Dir(path) == dir {
			pending = append(pending, version{path, node})
		}
	}
	for path, node := range previous {
		if current[path] != nil {
			add(path, node)
		}
	}
	for path, nodes := range history {
		for _, node := range nodes {
			add(path, node)
		}
	}
	if len(pending) == 0 {
		return nil
	}
	sort.Slice(pending, func(i, j int) bool {
		a, b := pending[i], pending[j]
		if a.node.age != b.node.age {
			return a.node.age < b.node.age
		}
		if a.path != b.path {
			return a.path < b.path
		}
		return a.node.evidence < b.node.evidence
	})
	next := editHistory{}
	slots := 128
	for len(pending) != 0 {
		waiting := pending[:0]
		for _, item := range pending {
			node := item.node
			if slices.ContainsFunc(node.uses, func(dep *editNode) bool { return !kept[dep] }) {
				waiting = append(waiting, item)
				continue
			}
			if node.local != nil {
				node.local = nil
				node.cost = 0
			}
			if cost := node.weight() + len(item.path); cost <= budget {
				budget -= cost
				node.age++
				kept[node] = true
				next[item.path] = append(next[item.path], node)
				slots--
				if slots == 0 {
					return next
				}
			}
		}
		if len(waiting) == len(pending) {
			break
		}
		pending = waiting
	}
	return next
}

type editReport struct {
	OK             bool
	Name           string
	Proof          string
	Face           string
	Machine        string
	Calls          []string
	Evidence       string
	LocalStack     uint64
	Contract       string
	Code           string
	Bytes          int
	Files          int
	Hits           int
	Steps          int
	Replayed       int
	Obligations    int
	ObligationHits int
	SavedSteps     int
	Prechecked     int `json:",omitempty"`
	Captured       int `json:",omitempty"`
	Axioms         []string
	Error          string `json:",omitempty"`
}

func editDependencies(p string) []string {
	stem := strings.TrimSuffix(p, ".holproof")
	data, err := os.ReadFile(stem + ".uses")
	if os.IsNotExist(err) && filepath.Base(stem) == "base" {
		return nil
	}
	need(err == nil, "cannot read imports of "+p)
	var deps []string
	for _, line := range strings.Split(string(data), "\n") {
		if line == "" {
			continue
		}
		name, ok := strings.CutSuffix(line, ".lib")
		need(ok && filepath.IsAbs(name) && filepath.Clean(name) == name, "malformed dependency of "+p)
		deps = append(deps, name+".holproof")
	}
	return deps
}

type editSource struct {
	digest  string
	version os.FileInfo
}

func sameInput(a, b os.FileInfo) bool {
	return a != nil && b != nil && a.Mode().IsRegular() && b.Mode().IsRegular() &&
		os.SameFile(a, b) && a.Size() == b.Size() && a.ModTime().Equal(b.ModTime()) &&
		reflect.DeepEqual(a.Sys(), b.Sys())
}

func readInputs(order []string, start bool, pre map[string]editSource) ([]editSource, int) {
	files := make([]editSource, len(order))
	jobs := make(chan int, len(order))
	ready := 0
	for i, path := range order {
		if input, ok := pre[path]; ok {
			info, err := os.Stat(path)
			if err == nil && sameInput(input.version, info) {
				files[i] = input
				ready++
				continue
			}
		}
		jobs <- i
	}
	close(jobs)
	var group sync.WaitGroup
	for range min(len(order)-ready, runtime.GOMAXPROCS(0), 3) {
		group.Add(1)
		go func() {
			defer group.Done()
			buf := make([]byte, 128<<10)
			h := sha256.New()
			for i := range jobs {
				file, err := os.Open(order[i])
				if err != nil {
					continue
				}
				var before os.FileInfo
				if start {
					before, _ = file.Stat()
				}
				h.Reset()
				_, err = io.CopyBuffer(h, struct{ io.Reader }{file}, buf)
				if start {
					after, _ := file.Stat()
					if sameInput(before, after) {
						files[i].version = after
					}
				}
				file.Close()
				if err == nil {
					files[i].digest = fmt.Sprintf("%x", h.Sum(nil))
				}
			}
		}()
	}
	group.Wait()
	return files, ready
}

func editHashes(order []string, pre map[string]editSource) ([]string, int) {
	files, ready := readInputs(order, false, pre)
	digests := make([]string, len(order))
	for i, input := range files {
		need(input.digest != "", "cannot read "+order[i])
		digests[i] = input.digest
	}
	return digests, ready
}

type editCapture struct {
	body, name, id string
	pre            map[string]editSource
	prepared       editStage
	early          *editPreview
}

func (previous editGraph) capture(body, name, id string) *editCapture {
	need(id != "" && editTarget(body, name), "expected a function and capture identifier")
	out := &editCapture{body: body, name: name, id: id, pre: map[string]editSource{}}
	root := filepath.Dir(body)
	seen := false
	var paths []string
	for path := range previous {
		if filepath.Dir(path) != root {
			paths = append(paths, path)
		} else {
			seen = true
		}
	}
	if !seen {
		return out
	}
	sort.Strings(paths)
	inputs, _ := readInputs(paths, true, nil)
	for i, input := range inputs {
		path := paths[i]
		if input.version != nil && input.digest == previous[path].hash {
			out.pre[path] = input
		}
	}
	return out
}

func editImports(body string) (map[string][]string, []string) {
	deps := map[string][]string{}
	active := map[string]bool{}
	var order []string
	var visit func(string)
	visit = func(p string) {
		need(!active[p], "cyclic imports at "+p)
		if _, ok := deps[p]; ok {
			return
		}
		active[p] = true
		deps[p] = editDependencies(p)
		for _, d := range deps[p] {
			visit(d)
		}
		active[p] = false
		order = append(order, p)
	}
	visit(body)
	return deps, order
}

func readDelta(p string, parts []*delta, st *state) (*delta, int, int, string) {
	enter(parts)
	cur = newDelta()
	defer func() { cur = nil }()
	count, lemmas, digest := read(p, st)
	for k, v := range st.fresh {
		cur.named[k] = v
	}
	clearTerms()
	for _, name := range logicNames {
		if _, ok := defs[name]; ok {
			checkLogic()
			break
		}
	}
	return cur, count, lemmas, digest
}

func editTarget(body, name string) bool {
	return name != "" && filepath.IsAbs(body) && filepath.Clean(body) == body &&
		filepath.Base(body) == name+"_body.holproof"
}

func (t *tables) release() {
	if cap(t.typeIds) > 65536 || cap(t.termIds) > 65536 || cap(t.thms) > 65536 {
		*t = tables{}
		return
	}
	clear(t.thms[:cap(t.thms)])
	t.typeIds, t.termIds, t.thms = t.typeIds[:0], t.termIds[:0], t.thms[:0]
}

type stagedProof struct {
	node               *editNode
	count, hits, saved int
}

type editStage map[string]stagedProof

func (p stagedProof) account(report *editReport) {
	report.Obligations += p.count
	report.ObligationHits += p.hits
	report.SavedSteps += p.saved
	report.Replayed += p.node.steps - p.saved
}

type editPlan struct {
	body, name        string
	deps              map[string][]string
	order             []string
	pre               map[string]editSource
	prepared, collect editStage
	early             *editPreview
}

func planEdit(body, name string) editPlan {
	deps, order := editImports(body)
	return editPlan{body: body, name: name, deps: deps, order: order}
}

func (previous editGraph) read(plan editPlan, scratch *tables, history editHistory) (editGraph, []*delta, editReport) {
	body, name, deps, order := plan.body, plan.name, plan.deps, plan.order
	report := editReport{Name: name, Calls: []string{}}
	current := editGraph{}
	hashes, ready := editHashes(order, plan.pre)
	report.Captured = ready
	defer scratch.release()
	var parts []*delta
	for i, p := range order {
		var uses []*editNode
		for _, d := range deps[p] {
			uses = append(uses, current[d])
		}
		digest := hashes[i]
		node := previous[p]
		if node != nil && node.exports != nil && node.hash == digest && slices.Equal(node.uses, uses) {
			report.Hits++
		} else if old := history.match(p, digest, uses); old != nil {
			node = old
			report.Hits++
		} else if ready, ok := plan.prepared[p]; ok && ready.node.hash == digest && slices.Equal(ready.node.uses, uses) {
			node = ready.node
			ready.account(&report)
		} else {
			var depsOrder []string
			closure(p, deps, map[string]bool{}, &depsOrder)
			var inputs []*delta
			for _, d := range depsOrder {
				inputs = append(inputs, current[d].exports)
			}
			st := &state{axioms: map[string]bool{}, tables: *scratch}
			var local reuse
			if filepath.Dir(p) == filepath.Dir(body) {
				plan.early.bind(p, uses, &local)
				switch filepath.Base(p) {
				case name + "_operand.holproof":
					if local.early != nil {
						local.transient = true
						st.reuse = &local
						st.digest = digest
					}
				case name + "_face.holproof", name + "_shape.holproof", name + "_body.holproof", name + "_code.holproof", name + "_draft.holproof":
					if node != nil {
						local.old = node.local
					}
					st.reuse = &local
					st.digest = digest
				}
			}
			exports, steps, _, got := readDelta(p, inputs, st)
			need(got == digest, p+" changed during replay")
			*scratch = st.tables
			node = &editNode{evidence: editEvidence(digest, uses), hash: digest, uses: uses, exports: exports, steps: steps, axioms: st.axioms, local: local.next}
			fresh := stagedProof{node, local.count, local.hits, local.saved}
			fresh.account(&report)
			report.Prechecked += local.prechecked
			if plan.collect != nil {
				plan.collect[p] = fresh
			}
		}
		current[p] = node
		parts = append(parts, node.exports)
		report.Steps += node.steps
	}
	return current, parts, report
}

func (previous editGraph) check(body, name string, capture *editCapture, scratch *tables, history editHistory) (editGraph, editReport) {
	need(editTarget(body, name), "expected the path to a function body")
	plan := planEdit(body, name)
	if capture != nil {
		plan.pre, plan.prepared, plan.early = capture.pre, capture.prepared, capture.early
	}
	current, parts, report := previous.read(plan, scratch, history)
	root := current[body]
	report.Proof = root.hash
	report.Evidence = root.evidence
	report.Files = len(current)
	enter(parts)
	clearTerms()
	checkLogic()
	base := "pel_" + name
	theorem, ok := root.exports.named[base+"_contract"]
	need(ok, "function proof does not export "+base+"_contract")
	face := current[filepath.Join(filepath.Dir(body), name+"_face.holproof")]
	need(face != nil, "missing interface dependency")
	report.Face = face.hash
	for _, suffix := range []string{"_writes", "_spec"} {
		_, present := face.exports.defs[base+suffix]
		need(present, "missing interface definition "+base+suffix)
	}
	codePath := filepath.Join(filepath.Dir(body), name+"_code.holproof")
	code := current[codePath]
	if code == nil {
		code = current[filepath.Join(filepath.Dir(body), name+"_draft.holproof")]
	}
	need(code != nil, "missing code dependency")
	report.Machine = code.hash
	installed, ok := code.exports.named[base+"_installed"]
	need(ok, "missing installation theorem")
	editInstalled(base, installed)
	_, ok = code.exports.defs[base+"_machine"]
	need(ok, "missing function bytes")
	image := byteList(base + "_machine")
	need(len(image) != 0 && len(image)%4 == 0, "invalid ARM64 image size")
	report.Code = fmt.Sprintf("%x", sha256.Sum256(image))
	report.Bytes = len(image)
	size, ok := code.exports.defs[base+"_size"]
	need(ok, "missing function size")
	value, ok := numeral(thaw(size)[0])
	need(ok && value.Cmp(big.NewInt(int64(len(image)))) == 0, "mismatched function size")
	contract := thaw(theorem)[0]
	editStatement(base, contract, &report)
	report.Contract = show(contract, nil)
	axioms := map[string]bool{}
	for _, node := range current {
		for a := range node.axioms {
			axioms[a] = true
		}
	}
	for a := range axioms {
		report.Axioms = append(report.Axioms, a)
	}
	sort.Strings(report.Axioms)
	report.OK = true
	return current, report
}

type editSession struct {
	scratch tables
	graph   editGraph
	history editHistory
	pending *editCapture
}

func (session *editSession) request(raw []byte) (report any) {
	pending := session.pending
	session.pending = nil
	defer func() {
		if e := recover(); e != nil {
			reason := fmt.Sprint(e)
			if b, ok := e.(Bad); ok {
				reason = b.why
			}
			report = editReport{Error: reason}
		}
	}()
	var fields []string
	need(json.Unmarshal(raw, &fields) == nil, "expected [path,function]")
	var capture *editCapture
	switch {
	case len(fields) == 2:
	case len(fields) == 4 && fields[0] == "capture":
		session.pending = session.graph.capture(fields[1], fields[2], fields[3])
		return "captured"
	case len(fields) == 3 && fields[0] == "stage":
		need(pending != nil && pending.prepared == nil && fields[1] == pending.id &&
			(fields[2] == "code" || fields[2] == "draft"), "wrong or expired code request")
		code := filepath.Join(filepath.Dir(pending.body), pending.name+"_"+fields[2]+".holproof")
		pending.prepared = editStage{}
		plan := planEdit(code, pending.name)
		plan.pre, plan.collect = pending.pre, pending.prepared
		session.graph.read(plan, &session.scratch, session.history)
		session.pending = pending
		return "staged"
	case len(fields) == 4 && fields[0] == "finish":
		need(pending != nil && fields[1] == pending.body && fields[2] == pending.name &&
			fields[3] == pending.id, "wrong or expired input capture")
		capture = pending
		fields = fields[1:3]
	default:
		panic(Bad{"expected [path,function]"})
	}
	graph, checked := session.graph.check(fields[0], fields[1], capture, &session.scratch, session.history)
	graph.extend(session.graph, filepath.Dir(fields[0]), 48<<20)
	session.history = session.history.update(session.graph, graph, filepath.Dir(fields[0]), 32<<20)
	session.graph = graph
	return checked
}

func (previous *editGraph) trim() bool {
	clearTerms()
	if cap(items) > 500000 {
		items, termType, termLoose, termFree = nil, nil, nil, nil
	}
	lastUse, everSealed, dropAfter = idTable{}, idTable{}, nil
	sealed = nil
	reset := len(tyItems) > 65536
	if reset {
		*previous = nil
		tyItems = nil
		tyIndex = map[string]int{}
		funIndex = map[[2]int]int{}
		arity = map[string]int{"bool": 0, "ind": 0, "fun": 2}
		BOOL, IND, A, B = ta("bool"), ta("ind"), tv("'a"), tv("'b")
	}
	enter(nil)
	return reset
}

func (session *editSession) trim() {
	if session.graph.trim() {
		session.history = nil
		if session.pending != nil {
			clear(session.pending.prepared)
			session.pending.early = nil
		}
	}
}

type editPreview struct {
	path    string
	uses    []*editNode
	local   *obligations
	headers []string
}

func (preview *editPreview) bind(path string, uses []*editNode, r *reuse) {
	if preview != nil && preview.path == path && preview.local != nil && slices.Equal(preview.uses, uses) {
		r.early = &reuse{old: preview.local, headers: preview.headers}
	}
}

func previewBlock(path string, st *state, raw string) {
	for {
		pos := strings.Index(raw, "\nbegin\n") + 1
		if pos == 0 {
			break
		}
		need(strings.HasPrefix(raw, "begin\n") && strings.Contains(raw[:pos], "\ndefine "), "unexpected preview prelude")
		_, kind := checkBlocks(path, st, raw[:pos], 0, "")
		need(kind == "define", "expected a definition")
		raw = raw[pos:]
	}
	need(strings.HasPrefix(raw, "begin\n"), "expected a sealed block")
	pos := strings.LastIndex(raw, "\nseal ")
	need(pos > 0 && strings.HasSuffix(raw, "\n"), "unfinished preview block")
	fields := strings.Fields(raw[pos:])
	need(len(fields) == 3 && fields[0] == "seal", "invalid preview block")
	id := num(fields[1])
	need(id == int(block)-len(st.reuse.headers)+1, "unexpected seal number")
	lastUse.set(id, 1<<31-1)
	_, last := checkBlocks(path, st, raw, 0, "")
	need(last == "seal" && len(sealed[id].ends) > 0, "missing preview result")
}

func streamBlocks(path string, file io.Reader, st *state, stop <-chan struct{}, tick <-chan time.Time, timeout <-chan time.Time) {
	tail := make([]byte, 0, 64<<10)
	buffer := proofBuffers.Get().(*[64 << 10]byte)
	defer proofBuffers.Put(buffer)
	search, total, retained := 0, 0, 0
	for total < localSnapshot && block < 4096 && retained < 16<<20 {
		select {
		case <-stop:
			return
		case <-timeout:
			return
		default:
		}
		if i := bytes.Index(tail[search:], []byte("\nseal ")); i >= 0 {
			search += i
			if j := bytes.IndexByte(tail[search+1:], '\n'); j >= 0 {
				end := search + j + 2
				previewBlock(path, st, string(tail[:end]))
				f := sealed[int(block)-len(st.reuse.headers)]
				retained += 8*cap(f.ends) + 48*cap(f.nodes)
				tail, search = tail[end:], 0
				continue
			}
			need(len(tail)-search < 64, "invalid preview seal")
		} else {
			if bytes.Contains(tail[search:], []byte("\nlemma ")) || bytes.Contains(tail[search:], []byte("\ntheorem ")) {
				return
			}
			search = max(0, len(tail)-8)
		}
		if len(tail) > 6<<20 {
			return
		}
		n, err := file.Read(buffer[:min(len(buffer), localSnapshot-total)])
		if n > 0 {
			tail = append(tail, buffer[:n]...)
			total += n
			continue
		}
		if err != io.EOF {
			return
		}
		select {
		case <-stop:
			return
		case <-timeout:
			return
		case <-tick:
		}
	}
}

func (session *editSession) preview(stop <-chan struct{}) {
	defer func() {
		_ = recover()
		cur = nil
		session.scratch.release()
		session.trim()
	}()
	p := session.pending
	operand := filepath.Join(filepath.Dir(p.body), p.name+"_operand.holproof")
	ticker := time.NewTicker(3 * time.Millisecond)
	defer ticker.Stop()
	timeout := time.NewTimer(8 * time.Second)
	defer timeout.Stop()
	for {
		select {
		case <-stop:
			return
		case <-timeout.C:
			return
		case <-ticker.C:
		}
		unit := operand
		info, err := os.Lstat(unit + ".part")
		if os.IsNotExist(err) {
			unit = p.body
			info, err = os.Lstat(unit + ".part")
			if os.IsNotExist(err) {
				continue
			}
		}
		path := unit + ".part"
		if err != nil || !info.Mode().IsRegular() || info.Size() > localSnapshot {
			return
		}
		file, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return
		}
		defer file.Close()
		after, err := file.Stat()
		if err != nil || !os.SameFile(info, after) || !after.Mode().IsRegular() {
			return
		}
		if unit == p.body && slices.Contains(editDependencies(unit), operand) {
			return
		}
		plan := planEdit(unit, p.name)
		plan.pre, plan.prepared, plan.collect = p.pre, p.prepared, maps.Clone(p.prepared)
		plan.order = plan.order[:len(plan.order)-1]
		graph, parts, _ := session.graph.read(plan, &session.scratch, session.history)
		p.prepared = plan.collect
		early := &editPreview{path: unit}
		for _, d := range plan.deps[unit] {
			early.uses = append(early.uses, graph[d])
		}
		enter(parts)
		local := &reuse{windowed: true, previewing: true}
		if old := session.graph[unit]; old != nil {
			local.old = old.local
		}
		st := &state{tables: session.scratch, reuse: local, axioms: map[string]bool{}}
		st.startProof()
		cur = newDelta()
		streamBlocks(path, file, st, stop, ticker.C, timeout.C)
		session.scratch = st.tables
		early.local, early.headers = local.next, local.headers
		p.early = early
		return
	}
}

func (session *editSession) startPreview() func() {
	stop, done := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(done)
		session.preview(stop)
	}()
	return func() {
		close(stop)
		<-done
	}
}

func editService() {
	debug.SetMemoryLimit(768 << 20)
	in := bufio.NewScanner(os.Stdin)
	out := json.NewEncoder(os.Stdout)
	var session editSession
	stream := os.Getenv("PEL_EDIT_STREAM") == "1"
	var stop func()
	for in.Scan() {
		if stop != nil {
			stop()
			stop = nil
		}
		need(out.Encode(session.request(in.Bytes())) == nil, "cannot write edit response")
		session.trim()
		if stream && session.pending != nil && session.pending.prepared != nil {
			stop = session.startPreview()
		}
	}
	if stop != nil {
		stop()
	}
	need(in.Err() == nil, "cannot read edit request")
}

type imageBinding struct {
	name, path string
	index      int
}

func imageBindings(options []string, deps map[string][]string) map[string][]imageBinding {
	need(len(options)%4 == 0, "expected --image PROOF CONSTANT FILE")
	bindings := map[string][]imageBinding{}
	seen := map[[2]string]bool{}
	for i := 0; i < len(options); i += 4 {
		need(options[i] == "--image", "expected --image PROOF CONSTANT FILE")
		proof, name, path := options[i+1], options[i+2], options[i+3]
		_, ok := deps[proof]
		need(ok, "the image proof is not listed")
		key := [2]string{proof, name}
		need(!seen[key], "duplicate image binding")
		seen[key] = true
		bindings[proof] = append(bindings[proof], imageBinding{name, path, i / 4})
	}
	return bindings
}

func graph(list string, options []string) {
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
	images := imageBindings(options, deps)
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
			start := time.Now()
			st := &state{axioms: axioms, tables: scratch}
			exports, count, lemmas, digest := readDelta(p, parts, st)
			scratch = st.tables
			for _, image := range images[p] {
				name, path := image.name, image.path
				_, local := exports.defs[name]
				need(local, name+" is not defined in "+p)
				expected, err := os.ReadFile(path)
				need(err == nil, "cannot read "+path)
				actual := byteList(name)
				need(bytes.Equal(expected, actual), name+" differs from "+path)
				suffix := ""
				if len(options) > 4 {
					suffix = fmt.Sprintf(" binding %d", image.index)
				}
				fmt.Fprintf(out, "image %s %d %x%s\n", name, len(actual), sha256.Sum256(actual), suffix)
				clearTerms()
			}
			steps += count
			info, err := os.Stat(p)
			need(err == nil, "cannot read "+p)
			size += info.Size()
			var names []string
			for k := range st.fresh {
				names = append(names, k)
			}
			shown := make([]string, len(st.proved))
			for i, q := range st.proved {
				shown[i] = show(thaw(q.concl)[0], nil)
				names = append(names, q.label)
			}
			sort.Strings(names)
			fmt.Fprintf(out, "file %s: %d steps, %d lemmas, %d theorems, %d bytes, %d sealed kept at most, %.1f s, sha256 %s\n", p, count, lemmas, len(st.proved), info.Size(), st.live, time.Since(start).Seconds(), digest)
			fmt.Fprintf(out, "names %s:%s\n", p, " "+strings.Join(names, " "))
			for i, q := range st.proved {
				fmt.Fprintf(out, "theorem %s %s: %s\n", p, q.label, shown[i])
			}
			out.Flush()
			done[p] = exports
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
		case "--edit":
			editService()
			return
		case "--help", "-h":
			fmt.Println("pel-check PROOF.holproof ... [CONSTANT OUT] ...\npel-check --graph LIST [--image PROOF CONSTANT FILE] ...\npel-check --edit")
			return
		case "--version", "-V":
			fmt.Println("pel-check " + toolVersion + "  " + proofFormat)
			return
		}
	}
	if deliveryCommand != nil {
		deliveryCommand(args)
		return
	}
	if len(args) >= 2 && args[0] == "--graph" {
		graph(args[1], args[2:])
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

func builtinType(name string, number int) (int, bool) {
	switch name {
	case "0":
		return number, true
	case "SUC", "BIT0", "BIT1":
		return fun(number, number), true
	case "+", "*", "DIFF", "DIV", "MOD":
		return fun(number, number, number), true
	case "<", "<=":
		return fun(number, number, BOOL), true
	case "T", "F":
		return BOOL, false
	case "/\\", "\\/":
		return fun(BOOL, BOOL, BOOL), false
	case "~":
		return fun(BOOL, BOOL), false
	case "COND":
		return fun(BOOL, A, A, A), false
	}
	panic(Bad{"COMPUTE: " + name + " is not built in"})
}

var builtinNames = []string{"0", "SUC", "BIT0", "BIT1", "+", "*", "DIFF", "DIV", "MOD", "<", "<=", "T", "F", "/\\", "\\/", "~", "COND"}

func checkBuiltinTypes() {
	_, known := arity["num"]
	number := IND
	if known {
		number = ta("num")
	}
	for _, name := range builtinNames {
		general, has := consts[name]
		if !has {
			continue
		}
		ty, numeric := builtinType(name, number)
		same := typeMatch(general, ty, map[string]int{}) && typeMatch(ty, general, map[string]int{})
		need(same && (known || !numeric), "COMPUTE: "+name+" has another type than its laws")
	}
}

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
		case "=":
			ty = fun(first, first, BOOL)
		case "<=>", "==>":
			ty = fun(BOOL, BOOL, BOOL)
		default:
			if slices.Contains(builtinNames, tok) {
				ty, _ = builtinType(tok, NUM)
				break
			}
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

func (st *state) compute(args []string) thm {
	checkBuiltinTypes()
	t := closed(st.termIds[num(args[0])])
	key := args[1:]
	code := st.program
	if code == nil || !slices.Equal(key, st.parameters) {
		code = compileEquations(key, st.thms, st.termIds)
		st.program, st.parameters = code, slices.Clone(key)
	}
	code.check(t, nil)
	code.fuel, code.cells = 40000000, 4000000
	v := code.eval(t, map[int]cval{}, 0)
	return equation(nil, t, code.term(v))
}

func compileEquations(args []string, thms []thm, termIds []int) *computeCode {
	at := 0
	next := func() int {
		need(at < len(args), "COMPUTE: too few arguments")
		at++
		return num(args[at-1])
	}
	code := &computeCode{funs: map[string][3]int{}, pars: map[string][]int{}, ctors: map[string]int{}, num: -1}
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
		id, ok := characteristicTerms[th.conclusion()]
		need(ok, "COMPUTE: not a characteristic theorem")
		code.have[id] = true
	}
	ne := next()
	var bodies [][2]int
	var parsList [][]int
	for i := 0; i < ne; i++ {
		th := thms[next()]
		need(len(th.hyps) == 0, "COMPUTE: a code equation has hypotheses")
		l, r := th.sides()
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
	return code
}
