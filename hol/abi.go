package main

import (
	"fmt"
	"slices"
	"strings"
)

type functionParameters []string

func (params *functionParameters) types() functionParameters {
	if params == nil {
		return functionParameters{"&[u8]", "&mut [u8]"}
	}
	return *params
}

func (params *functionParameters) approval(result string) string {
	if result == "" {
		result = "usize"
	}
	return "ARM64 function (" + strings.Join(params.types(), ", ") + ") -> " + result
}

func (params *functionParameters) outputs() int {
	regs, outputs := 0, 0
	for _, ty := range params.types() {
		switch ty {
		case "usize", "i32":
			regs++
		case "&mut [u8]", "&mut [u64]":
			outputs++
			regs += 2
		case "&[u8]", "&[u64]":
			regs += 2
		default:
			need(false, "unsupported function parameter")
		}
	}
	need(regs <= 8 && outputs <= 4, "unsupported function register layout")
	return outputs
}

func abiArgs(t int, name string, arity int) []int {
	h, args := stripApp(t)
	need(items[h].kind == 'c' && items[h].name == name && (arity < 0 || len(args) == arity), "expected "+name+" in program_machine_code")
	return args
}

func abiBinder(t int, name string) int {
	binder := items[abiArgs(t, name, 1)[0]]
	need(binder.kind == 'l', "expected binder in program_machine_code")
	return binder.b
}

func abiHead(t int, name string) bool {
	h, _ := stripApp(t)
	return items[h].kind == 'c' && items[h].name == name
}

func provedParameters(stack uint64, pair bool) (*functionParameters, resultWidth) {
	th := thaw(theorem("program_machine_code"))[0]
	body := th
	for range 9 {
		body = abiBinder(body, "!")
	}
	claim := abiArgs(body, "==>", 2)
	req := claim[0]
	for abiHead(req, "/\\") {
		req = abiArgs(req, "/\\", 2)[1]
	}
	args := abiArgs(req, "pel_main_requires", -1)
	need(len(args) <= 8, "too many register parameters")
	params := make(functionParameters, len(args))
	byLength := map[uint64]int{}
	reg := uint64(0)
	for i, arg := range args {
		if termType[arg] == ta("num") {
			params[i] = "usize"
			reg++
			continue
		}
		sq := abiArgs(arg, "sq_of", 2)
		params[i] = "&[u8]"
		if items[sq[1]].kind == 'l' {
			params[i] = "&[u64]"
		}
		byLength[reg+1] = i
		reg += 2
	}
	post := claim[1]
	for range 6 {
		post = abiBinder(post, "?")
	}
	post = abiArgs(abiArgs(post, "/\\", 2)[1], "/\\", 2)[0]
	n := 0
	for abiHead(post, "?") {
		post = abiBinder(post, "?")
		n++
		need(n <= 4, "too many output slices")
	}
	for range n {
		pair := abiArgs(post, "/\\", 2)
		_, length := destEq(abiArgs(pair[0], "/\\", 2)[0])
		need(items[length].kind == 'a', "expected output length register")
		reg := natural(items[length].b)
		i, ok := byLength[reg]
		need(ok, "expected a distinct output slice register")
		delete(byLength, reg)
		params[i] = "&mut " + params[i][1:]
		post = pair[1]
	}
	var width resultWidth
	if abiHead(post, "/\\") {
		rhs := abiArgs(abiArgs(post, "/\\", 2)[1], "<", 2)[1]
		width = 64
		if pair && rhs != abiTerm("WORD") {
			switch rhs {
			case abiNumber(256):
				width = 8
			case abiNumber(65536):
				width = 16
			case abiNumber(4294967296):
				width = 32
			default:
				need(false, "invalid Result value bound")
			}
		}
	}
	need(params.outputs() == n && functionResult(params, stack, false, nil, -1, width, 0) == th,
		"function ABI differs from program_machine_code")
	compared["program_machine_code"] = true
	if slices.Equal(params, (*functionParameters)(nil).types()) {
		return nil, width
	}
	return &params, width
}

func signedParameters(params *functionParameters) (*functionParameters, string) {
	claim := thaw(theorem("program_i32"))[0]
	types := slices.Clone(params.types())
	outputs := params.outputs()
	body := claim
	for range len(types) + outputs + 1 {
		body = abiBinder(body, "!")
	}
	pair := abiArgs(body, "/\\", 2)
	_, normalized := destEq(pair[0])
	args := abiArgs(normalized, "pel_main_requires", len(types))
	num, seq := ta("num"), ta("seq")
	width := abiNumber(1 << 32)
	inputs := make([]int, len(types))
	low := make([]int, len(types))
	anySigned := false
	for i, ty := range types {
		t := seq
		if ty == "usize" {
			t = num
		}
		inputs[i] = mkVar(fmt.Sprintf("a%d", i), t)
		low[i] = inputs[i]
		if abiHead(args[i], "MOD") {
			need(ty == "usize", "expected a scalar argument for i32")
			low[i] = abiTerm("MOD", inputs[i], width)
			types[i] = "i32"
			anySigned = true
		}
	}
	var tail []int
	for i := range outputs {
		tail = append(tail, mkVar(fmt.Sprintf("b%d", i), seq))
	}
	v := mkVar("v", num)
	tail = append(tail, v)
	all := slices.Concat(inputs, tail)
	pre := abiTerm("pel_main_requires", inputs...)
	post := abiTerm("pel_main_ensures", all...)
	properties := []int{
		mkEq(pre, abiTerm("pel_main_requires", low...)),
		mkEq(post, abiTerm("pel_main_ensures", slices.Concat(low, tail)...)),
	}
	result := ""
	if abiHead(pair[1], "/\\") {
		result = "i32"
		properties = append(properties, op("==>", post, op("<", v, width)))
	}
	need((anySigned || result != "") && abiBind("!", all, abiAll(properties...)) == claim,
		"expected i32 argument normalization and canonical result proof")
	if anySigned {
		params = &types
	}
	return params, result
}

func abiTerm(name string, args ...int) int {
	ty, ok := consts[name]
	need(ok, "missing function model constant "+name)
	return apply(mkConst(name, ty), args...)
}

func abiNumber(n uint64) int {
	if n == 0 {
		return abiTerm("0")
	}
	return abiTerm([]string{"BIT0", "BIT1"}[n&1], abiNumber(n>>1))
}

func abiAll(clauses ...int) int {
	term := clauses[len(clauses)-1]
	for i := len(clauses) - 2; i >= 0; i-- {
		term = op("/\\", clauses[i], term)
	}
	return term
}

func abiBind(kind string, variables []int, body int) int {
	for i := len(variables) - 1; i >= 0; i-- {
		body = op(kind, abstract(variables[i], body))
	}
	return body
}

type sliceRegion struct {
	ptr, length, span int
	wide              bool
}

func (s sliceRegion) contains(x int) int {
	return abiAll(op("<=", s.ptr, x), op("<", x, abiTerm("+", s.ptr, s.span)))
}

func (s sliceRegion) read(h, i int) int {
	if s.wide {
		return abiTerm("load", abiNumber(8), h, abiTerm("+", s.ptr, abiTerm("*", abiNumber(8), i)))
	}
	return app(h, abiTerm("+", s.ptr, i))
}

func entryClaim(params functionParameters, stack uint64, record bool) int {
	return permissionClaim(params, stack, record, nil, -1)
}

func permissionClaim(params functionParameters, stack uint64, record bool, records []bufferRecord, window int) int {
	return functionResult(params, stack, record, records, window, 0, 0)
}

func functionResult(params functionParameters, stack uint64, record bool, records []bufferRecord, window int, width resultWidth, stackWords uint64) int {
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, w, nf, vf := mkVar("z", BOOL), mkVar("w", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	k, h1 := mkVar("k", mem), mkVar("h1", mem)
	z1, w1, nf1, vf1 := mkVar("z1", BOOL), mkVar("w1", BOOL), mkVar("nf1", BOOL), mkVar("vf1", BOOL)
	i, j, x := mkVar("i", num), mkVar("j", num), mkVar("x", num)
	state, base := r, "program"
	if record {
		state = abiTerm("buffer_regs", r, h)
		base = "buffer"
	} else if stackWords > 0 {
		base = "stackgate"
	}
	reg := func(index uint64) int { return app(state, abiNumber(index)) }
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	end, word, frame := plus(p, abiTerm(base+"_size")), abiTerm("WORD"), abiNumber(stack)
	outside := func(address int) int {
		return op("~", abiAll(op("<=", reg(31), plus(address, frame)), op("<", address, reg(31))))
	}
	pre := []int{abiTerm("loaded", abiTerm(base+"_machine"), h, p), abiTerm("aligned", p), op("<", end, word),
		abiTerm("untouched", W, p, end), abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame)}
	accessMode := R
	if window >= 0 {
		a := mkVar("a", num)
		pre = append(pre, forall(a, op("==>", apply(window, state, h, a), app(R, a))))
		accessMode = abiTerm("cup", R, W)
	}
	var inputs []int
	var shared, owned []sliceRegion
	next := uint64(0)
	for _, ty := range params {
		if ty == "usize" || ty == "i32" {
			inputs = append(inputs, reg(next))
			next++
			continue
		}
		if stackWords > 0 {
			end := plus(reg(31), abiTerm("*", abiNumber(8), abiNumber(stackWords)))
			read := abiAll(op("<=", reg(31), x), op("<", x, end))
			pre = append(pre, op("<", end, word), forall(x, op("==>", read, app(R, x))))
			inputs = append(inputs, abiTerm("stackgate_args", r, h))
			continue
		}
		length := reg(next + 1)
		s := sliceRegion{reg(next), length, length, strings.HasSuffix(ty, "[u64]")}
		limit := uint64(1) << 63
		v := abiTerm("view", state, h, abiNumber(next))
		index, guard, addr := i, op("<", i, length), plus(s.ptr, i)
		if s.wide {
			s.span = abiTerm("*", abiNumber(8), length)
			limit >>= 3
			v = abstract(i, s.read(h, i))
			index, guard, addr = x, s.contains(x), x
		}
		inputs = append(inputs, abiTerm("sq_of", length, v))
		access := []int{app(accessMode, addr)}
		if strings.HasPrefix(ty, "&mut ") {
			owned = append(owned, s)
			access = append(access, app(W, addr))
		} else {
			shared = append(shared, s)
		}
		access = append(access, outside(addr))
		pre = append(pre, op("<", plus(s.ptr, s.span), word), op("<", length, abiNumber(limit)),
			forall(index, op("==>", guard, abiAll(access...))))
		next += 2
	}
	var outputs, written []int
	unchanged := []int{outside(x)}
	for a, s := range owned {
		for _, other := range slices.Concat(shared, owned[a+1:]) {
			different := op("~", mkEq(plus(s.ptr, i), plus(other.ptr, j)))
			pre = append(pre, forall(i, forall(j, op("==>", op("<", i, s.span), op("==>", op("<", j, other.span), different)))))
		}
		u := mkVar(fmt.Sprintf("u%d", a), ta("seq"))
		outputs = append(outputs, u)
		elems := forall(i, op("==>", op("<", i, s.length), mkEq(s.read(h1, i), abiTerm("sq_at", u, i))))
		written = append(written, abiAll(mkEq(abiTerm("sq_len", u), s.length), elems))
		unchanged = append(unchanged, op("~", s.contains(x)))
	}
	pre = append(pre, abiTerm("pel_main_requires", inputs...))
	if record && window >= 0 {
		pre = append(pre, descriptorReads(params, records, R, r)...)
	}
	args := append(slices.Concat(inputs, outputs), app(k, abiNumber(0)))
	ensures := abiTerm("pel_main_ensures", args...)
	if width != 0 {
		ensures = abiAll(ensures, op("<", app(k, abiNumber(0)), width.limit()))
	}
	written = append(written, ensures)
	start := abiTerm("Mach", r, z, w, p, h, nf, vf)
	finish := abiTerm("Mach", k, z1, w1, app(r, abiNumber(30)), h1, nf1, vf1)
	preserved := forall(x, op("==>", abiAll(unchanged...), mkEq(app(h1, x), app(h, x))))
	post := abiAll(abiTerm("runs", R, W, start, finish), abiBind("?", outputs, abiAll(written...)), abiTerm("abi", k, r), preserved)
	result := abiBind("?", []int{k, z1, w1, h1, nf1, vf1}, post)
	return abiBind("!", []int{R, W, h, p, r, z, w, nf, vf}, op("==>", abiAll(pre...), result))
}

const pairResult = "Result<usize, usize> (payload, tag)"
const pairSlot = "pel__outcome_payload"

type resultWidth uint8

func (width resultWidth) limit() int {
	if width == 64 {
		return abiTerm("WORD")
	}
	need(width == 8 || width == 16 || width == 32, "invalid Result width")
	return abiNumber(1 << width)
}

func (width resultWidth) signature() string {
	if width == 0 {
		return pairResult
	}
	return fmt.Sprintf("Result<u%d, usize> (payload, tag)", width)
}

type sliceOutput struct {
	index   int
	base    uint64
	element string
	write   bool
}

func (s sliceOutput) signature() string {
	access := "&"
	if s.write {
		access = "&mut "
	}
	return fmt.Sprintf("%s[%s] (from argument %d, pointer, length)", access, s.element, s.index+1)
}

func loanSlot(output string) string {
	names := strings.Split(output, ",")
	return names[len(names)-1]
}

func sliceResult(params functionParameters, output string) *sliceOutput {
	if output == pairSlot {
		return nil
	}
	base := uint64(0)
	for index, ty := range params {
		if ty == "usize" {
			base++
			continue
		}
		if output == fmt.Sprintf("pel__loan_%d_ref", index) {
			need(ty == "&[u8]" || ty == "&[u64]", "unexpected slice source type")
			return &sliceOutput{index, base, ty[2 : len(ty)-1], false}
		}
		if loanSlot(output) == fmt.Sprintf("pel__loan_%d_mut", index) {
			names := strings.Split(output, ",")
			need((ty == "&mut [u8]" || ty == "&mut [u64]") && len(names) == 2 && word.MatchString(names[0]) && names[0] != names[1],
				"unexpected slice source type")
			return &sliceOutput{index, base, ty[6 : len(ty)-1], true}
		}
		base += 2
	}
	need(false, "invalid returned slice source")
	return nil
}

func pairSignature(ty string) bool {
	if strings.HasPrefix(ty, "&") {
		for i := 0; i < 5; i++ {
			for _, elem := range []string{"u8", "u64"} {
				for _, write := range []bool{false, true} {
					if ty == (sliceOutput{index: i, element: elem, write: write}).signature() {
						return true
					}
				}
			}
		}
		return false
	}
	switch ty {
	case pairResult, "Result<u8, usize> (payload, tag)", "Result<u16, usize> (payload, tag)", "Result<u32, usize> (payload, tag)", "Result<u64, usize> (payload, tag)":
		return true
	}
	return false
}

func resultParameters(inner *functionParameters, output string) functionParameters {
	args := inner.types()
	need(len(args) != 0 && args[len(args)-1] == "&mut [u64]", "invalid Result storage")
	public := args[:len(args)-1]
	written := 0
	for index, ty := range public {
		if strings.HasPrefix(ty, "&mut ") {
			need((ty == "&mut [u8]" || ty == "&mut [u64]") && loanSlot(output) == fmt.Sprintf("pel__loan_%d_mut", index), "invalid Result storage")
			written++
			continue
		}
		need(ty == "usize" || ty == "&[u8]" || ty == "&[u64]", "invalid Result argument")
	}
	need(inner.outputs() == 1+written, "invalid Result storage")
	return public
}

func resultEntry(params functionParameters, stack uint64, width resultWidth, source *sliceOutput) int {
	num, seq := ta("num"), ta("seq")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, w, nf, vf := mkVar("z", BOOL), mkVar("w", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	k, h1 := mkVar("k", mem), mkVar("h1", mem)
	z1, w1, nf1, vf1 := mkVar("z1", BOOL), mkVar("w1", BOOL), mkVar("nf1", BOOL), mkVar("vf1", BOOL)
	i, j, x := mkVar("i", num), mkVar("j", num), mkVar("x", num)
	v, t, u, a := mkVar("v", seq), mkVar("t", seq), mkVar("u", seq), mkVar("a", num)
	var own *sliceRegion
	var others []sliceRegion
	reg := func(index uint64) int { return app(r, abiNumber(index)) }
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	end, word, frame := plus(p, abiTerm("duo_size")), abiTerm("WORD"), abiNumber(stack)
	outside := op("~", abiAll(op("<=", reg(31), plus(x, frame)), op("<", x, reg(31))))
	inputs := []int{}
	reads := []int{}
	next := uint64(0)
	for index, ty := range params {
		if ty == "usize" {
			inputs = append(inputs, reg(next))
			next++
			continue
		}
		length := reg(next + 1)
		written := source != nil && source.write && source.index == index
		need(written == strings.HasPrefix(ty, "&mut "), "invalid Result argument")
		s := sliceRegion{reg(next), length, length, strings.HasSuffix(ty, "[u64]")}
		limit := uint64(1) << 63
		data := abiTerm("view", r, h, abiNumber(next))
		if s.wide {
			s.span = abiTerm("*", abiNumber(8), length)
			limit >>= 3
			data = abstract(i, s.read(h, i))
		}
		inputs = append(inputs, abiTerm("sq_of", length, data))
		access := abiAll(app(R, x), outside)
		if written {
			access = abiAll(app(R, x), app(W, x), outside)
			own = &s
		} else {
			others = append(others, s)
		}
		reads = append(reads, op("<", plus(s.ptr, s.span), word), op("<", length, abiNumber(limit)),
			forall(x, op("==>", s.contains(x), access)))
		next += 2
	}
	if own != nil {
		for _, o := range others {
			apart := op("~", mkEq(plus(own.ptr, i), plus(o.ptr, j)))
			reads = append(reads, abiBind("!", []int{i, j}, op("==>", op("<", i, own.span), op("==>", op("<", j, o.span), apart))))
		}
	}
	need(next <= 6, "too many Result arguments")
	count := uint64(2)
	if source != nil {
		count = 1
	}
	size := func(t int) int { return mkEq(abiTerm("sq_len", t), abiNumber(count)) }
	pre := []int{abiTerm("loaded", abiTerm("duo_machine"), h, p), abiTerm("aligned", p), op("<", end, word),
		abiTerm("untouched", W, p, end), abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame),
		forall(v, op("==>", size(v), abiTerm("pel_main_requires", append(inputs, v)...)))}
	pre = append(pre, reads...)
	first := abiTerm("sq_at", u, abiNumber(0))
	var facts, bound []int
	if own == nil {
		facts = []int{size(v), size(u), abiTerm("pel_main_ensures", append(inputs, v, u, a)...)}
		bound = []int{v, u, a}
	} else {
		final := forall(i, op("==>", op("<", i, own.length), mkEq(own.read(h1, i), abiTerm("sq_at", t, i))))
		facts = []int{size(v), size(u), mkEq(abiTerm("sq_len", t), own.length), final,
			abiTerm("pel_main_ensures", append(inputs, v, t, u, a)...)}
		bound = []int{v, t, u, a}
	}
	if width != 0 {
		facts = append(facts, op("<", a, width.limit()))
	}
	if source == nil {
		code := abiTerm("sq_at", u, abiNumber(1))
		value := apply(mkConst("COND", fun(BOOL, num, num, num)), mkEq(first, abiNumber(0)), a, code)
		facts = append(facts, op("<=", app(k, abiNumber(1)), abiNumber(1)), mkEq(app(k, abiNumber(1)), first), mkEq(app(k, abiNumber(0)), value))
	} else {
		need(width == 0, "unexpected bound on returned slice offset")
		stride := uint64(1)
		if source.element == "u64" {
			stride = 8
		}
		address := plus(reg(source.base), abiTerm("*", abiNumber(stride), a))
		facts = append(facts, op("<=", plus(a, first), reg(source.base+1)), mkEq(app(k, abiNumber(1)), first), mkEq(app(k, abiNumber(0)), address))
	}
	out := abiBind("?", bound, abiAll(facts...))
	start := abiTerm("Mach", r, z, w, p, h, nf, vf)
	finish := abiTerm("Mach", k, z1, w1, reg(30), h1, nf1, vf1)
	kept := outside
	if own != nil {
		kept = abiAll(outside, op("~", own.contains(x)))
	}
	preserved := forall(x, op("==>", kept, mkEq(app(h1, x), app(h, x))))
	post := abiAll(abiTerm("runs", R, W, start, finish), out, abiTerm("abi", k, r), preserved)
	result := abiBind("?", []int{k, z1, w1, h1, nf1, vf1}, post)
	return abiBind("!", []int{R, W, h, p, r, z, w, nf, vf}, op("==>", abiAll(pre...), result))
}

func stackArguments(count uint64) int {
	num := ta("num")
	mem := fun(num, num)
	r, h, i := mkVar("r", mem), mkVar("h", mem), mkVar("i", num)
	reg := func(index uint64) int { return app(r, abiNumber(index)) }
	cond := mkConst("COND", fun(BOOL, num, num, num))
	offset := abiTerm("*", abiNumber(8), abiTerm("DIFF", i, abiNumber(2)))
	word := abiTerm("load", abiNumber(8), h, abiTerm("+", reg(31), offset))
	right := apply(cond, mkEq(i, abiNumber(1)), reg(7), word)
	argument := apply(cond, mkEq(i, abiNumber(0)), reg(6), right)
	return lams([]int{r, h}, abiTerm("sq_of", abiNumber(count), abstract(i, argument)))
}

func stackLayout(params functionParameters) bool {
	return slices.Equal(params, functionParameters{"usize", "usize", "usize", "usize", "usize", "usize", "&[u64]"})
}

func provedStackWords(params functionParameters, frame uint64) uint64 {
	need(stackLayout(params), "stack arguments require six registers and a read-only word block")
	def := definition("stackgate_args")
	term := def
	for range 2 {
		need(items[term].kind == 'l', "invalid stack argument binding")
		term = items[term].b
	}
	count := natural(abiArgs(term, "sq_of", 2)[0])
	need(count >= 3 && count <= 256 && def == stackArguments(count), "invalid stack argument order or width")
	needSame("stackgate_machine_code", functionResult(params, frame, false, nil, -1, 0, count-2),
		"unexpected stack argument entry or frame")
	return count - 2
}

func (params *functionParameters) uniqueness(output, state string, observations ...int) []string {
	var names []string
	if output != "" {
		names = strings.Split(output, ",")
	}
	if state != "" {
		names = append(names, state)
	}
	need(len(names) == params.outputs(), "function output count differs from proved ABI")
	var inputs, owners, a, b []int
	num, seq := ta("num"), ta("seq")
	for i, ty := range params.types() {
		t := seq
		if ty == "usize" || ty == "i32" {
			t = num
		}
		input := mkVar(fmt.Sprintf("in%d", i), t)
		inputs = append(inputs, input)
		if strings.HasPrefix(ty, "&mut ") {
			owners = append(owners, input)
			a = append(a, mkVar(fmt.Sprintf("a%d", i), seq))
			b = append(b, mkVar(fmt.Sprintf("b%d", i), seq))
		}
	}
	ra, rb := mkVar("ra", num), mkVar("rb", num)
	a, b = append(a, ra), append(b, rb)
	all := slices.Concat(inputs, observations, a, b)
	pre := abiTerm("pel_main_requires", inputs...)
	left := abiTerm("pel_main_ensures", slices.Concat(inputs, a, observations)...)
	right := abiTerm("pel_main_ensures", slices.Concat(inputs, b, observations)...)
	var claims []string
	check := func(name string, conclusion int) {
		expected := abiBind("!", all, op("==>", pre, op("==>", left, op("==>", right, conclusion))))
		needSame(name, expected, "unexpected uniqueness claim for "+name)
		claims = append(claims, name)
	}
	prefix := "pel_main_unique"
	if _, ok := named["pel_main_register_unique"]; ok {
		prefix = "pel_main_register_unique"
	}
	check(prefix, mkEq(ra, rb))
	j := mkVar("j", num)
	for i, name := range names {
		need(word.MatchString(name) && (i == 0 || name != names[0]), "invalid function output name")
		same := mkEq(abiTerm("sq_at", a[i], j), abiTerm("sq_at", b[i], j))
		check(prefix+"_"+name, forall(j, op("==>", op("<", j, abiTerm("sq_len", owners[i])), same)))
	}
	return claims
}

func x86Claim(params functionParameters, calls bool) int {
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	reg := func(k uint64) int { return app(r, abiNumber(k)) }
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	i, j, u := mkVar("i", num), mkVar("j", num), mkVar("u", ta("mach"))
	word := abiTerm("WORD")
	end := plus(p, abiTerm("xprogram_size"))
	sp := plus(reg(4), abiNumber(8))
	pre := []int{abiTerm("loaded", abiTerm("xprogram_machine"), h, p), op("<", end, word), abiTerm("fine", r, h),
		op("<", sp, word), forall(j, op("==>", op("<", j, abiNumber(8)), app(R, plus(reg(4), j))))}
	transition := "xreaches"
	if calls {
		transition = "xtrail"
		pre = append(pre[:3], abiTerm("untouched", W, p, end), abiTerm("xstack", R, W, reg(4), abiTerm("xprogram_stack")))
	}
	var inputs []int
	registers := []uint64{7, 6, 2, 1, 8, 9}
	var shared, mutable []sliceRegion
	output := abiTerm("memory", u)
	frame := mkEq(output, h)
	if calls {
		frame = abiTerm("xwrites", reg(4), abiTerm("xprogram_stack"), h, output)
	}
	var written []int
	arg := func() uint64 {
		need(len(registers) > 0, "expected up to six x86-64 argument registers")
		id := registers[0]
		registers = registers[1:]
		return id
	}
	for _, ty := range params {
		id := arg()
		if ty == "usize" || ty == "i32" {
			inputs = append(inputs, reg(id))
			continue
		}
		need(ty == "&[u8]" || ty == "&[u64]" || ty == "&mut [u8]" || ty == "&mut [u64]", "unsupported x86-64 parameter")
		n := reg(arg())
		s := sliceRegion{reg(id), n, n, strings.HasSuffix(ty, "[u64]")}
		view := abiTerm("view", r, h, abiNumber(id))
		limit := uint64(1) << 63
		guard, addr := op("<", i, n), plus(s.ptr, i)
		if s.wide {
			s.span = abiTerm("*", abiNumber(8), n)
			guard, addr = s.contains(i), i
			view = abstract(i, s.read(h, i))
			limit >>= 3
		}
		inputs = append(inputs, abiTerm("sq_of", n, view))
		pre = append(pre, op("<", plus(s.ptr, s.span), word), op("<", n, abiNumber(limit)), forall(i, op("==>", guard, app(R, addr))))
		if strings.HasPrefix(ty, "&mut ") {
			need(!calls, "x86-64 calls currently require shared inputs")
			need(len(mutable) < 2, "expected at most two mutable x86-64 parameters")
			mutable = append(mutable, s)
			apart := func(start, end int) int {
				return op("~", abiAll(op("<=", start, addr), op("<", addr, end)))
			}
			access := abiAll(app(W, addr), apart(p, end), apart(reg(4), sp))
			pre = append(pre, forall(i, op("==>", guard, access)))
			current := abiTerm("view", r, output, abiNumber(id))
			if s.wide {
				current = abstract(i, s.read(output, i))
			}
			written = append(written, abiTerm("sq_of", n, current))
		} else {
			if calls {
				pre = append(pre, forall(i, op("==>", guard, op("~", app(W, addr)))))
			}
			shared = append(shared, s)
		}
	}
	if len(mutable) != 0 {
		frame = mkEq(app(output, j), app(h, j))
		for k := len(mutable) - 1; k >= 0; k-- {
			frame = op("==>", op("~", mutable[k].contains(j)), frame)
		}
		frame = forall(j, frame)
	}
	for k, out := range mutable {
		for _, other := range slices.Concat(shared, mutable[k+1:]) {
			different := op("~", mkEq(plus(out.ptr, i), plus(other.ptr, j)))
			pre = append(pre, forall(i, forall(j, op("==>", op("<", i, out.span), op("==>", op("<", j, other.span), different)))))
		}
	}
	pre = append(pre, abiTerm("pel_main_requires", inputs...))
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	result := func(n uint64) int { return abiTerm("regs", u, abiNumber(n)) }
	post := []int{abiTerm(transition, R, W, start, u), abiTerm("pel_main_ensures", append(slices.Concat(inputs, written), result(0))...),
		frame, mkEq(abiTerm("mpc", u), abiTerm("load", abiNumber(8), h, reg(4))), mkEq(result(4), sp)}
	for _, k := range []uint64{3, 5, 12, 13, 14, 15} {
		post = append(post, mkEq(result(k), reg(k)))
	}
	reached := abiBind("?", []int{u}, abiAll(post...))
	return abiBind("!", []int{R, W, h, p, r, z, c, nf, vf}, op("==>", abiAll(pre...), reached))
}

func streamContract(stack uint64) int {
	num := ta("num")
	m, lo, hi, p := mkVar("m", fun(num, num)), mkVar("lo", num), mkVar("hi", num), mkVar("p", num)
	end := abiTerm("+", p, abiTerm("program_size"))
	pre := abiAll(abiTerm("aligned", p), abiTerm("loaded", abiTerm("program_machine"), m, p),
		op("<=", lo, p), op("<=", end, hi), op("<", hi, abiTerm("WORD")))
	post := op("meets2", abiTerm("tlog"), abiTerm("sys_conv", lo, hi, m), abiNumber(stack),
		abiTerm("pel_main_writes"), abiTerm("pel_main_allowed"), abiTerm("pel_main_spec"), p)
	return abiBind("!", []int{m, lo, hi, p}, op("==>", pre, post))
}

func streamContractOpen(stack uint64) int {
	num, log := ta("num"), ta("elog")
	mem := fun(num, num)
	m, lo, hi, p, bud := mkVar("m", mem), mkVar("lo", num), mkVar("hi", num), mkVar("p", num), mkVar("bud", num)
	a, h, t, y := mkVar("a", mem), mkVar("h", mem), mkVar("t", log), mkVar("y", log)
	end := abiTerm("+", p, abiTerm("program_size"))
	pre := abiAll(abiTerm("aligned", p), abiTerm("loaded", abiTerm("program_machine"), m, p),
		op("<=", lo, p), op("<=", end, hi), op("<", hi, abiTerm("WORD")))
	exit := lams([]int{a, h, t, y}, abiAll(abiTerm("espent", bud, y), abiTerm("pel_main_allowed", a, h, t, y)))
	post := op("meets2x", abiTerm("tlog"), abiTerm("sys_conv", lo, hi, m), abiNumber(stack),
		abiTerm("pel_main_writes"), abiTerm("pel_main_allowed"), abiTerm("pel_main_spec"), exit, p)
	return abiBind("!", []int{m, lo, hi, p, bud}, op("==>", pre, post))
}

func streamEntry(stack, offset uint64) int {
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	i, u, t := mkVar("i", num), mkVar("u", ta("mach")), mkVar("t", ta("trace"))
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	end, word, frame := plus(p, abiTerm("linux_size")), abiTerm("WORD"), abiNumber(stack)
	base, size, sp := plus(p, abiNumber(offset)), abiNumber(1<<20), app(r, abiNumber(31))
	addr := plus(base, i)
	outside := op("~", abiAll(op("<=", sp, plus(addr, frame)), op("<", addr, sp)))
	access := forall(i, op("==>", op("<", i, size), abiAll(app(R, addr), app(W, addr), outside)))
	pre := abiAll(abiTerm("loaded", abiTerm("linux_machine"), h, p), abiTerm("aligned", p), op("<", end, word),
		abiTerm("untouched", W, p, end), abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame),
		op("<", plus(base, size), word), access)
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	reaches := abiTerm("treaches", R, W, start, abiTerm("Quiet"), u, t)
	initial := abstract(i, app(h, addr))
	done := abiTerm("stream_told", abiTerm("program_allowed", initial), abiTerm("program_ensures", initial), t)
	return abiBind("!", []int{R, W, h, p, r, z, c, nf, vf}, op("==>", pre, abiBind("!", []int{u, t}, op("==>", reaches, done))))
}

func programEntry(shape string, stack, offset uint64) int {
	const room = uint64(1 << 20)
	image, size := "linux", 2*room
	switch shape {
	case "once":
	case "served":
		image = "served"
	case "kept":
		image, size = "served", 3*room
	case "file":
		image, size = "file", 3*room
	default:
		need(false, "unknown program shape")
	}
	need(offset <= ^uint64(0)-size, "program buffer offset overflow")
	num, log := ta("num"), "trace"
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	i, u := mkVar("i", num), mkVar("u", ta("mach"))
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	below := func(n uint64, body int) int { return forall(i, op("==>", op("<", i, abiNumber(n)), body)) }
	end, word, frame := plus(p, abiTerm(image+"_size")), abiTerm("WORD"), abiNumber(stack)
	base, sp := plus(p, abiNumber(offset)), app(r, abiNumber(31))
	addr := plus(base, i)
	outside := op("~", abiAll(op("<=", sp, plus(addr, frame)), op("<", addr, sp)))
	given := []int{abiTerm("loaded", abiTerm(image+"_machine"), h, p), abiTerm("aligned", p), op("<", end, word),
		abiTerm("untouched", W, p, end), abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame),
		op("<", plus(base, abiNumber(size)), word), below(size, abiAll(app(R, addr), app(W, addr), outside))}
	if size == 3*room {
		given = append(given, below(room, mkEq(app(h, plus(plus(base, abiNumber(2*room)), i)), abiNumber(0))))
	}
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	reaches, first := "treaches", "Quiet"
	if shape == "file" {
		reaches, first, log = "fd_reaches", "Opened", "filetrace"
	}
	t := mkVar("t", ta(log))
	a, b, k, y := mkVar("a", num), mkVar("b", mem), mkVar("k", num), mkVar("y", mem)
	o, v := mkVar("o", mem), mkVar("v", mem)
	same := func(x, y int) int { return below(room, mkEq(app(x, i), app(y, i))) }
	var done int
	switch shape {
	case "once", "served":
		held := abiAll(same(y, v), abiTerm("program_ensures", a, b, abiNumber(room), o, v, k))
		name := map[string]string{"once": "told", "served": "kept_word"}[shape]
		done = abiTerm(name, lams([]int{a, b, k, y}, abiBind("?", []int{o, v}, held)), t)
	case "kept":
		s, e, f, g := mkVar("s", mem), mkVar("e", mem), mkVar("f", mem), mkVar("g", mem)
		held := abiAll(same(s, f), same(y, v), same(e, g),
			abiTerm("program_ensures", a, b, abiNumber(room), o, abiNumber(room), f, v, g, k))
		empty := abstract(s, below(room, mkEq(app(s, i), abiNumber(0))))
		done = abiTerm("kept_state", lams([]int{a, b, s, k, y, e}, abiBind("?", []int{o, f, v, g}, held)), empty, t)
	case "file":
		done = abiTerm("fd_obeys", base, abiTerm("pel_main_ensures"), u, t)
	}
	reached := abiTerm(reaches, R, W, start, abiTerm(first), u, t)
	return abiBind("!", []int{R, W, h, p, r, z, c, nf, vf}, op("==>", abiAll(given...), abiBind("!", []int{u, t}, op("==>", reached, done))))
}

func commandEntry(stack, offset uint64) int {
	return commandClaim(stack, offset, false)
}

func commandStatus(stack, offset uint64) int {
	return commandClaim(stack, offset, true)
}

func commandClaim(stack, offset uint64, status bool) int {
	need(offset <= ^uint64(0)-(1<<20), "command argument offset overflow")
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	argc, ptr, length := mkVar("argc", num), mkVar("ptr", mem), mkVar("len", mem)
	i, u, t := mkVar("i", num), mkVar("u", ta("mach")), mkVar("t", ta("trace"))
	plus := func(a, b int) int { return abiTerm("+", a, b) }
	end, word, frame := plus(p, abiTerm("linux_size")), abiTerm("WORD"), abiNumber(stack)
	base, args := plus(p, abiNumber(offset)), plus(p, abiNumber(offset+(1<<20)))
	size, sp := abiNumber(1<<20), app(r, abiNumber(31))
	access := func(start int) int {
		addr := plus(start, i)
		outside := op("~", abiAll(op("<=", sp, plus(addr, frame)), op("<", addr, sp)))
		return forall(i, op("==>", op("<", i, size), abiAll(app(R, addr), app(W, addr), outside)))
	}
	pre := abiAll(abiTerm("loaded", abiTerm("linux_machine"), h, p), abiTerm("aligned", p), op("<", end, word),
		abiTerm("untouched", W, p, end), abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame),
		abiTerm("entry_args", R, W, h, sp, argc, ptr, length), op("<", plus(args, size), word), access(base), access(args))
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	reaches := abiTerm("treaches", R, W, start, abiTerm("Quiet"), u, t)
	a := abiTerm("argseq", argc, h, ptr, length)
	b := abstract(i, app(h, plus(base, i)))
	post := abiTerm("program_ensures", a, b)
	var done int
	if status {
		done = abiTerm("command_status", post, t)
	} else {
		done = abiTerm("stream_told", abiTerm("program_allowed", a, b), post, t)
	}
	vars := []int{R, W, h, p, r, z, c, nf, vf, argc, ptr, length}
	return abiBind("!", vars, op("==>", pre, abiBind("!", []int{u, t}, op("==>", reaches, done))))
}

func eventObservations(post, e int) (int, []int) {
	num, seq, log := ta("num"), ta("seq"), ta("elog")
	obs := []int{mkVar("bytes", seq)}
	if termType[post] != BOOL {
		post = app(post, abiTerm("ecount", e))
		obs = append(obs, mkVar("count", num))
	}
	if termType[post] != BOOL {
		post = app(app(post, abiTerm("gwrote", e)), abiTerm("wcount", e))
		obs = append(obs, mkVar("wrote", seq), mkVar("writes", num))
	}
	if termType[post] != BOOL {
		post = app(app(post, abiTerm("sview", e)), abiTerm("scount", e))
		obs = append(obs, mkVar("calls", fun(num, seq)), mkVar("called", fun(num, num)))
	}
	if termType[post] != BOOL {
		post = app(app(post, abiTerm("zview", e)), abiTerm("zcount", e))
		obs = append(obs, mkVar("session", fun(num, fun(num, fun(num, seq)))), mkVar("sessions", fun(num, fun(num, fun(num, num)))))
	}
	if termType[post] != BOOL {
		post = app(app(post, abiTerm("Enil")), e)
		obs = append(obs, mkVar("before", log), mkVar("own", log))
	}
	return post, obs
}

func commandBindings() {
	num, seq, log := ta("num"), ta("seq"), ta("elog")
	mem := fun(num, num)
	a, b, y := mkVar("a", seq), mkVar("b", mem), mkVar("y", mem)
	e, w := mkVar("e", log), mkVar("w", seq)
	i, k := mkVar("i", num), mkVar("k", num)
	size := abiNumber(1 << 20)
	input := abiTerm("sq_of", size, b)
	permitted := abiTerm("pel_main_may", input, a, abiTerm("Enil"), e)
	need(definition("program_allowed") == lams([]int{a, b, e}, permitted), "unexpected command input relation")
	post, obs := eventObservations(abiTerm("pel_main_ensures", input, a, w, k, abiTerm("gread", e)), e)
	need(termType[post] == BOOL && (len(obs) == 1 || len(obs) == 2 || len(obs) == 4 || len(obs) == 10), "unsupported command observations")
	output := forall(i, op("==>", op("<", i, size), mkEq(app(y, i), abiTerm("sq_at", w, i))))
	bound := abiAll(mkEq(abiTerm("sq_len", w), size), output, post)
	result := abiAll(abiTerm("program_allowed", a, b, e), abiBind("?", []int{w}, bound))
	need(definition("program_ensures") == lams([]int{a, b, e, k, y}, result), "unexpected command output relation")
}

func streamBindings() []int {
	num, seq, log := ta("num"), ta("seq"), ta("elog")
	mem := fun(num, num)
	b, y := mkVar("b", mem), mkVar("y", mem)
	e, w := mkVar("e", log), mkVar("w", seq)
	i, k := mkVar("i", num), mkVar("k", num)
	size := abiNumber(1 << 20)
	input := abiTerm("sq_of", size, b)
	permitted := abiTerm("pel_main_may", input, abiTerm("Enil"), e)
	need(definition("program_allowed") == lams([]int{b, e}, permitted), "unexpected stream input relation")
	post, obs := eventObservations(abiTerm("pel_main_ensures", input, w, k, abiTerm("gread", e)), e)
	output := forall(i, op("==>", op("<", i, size), mkEq(app(y, i), abiTerm("sq_at", w, i))))
	bound := abiAll(mkEq(abiTerm("sq_len", w), size), output, post)
	result := abiAll(abiTerm("program_allowed", b, e), abiBind("?", []int{w}, bound))
	need(definition("program_ensures") == lams([]int{b, e, k, y}, result), "unexpected stream output relation")
	return obs
}

func regionEntry(stack uint64, words, scoped bool) int {
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	a, n, t := mkVar("a", num), mkVar("n", num), mkVar("t", ta("vmhistory"))
	machine := "region"
	if scoped {
		machine = "scope"
		need(stack >= 32, "scoped region needs its own stack frame")
	}
	end := abiTerm("+", p, abiTerm(machine+"_size"))
	q := mkVar("q", num)
	text := forall(q, op("==>", abiAll(op("<=", p, q), op("<", q, end)), abiAll(app(R, q), op("~", app(W, q)))))
	frame := abiNumber(stack)
	owner := abiTerm("region_owner", R, W, app(r, abiNumber(0)), app(r, abiNumber(31)), frame, h, a, n)
	pre := abiAll(abiTerm("loaded", abiTerm(machine+"_machine"), h, p), abiTerm("aligned", p),
		op("<", end, abiTerm("WORD")), text, abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame), owner)
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	effect := abiTerm("pel_main_ensures")
	if words {
		effect = abiTerm("region_words_post", effect)
	}
	post := abiTerm("region_post", R, W, frame, effect, r, h, a, n, t)
	if scoped {
		post = abiTerm("scope_post", R, W, p, abiNumber(stack-32), effect, r, h, a, n, t)
	}
	run := abiTerm("vm_ends", R, W, start, abiTerm("Mapping", a, n, t), post)
	return abiBind("!", []int{R, W, h, p, r, z, c, nf, vf, a, n, t}, op("==>", pre, run))
}

func atomicEntry(stack uint64) int {
	num := ta("num")
	mem, perm := fun(num, num), fun(num, BOOL)
	R, W := mkVar("R", perm), mkVar("W", perm)
	h, p, r := mkVar("h", mem), mkVar("p", num), mkVar("r", mem)
	z, c, nf, vf := mkVar("z", BOOL), mkVar("c", BOOL), mkVar("nf", BOOL), mkVar("vf", BOOL)
	schedule := mkVar("schedule", ta("interference"))
	end, q := abiTerm("+", p, abiTerm("atomic_size")), mkVar("q", num)
	text := forall(q, op("==>", abiAll(op("<=", p, q), op("<", q, end)), abiAll(app(R, q), op("~", app(W, q)))))
	frame, a := abiNumber(stack), app(r, abiNumber(0))
	owner := abiTerm("lse_owner", R, W, a, app(r, abiNumber(31)), frame)
	pre := abiAll(abiTerm("loaded", abiTerm("atomic_machine"), h, p), abiTerm("aligned", p),
		op("<", end, abiTerm("WORD")), text, abiTerm("fine", r, h), abiTerm("stack", R, W, r, frame),
		owner, abiTerm("lse_schedule", schedule))
	start := abiTerm("Mach", r, z, c, p, h, nf, vf)
	post := abiTerm("lse_post", frame, abiTerm("pel_main_ensures"), r, h)
	run := abiTerm("lse_runs", schedule, R, W, a, start, post)
	return abiBind("!", []int{R, W, h, p, r, z, c, nf, vf, schedule}, op("==>", pre, run))
}

type ownerRecord struct {
	Name    string `json:"name"`
	Element string `json:"element"`
	Storage int    `json:"storage"`
	Length  *int   `json:"length"`
	Result  string `json:"result"`
}

func ownerOutput(r ownerRecord) string {
	if r.Length != nil {
		return "pel__own_" + r.Name
	}
	return r.Name
}

func spareMarks(output string) []string {
	if b, ok := strings.CutPrefix(output, "pel__own_"); ok {
		return []string{"pel__new_" + b, "pel__give_" + b}
	}
	return []string{"pel__made_" + output}
}

func ownerOutputs(records []ownerRecord) []string {
	var names []string
	for _, r := range records {
		names = append(names, ownerOutput(r))
	}
	return names
}

func ownerText(r ownerRecord) string {
	length := "none"
	if r.Length != nil {
		length = fmt.Sprint(*r.Length)
	}
	return fmt.Sprintf("owner %s: %s storage %d length %s result %s; spare %s[result..]", r.Name, r.Element, r.Storage, length, r.Result, ownerOutput(r))
}

func conjuncts(text string) []string {
	for {
		rest, ok := strings.CutPrefix(text, "(\\x")
		if !ok {
			break
		}
		dot := strings.Index(rest, ". ")
		need(dot > 0 && strings.HasSuffix(rest, ")"), "unexpected contract binder")
		text = rest[dot+2 : len(rest)-1]
	}
	var out []string
	var split func(string)
	split = func(t string) {
		if strings.HasPrefix(t, "(") && strings.HasSuffix(t, ")") {
			depth := 0
			for i := 1; i < len(t)-1; i++ {
				switch t[i] {
				case '(':
					depth++
				case ')':
					depth--
				}
				if depth < 0 {
					break
				}
				if depth == 0 && strings.HasPrefix(t[i:], " /\\ ") {
					split(t[1:i])
					split(t[i+4 : len(t)-1])
					return
				}
			}
		}
		out = append(out, t)
	}
	split(text)
	return out
}

func ownerRecordFrom(params functionParameters, slot, output, result int, name, requires, ensures string) ownerRecord {
	need(slot >= 0 && slot < len(params), "owner storage slot outside the parameters")
	elem, ok := strings.CutPrefix(params[slot], "&mut [")
	elem, closed := strings.CutSuffix(elem, "]")
	need(ok && closed && (elem == "u8" || elem == "u64"), "owner storage must be &mut [u8] or &mut [u64]")
	bounded := slices.Contains(conjuncts(ensures), fmt.Sprintf("(x%d <= (sq_len x%d))", result, output)) ||
		slices.Contains(conjuncts(ensures), fmt.Sprintf("(x%d <= (sq_len x%d))", result, slot))
	need(bounded, "owner result bound missing from the contract")
	r := ownerRecord{Name: name, Element: elem, Storage: slot, Result: "length"}
	if b, ok := strings.CutPrefix(name, "pel__own_"); ok {
		need(word.MatchString(b) && slot+1 < len(params) && params[slot+1] == "usize", "owner length slot must follow its storage")
		need(slices.Contains(conjuncts(requires), fmt.Sprintf("(x%d <= (sq_len x%d))", slot+1, slot)), "owner length bound missing from the contract")
		length := slot + 1
		r.Name, r.Length = b, &length
	}
	return r
}

func (params *functionParameters) ownedUniqueness(output, state string, spare []string) ([]string, []ownerRecord) {
	need(state == "" && output != "", "owners need a plain function output")
	names := strings.Split(output, ",")
	types := params.types()
	need(len(names) == params.outputs(), "function output count differs from proved ABI")
	var inputs, mutable, slots, a, b []int
	num, seq := ta("num"), ta("seq")
	for i, ty := range types {
		t := seq
		if ty == "usize" || ty == "i32" {
			t = num
		}
		input := mkVar(fmt.Sprintf("in%d", i), t)
		inputs = append(inputs, input)
		if strings.HasPrefix(ty, "&mut ") {
			mutable = append(mutable, input)
			slots = append(slots, i)
			a = append(a, mkVar(fmt.Sprintf("a%d", i), seq))
			b = append(b, mkVar(fmt.Sprintf("b%d", i), seq))
		}
	}
	ra, rb := mkVar("ra", num), mkVar("rb", num)
	a, b = append(a, ra), append(b, rb)
	all := slices.Concat(inputs, a, b)
	pre := abiTerm("pel_main_requires", inputs...)
	left := abiTerm("pel_main_ensures", slices.Concat(inputs, a)...)
	right := abiTerm("pel_main_ensures", slices.Concat(inputs, b)...)
	var claims []string
	check := func(name string, conclusion int) {
		expected := abiBind("!", all, op("==>", pre, op("==>", left, op("==>", right, conclusion))))
		needSame(name, expected, "unexpected uniqueness claim for "+name)
		claims = append(claims, name)
	}
	check("pel_main_unique", mkEq(ra, rb))
	requires, ensures := show(definition("pel_main_requires"), nil), show(definition("pel_main_ensures"), nil)
	var records []ownerRecord
	for i, name := range names {
		need(word.MatchString(name) && (i == 0 || name != names[0]), "invalid function output name")
		if !slices.Contains(spare, name) {
			j := mkVar("j", num)
			same := mkEq(abiTerm("sq_at", a[i], j), abiTerm("sq_at", b[i], j))
			check("pel_main_unique_"+name, forall(j, op("==>", op("<", j, abiTerm("sq_len", mutable[i])), same)))
			continue
		}
		k := mkVar("i", num)
		same := mkEq(abiTerm("sq_at", a[i], k), abiTerm("sq_at", b[i], k))
		check("pel_main_unique_"+name+"_kept", forall(k, op("==>", op("<", k, ra), same)))
		records = append(records, ownerRecordFrom(types, slots[i], len(types)+i, len(types)+len(names), name, requires, ensures))
	}
	need(len(records) == 1 && len(spare) == 1, "one owner per exported function")
	return claims, records
}

func descriptorReads(params functionParameters, records []bufferRecord, R, r int) []int {
	var accesses []int
	src, k := 0, 0
	q := mkVar("q", ta("num"))
	for i := 0; i < len(params); i++ {
		if k < len(records) && records[k].Parameter == i {
			rec := records[k]
			k++
			left := app(r, abiNumber(uint64(src)))
			right := abiTerm("+", left, abiTerm("*", abiNumber(8), abiNumber(uint64(rec.Words))))
			accesses = append(accesses, forall(q, op("==>", abiAll(op("<=", left, q), op("<", q, right)), app(R, q))))
			i += len(rec.owners())
		} else if strings.HasPrefix(params[i], "&") {
			src++
		}
		src++
	}
	return accesses
}

func windowBound(t, r int, scalar map[int]bool) string {
	var terms []string
	var collect func(int, int)
	collect = func(t, depth int) {
		need(depth < 32 && len(terms) < 32, "read window bound is too large")
		if abiHead(t, "+") {
			args := abiArgs(t, "+", 2)
			collect(args[0], depth+1)
			collect(args[1], depth+1)
		} else if abiHead(t, "*") {
			fields := abiArgs(t, "*", 2)
			k := natural(fields[0])
			need(k > 1 && scalar[fields[1]], "expected a constant field stride and scalar register")
			terms = append(terms, fmt.Sprintf("%d * r %d", k, natural(items[fields[1]].b)))
		} else if items[t].kind == 'a' && items[t].a == r {
			need(scalar[t], "expected a scalar register in the read window")
			terms = append(terms, fmt.Sprintf("r %d", natural(items[t].b)))
		} else {
			terms = append(terms, fmt.Sprint(natural(t)))
		}
	}
	collect(t, 0)
	if len(terms) == 1 {
		return terms[0]
	}
	return "(" + strings.Join(terms, " + ") + ")"
}

func fieldGuards(t, length, index int, scalar map[int]bool) string {
	next := func() int {
		v := t
		t = -1
		if abiHead(v, "/\\") {
			pair := abiArgs(v, "/\\", 2)
			v, t = pair[0], pair[1]
		}
		return v
	}
	reg := func(v int) uint64 {
		need(scalar[v], "expected a scalar register in field guard")
		return natural(items[v].b)
	}
	extent := abiArgs(next(), "<=", 2)
	need(extent[1] == length, "record extent must use its slice length")
	at := -1
	end := extent[0]
	text := " /\\ "
	if abiHead(end, "+") {
		args := abiArgs(end, "+", 2)
		at, end = args[0], args[1]
		text += fmt.Sprintf("r %d + ", reg(at))
	}
	size := natural(end)
	need(size > 0, "empty layout extent")
	text += fmt.Sprintf("%d <= r %d", size, index)
	for i := 0; t != -1; i++ {
		need(i < 32, "too many field guards")
		pred := next()
		if i == 0 && at != -1 && abiHead(pred, "=") {
			left, right := destEq(pred)
			args := abiArgs(left, "MOD", 2)
			align := natural(args[1])
			need(args[0] == at && natural(right) == 0 && align > 1 && align&(align-1) == 0 && size%align == 0, "invalid field alignment")
			text += fmt.Sprintf(" /\\ MOD (r %d) %d = 0", reg(at), align)
		} else {
			args := abiArgs(pred, "<", 2)
			count := natural(args[1])
			need(count > 0, "empty field array")
			text += fmt.Sprintf(" /\\ r %d < %d", reg(args[0]), count)
		}
	}
	return text
}

func tagConditions(predicate, p, h, base int, offset func(int) string) (int, string, string) {
	var prefix strings.Builder
	depth := 0
	for abiHead(predicate, "\\/") {
		depth++
		need(depth <= 32, "too many nested variant tags")
		choice := abiArgs(predicate, "\\/", 2)
		address, guarded := abiArgs(choice[0], "=", 2), abiArgs(choice[1], "/\\", 2)
		test := abiArgs(guarded[0], "=", 2)
		need(address[0] == p && test[0] == app(h, address[1]), "variant guard must use the permitted tag byte")
		value := natural(test[1])
		need(value < 256, "variant tag outside byte range")
		at := fmt.Sprintf("r %d + %s", base, offset(address[1]))
		fmt.Fprintf(&prefix, "(p = %s \\/ h (%s) = %d /\\ ", at, at, value)
		predicate = guarded[1]
	}
	return predicate, prefix.String(), strings.Repeat(")", depth)
}

func provedReadWindow(params functionParameters, owners []ownerRecord, records []bufferRecord, stack uint64) string {
	inner := thaw(theorem("program_read_code"))[0]
	body := inner
	for range 9 {
		body = abiBinder(body, "!")
	}
	pre := abiArgs(body, "==>", 2)[0]
	for range 6 {
		pre = abiArgs(pre, "/\\", 2)[1]
	}
	allowed := abiBinder(abiArgs(pre, "/\\", 2)[0], "!")
	window, args := stripApp(abiArgs(allowed, "==>", 2)[0])
	need(len(args) == 3 && items[window].kind == 'l', "expected a read window over registers, initial memory and byte address")
	need(inner == permissionClaim(params, stack, false, nil, window), "unexpected program read permissions, frame or result")
	compared["program_read_code"] = true
	need(definition("pel_main_window") == window, "entry and proved read windows differ")
	linked := thaw(theorem("program_read_window"))[0]
	result := abiArgs(abiBinder(abiBinder(linked, "!"), "!"), "==>", 2)[1]
	lifted := abiArgs(result, "meets2", 7)[5]
	need(abiArgs(lifted, "lift_z", 1)[0] == abiTerm("rmask", abiTerm("pel_main_window"), abiTerm("pel_main_spec")), "unexpected read-window link contract")
	if len(records) > 0 {
		outer := thaw(theorem("buffer_read_code"))[0]
		need(outer == permissionClaim(params, stack, true, records, window), "unexpected record read permissions, frame or result")
		compared["buffer_read_code"] = true
	}

	num := ta("num")
	mem := fun(num, num)
	r, h, p := mkVar("r", mem), mkVar("h", mem), mkVar("p", num)
	predicate := window
	for _, v := range []int{r, h, p} {
		predicate = beta(app(predicate, v))
	}
	reg := func(n int) int { return app(r, abiNumber(uint64(n))) }
	at := make([]int, len(params))
	scalar := map[int]bool{}
	pos := 0
	var slices []int
	for k, ty := range params {
		at[k] = pos
		if strings.HasPrefix(ty, "&") {
			slices = append(slices, k)
			pos += 2
		} else {
			scalar[reg(pos)] = ty == "usize"
			pos++
		}
	}
	need(len(slices) > 0, "read window requires memory parameters")
	type length struct {
		term int
		text string
	}
	live := map[int]length{}
	for _, rec := range records {
		addr := at[rec.Parameter]
		for j, field := range rec.owners() {
			d := 8 * (field.Word + 1)
			live[rec.Parameter+j+1] = length{abiTerm("load", abiNumber(8), h, abiTerm("+", reg(addr), abiNumber(uint64(d)))), fmt.Sprintf("load 8 h (r %d + %d)", addr, d)}
		}
	}
	for _, owner := range owners {
		if owner.Length != nil {
			n := at[*owner.Length]
			live[owner.Storage] = length{reg(n), fmt.Sprintf("r %d", n)}
		}
	}
	var clauses []string
	for j, k := range slices {
		clause := predicate
		if j+1 < len(slices) {
			pair := abiArgs(predicate, "\\/", 2)
			clause, predicate = pair[0], pair[1]
		}
		n := at[k]
		wide := strings.HasSuffix(params[k], "[u64]")
		scale := ""
		if wide {
			scale = "8 * "
		}
		offset := func(amount int) int {
			if wide {
				amount = abiTerm("*", abiNumber(8), amount)
			}
			return abiTerm("+", reg(n), amount)
		}
		pair := abiArgs(clause, "/\\", 2)
		upper, extra := pair[1], -1
		if abiHead(upper, "/\\") {
			parts := abiArgs(upper, "/\\", 2)
			upper, extra = parts[0], parts[1]
		}
		need(pair[0] == op("<=", reg(n), p) && upper == op("<", p, offset(reg(n+1))), "read window does not match the ABI storage extent")
		text := fmt.Sprintf("r %d <= p /\\ p < r %d + %sr %d", n, n, scale, n+1)
		if size, ok := live[k]; ok {
			upper, rest := extra, -1
			if extra >= 0 && abiHead(extra, "/\\") {
				pair := abiArgs(extra, "/\\", 2)
				upper, rest = pair[0], pair[1]
			}
			need(upper == op("<", p, offset(size.term)), "read window does not match the initial owner length")
			extra = rest
			text += fmt.Sprintf(" /\\ p < r %d + %s%s", n, scale, size.text)
		}
		if extra >= 0 {
			start := func(term int) string {
				plus := abiArgs(term, "+", 2)
				need(plus[0] == reg(n), "wrong base in read window")
				value := plus[1]
				if wide {
					product := abiArgs(value, "*", 2)
					need(product[0] == abiNumber(8), "wrong word stride in read window")
					value = product[1]
				}
				return windowBound(value, r, scalar)
			}
			if abiHead(extra, "<") {
				restriction := abiArgs(extra, "<", 2)
				need(restriction[0] == p, "invalid length restriction")
				text += fmt.Sprintf(" /\\ p < r %d + %s%s", n, scale, start(restriction[1]))
			} else {
				bounds := abiArgs(extra, "/\\", 2)
				guard, prefix, suffix := "", "", ""
				if abiHead(bounds[0], "\\/") {
					need(!wide, "variant guard requires a byte slice")
					guard = fieldGuards(bounds[1], reg(n+1), n+1, scalar)
					var rest int
					rest, prefix, suffix = tagConditions(bounds[0], p, h, n, start)
					bounds = abiArgs(rest, "/\\", 2)
				} else if abiHead(bounds[1], "/\\") {
					parts := abiArgs(bounds[1], "/\\", 2)
					need(!wide, "field bound requires a byte slice")
					bounds[1] = parts[0]
					guard = fieldGuards(parts[1], reg(n+1), n+1, scalar)
				}
				lo, hi := abiArgs(bounds[0], "<=", 2), abiArgs(bounds[1], "<", 2)
				need(lo[1] == p && hi[0] == p, "invalid read window bounds")
				text += fmt.Sprintf(" /\\ %sr %d + %s%s <= p /\\ p < r %d + %s%s", prefix, n, scale, start(lo[0]), n, scale, start(hi[1])) + suffix + guard
			}
		}
		clauses = append(clauses, text)
	}
	return "(\\(r:num -> num) (h:num -> num) p. " + strings.Join(clauses, " \\/ ") + ")"
}
