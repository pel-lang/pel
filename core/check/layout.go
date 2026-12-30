package main

import (
	"bytes"
	"slices"
)

type imageFragment struct {
	offset int
	data   []byte
}

type imageLayout struct {
	size      int
	fragments []imageFragment
}

func (l *imageLayout) matches(image []byte) bool {
	if len(image) != l.size {
		return false
	}
	for _, f := range l.fragments {
		if !bytes.Equal(image[f.offset:f.offset+len(f.data)], f.data) {
			return false
		}
	}
	return true
}

func checkExtent(model []*delta) {
	checkByteJoin()
	seq, num := ta("bytes"), ta("num")
	symbol := func(name string, ty int) int {
		need(consts[name] == ty, "unexpected type of "+name)
		return mkConst(name, ty)
	}
	zero := symbol("0", num)
	bit0, bit1 := symbol("BIT0", fun(num, num)), symbol("BIT1", fun(num, num))
	suc := symbol("SUC", fun(num, num))
	one := app(bit1, zero)
	plus := symbol("+", fun(num, num, num))
	extent := symbol("extent", fun(seq, num))
	cons := mkConst("Byte", fun(num, seq, seq))
	n, xs := mkVar("n", num), mkVar("xs", seq)
	base := mkEq(app(extent, mkConst("End", seq)), zero)
	step := mkEq(app(extent, apply(cons, n, xs)), apply(plus, app(extent, xs), one))
	pinned := func(name string) []int {
		for _, m := range model {
			if law, ok := m.named[name]; ok {
				return thaw(law)
			}
		}
		panic(Bad{"missing model equation " + name})
	}
	equation := func(name string, want int) {
		need(slices.Equal(pinned(name), []int{want}), "incorrect model equation "+name)
	}
	need(slices.Equal(pinned("join_def"), thaw(named["join_def"])), "unexpected byte concatenation equations")
	equation("extent_def", op("/\\", base, forall(n, forall(xs, step))))
	equation("plus_one_suc", forall(n, mkEq(apply(plus, n, one), app(suc, n))))
	equation("arith_suc_0", mkEq(app(suc, zero), one))
	equation("arith_suc_b0", forall(n, mkEq(app(suc, app(bit0, n)), app(bit1, n))))
	equation("arith_suc_b1", forall(n, mkEq(app(suc, app(bit1, n)), app(bit0, app(suc, n)))))
}

func layoutClaim(concl frozen, claim string) bool {
	terms := thaw(concl)
	need(len(terms) == 1, "expected an unconditional image theorem")
	head, _ := stripApp(terms[0])
	if items[head].kind != 'c' || items[head].name != "layouts" {
		term := editApp(terms[0], claim, 1)[0]
		editApp(term, "body", 0)
		return false
	}
	need(terms[0] == op("layouts", mkConst(claim, fun(ta("bytes"), BOOL))), "unexpected layout claim")
	return true
}

func readLayout(d *delta, model []*delta) *imageLayout {
	form, ok := d.defs["layouts"]
	need(ok, "the candidate must define layouts")
	checkExtent(model)
	seq, num := ta("bytes"), ta("num")
	pred := fun(seq, BOOL)
	layout := fun(pred, BOOL)
	all := mkConst("!", layout)
	extent := mkConst("extent", fun(seq, num))
	end := mkConst("End", seq)
	rhs := thaw(form)
	need(len(rhs) == 1 && items[rhs[0]].kind == 'l' && termType[rhs[0]] == layout, "expected a layout predicate")
	t := items[rhs[0]].b
	count := 0
	for items[t].kind == 'a' && items[t].a == all {
		b := items[t].b
		need(items[b].kind == 'l', "expected a layout binder")
		t = items[b].b
		count++
	}
	need(count > 0 && (2*count+1)*4 < 1<<20, "invalid layout gap count")
	widths := make([]int, count)
	for i := range widths {
		pair := editApp(t, "==>", 2)
		eq := editApp(pair[0], "=", 2)
		need(eq[0] == app(extent, bound(count-i-1, seq)), "expected ordered layout extents")
		size, ok := cnum(eq[1])
		need(ok && size.Sign() > 0 && size.BitLen() <= 20 && size.Uint64()%4 == 0, "invalid layout extent")
		widths[i] = int(size.Uint64())
		t = pair[1]
	}
	need(items[t].kind == 'a' && items[t].a == bound(count, pred), "expected the layout claim")
	body := items[t].b
	l := new(imageLayout)
	gaps, fixed := 0, false
	for body != end {
		pair := editApp(body, "join", 2)
		f := items[pair[0]]
		if f.kind == 'b' {
			need(fixed && gaps < count && f.a == count-gaps-1, "unexpected layout gap")
			l.size += widths[gaps]
			gaps++
			fixed = false
		} else {
			need(f.kind == 'c' && consts[f.name] == seq, "expected a named byte fragment")
			text := byteList(f.name)
			need(len(text) > 0 && len(text)%4 == 0, "invalid layout fragment")
			l.fragments = append(l.fragments, imageFragment{l.size, text})
			l.size += len(text)
			fixed = true
		}
		need(l.size < 1<<20, "invalid layout size")
		body = pair[1]
	}
	need(fixed && gaps == count, "incomplete layout")
	return l
}
