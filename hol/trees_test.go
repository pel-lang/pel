package main

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type owner struct {
	role int
	name string
}

type forest struct {
	witnesses map[string]frozen
	owners    map[string]owner
	sorts     map[int]string
	made      map[string]string
	bodies    map[string]string
}

func digest(parts ...any) string {
	text := make([]string, len(parts))
	for i, p := range parts {
		text[i] = fmt.Sprint(p)
	}
	return fmt.Sprintf("%x", sha256.Sum256([]byte(strings.Join(text, " "))))
}

func row(items []string) string {
	out := digest("Tnil")
	for i := len(items) - 1; i >= 0; i-- {
		out = digest("Tcons", items[i], out)
	}
	return out
}

func (f *forest) sort(t int) string {
	if out, ok := f.sorts[t]; ok {
		return out
	}
	item := tyItems[t]
	var parts []string
	for _, a := range item.args {
		parts = append(parts, f.sort(a))
	}
	out := ""
	switch {
	case item.isVar:
		out = digest("Tyvar", item.name)
	case item.name == "fun":
		out = digest("Arrow", parts[0], parts[1])
	case item.name == "bool":
		out = digest("Tyapp", digest("Prim", 0), row(nil))
	case item.name == "ind":
		out = digest("Tyapp", digest("Prim", 1), row(nil))
	default:
		out = digest("Tyapp", f.fresh(item.name), row(parts))
	}
	f.sorts[t] = out
	return out
}

func (f *forest) fresh(name string) string {
	if out, ok := f.made[name]; ok {
		return out
	}
	witness := f.witnesses[name]
	trees := f.trees(witness)
	top := witness.nodes[witness.ends[0]]
	var params []string
	for constant, o := range f.owners {
		if o.role == 3 && o.name == name {
			for _, p := range tyItems[tyItems[consts[constant]].args[0]].args {
				params = append(params, f.sort(p))
			}
		}
	}
	f.made[name] = digest("Made", name, digest("Comb", trees[top.a], trees[top.b]), row(params))
	return f.made[name]
}

func (f *forest) head(name string) string {
	if name == "=" || name == "@" {
		return digest("Con", 0, digest("Prim", strings.Index("=@", name)))
	}
	if o, ok := f.owners[name]; ok {
		return digest("Con", o.role, f.fresh(o.name))
	}
	if _, ok := f.bodies[name]; !ok {
		body := defs[name]
		f.bodies[name] = digest("Con", 1, f.trees(body)[body.ends[0]])
	}
	return f.bodies[name]
}

func (f *forest) trees(t frozen) []string {
	out := make([]string, len(t.nodes))
	for i, n := range t.nodes {
		switch n.kind {
		case 'a':
			out[i] = digest("Comb", out[n.a], out[n.b])
		case 'l':
			out[i] = digest("Lam", f.sort(tyItems[n.a].args[0]), out[n.b])
		case 'v':
			out[i] = digest("Free", n.name, f.sort(n.b))
		case 'c':
			out[i] = digest(f.head(n.name), f.sort(n.b))
		default:
			out[i] = digest("Bound", n.a, f.sort(n.b))
		}
	}
	return out
}

func (f *forest) read(path string) {
	st := &state{axioms: map[string]bool{}}
	st.startProof()
	before := scan(path, nil)
	text, err := os.ReadFile(path)
	need(err == nil && fmt.Sprintf("%x", sha256.Sum256(text)) == before, "cannot read "+path)
	lines := strings.Split(strings.TrimSuffix(string(text), "\n"), "\n")
	last := ""
	for i, raw := range lines[1:] {
		parts := words(path, i+2, raw, last, true, nil)
		if parts[0] == "deftype" {
			f.witnesses[parts[1]] = freeze(st.termIds[num(parts[5])])
			f.owners[parts[2]], f.owners[parts[3]] = owner{2, parts[1]}, owner{3, parts[1]}
		}
		line(path, i+2, parts[0], parts[1:], st)
		last = parts[0]
		if last == "lemma" || last == "theorem" {
			stated := st.stated[parts[1]]
			fmt.Println("tree", last, parts[1], f.trees(stated)[stated.ends[0]])
		}
	}
	finishRead(path, st, len(lines), last, before)
}

func TestTreesOfStatements(t *testing.T) {
	paths := os.Getenv("PEL_TREES")
	if paths == "" {
		t.Skip("PEL_TREES names no proof")
	}
	f := &forest{
		map[string]frozen{}, map[string]owner{}, map[int]string{}, map[string]string{}, map[string]string{},
	}
	for _, path := range filepath.SplitList(paths) {
		f.read(path)
	}
}
