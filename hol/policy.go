package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

const policyFormat = "pel-linux-arm64-split-1"
const serviceFormat = "pel-linux-arm64-serve-1"
const stateFormat = "pel-linux-arm64-serve-state-1"
const fileFormat = "pel-linux-arm64-file-1"
const atomicFormat = "pel-arm64-lse-atomic-1"
const regionFormat = "pel-linux-arm64-region-1"
const wordRegionFormat = "pel-linux-arm64-region64-1"
const streamFormat = "pel-linux-arm64-stream-1"
const functionFormat = "pel-arm64-function-1"
const portableFormat = "pel-arm64-x86_64-function-1"
const abstractFormat = "pel-arm64-abstract-1"

type policy struct {
	Format       string              `json:"format"`
	Output       string              `json:"output"`
	Parameters   *functionParameters `json:"parameters,omitempty"`
	Result       string              `json:"result,omitempty"`
	Owners       []ownerRecord       `json:"owners,omitempty"`
	Records      []bufferRecord      `json:"records,omitempty"`
	State        string              `json:"state,omitempty"`
	Model        string              `json:"model_sha256"`
	X86          string              `json:"x86_64_model_sha256,omitempty"`
	Contract     string              `json:"contract_sha256"`
	Claims       map[string]string   `json:"theorem_sha256"`
	Definitions  string              `json:"definitions_sha256"`
	Stack        uint64              `json:"stack_bytes"`
	XStack       *uint64             `json:"x86_64_stack_bytes,omitempty"`
	Counted      string              `json:"counted_steps,omitempty"`
	StepLimit    string              `json:"step_limit,omitempty"`
	Observations string              `json:"observations,omitempty"`
	Law          string              `json:"law,omitempty"`
	ReadWindow   string              `json:"read_window,omitempty"`
	Protocol     string              `json:"protocol,omitempty"`
	Axioms       []string            `json:"axioms"`
	Review       map[string]string   `json:"review"`
}

func sum(data []byte) string {
	h := sha256.Sum256(data)
	return hex.EncodeToString(h[:])
}

func encoded(v any) []byte {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	must(enc.Encode(v))
	return buf.Bytes()
}

type meaning struct {
	types       map[int]string
	definitions map[string]string
	names       map[string]bool
	abstract    bool
	x86         bool
	image       string
}

func newMeaning() *meaning {
	return &meaning{types: map[int]string{}, definitions: map[string]string{}, names: map[string]bool{}}
}

func (m *meaning) typ(id int) string {
	if old, ok := m.types[id]; ok {
		return old
	}
	t := tyItems[id]
	need(utf8.ValidString(t.name), "invalid type name")
	parts := []string{"type", strconv.FormatBool(t.isVar), t.name}
	for _, a := range t.args {
		parts = append(parts, m.typ(a))
	}
	key := sum(encoded(parts))
	m.types[id] = key
	if !t.isVar {
		label := "type " + t.name
		if _, done := m.definitions[label]; !done {
			m.definitions[label] = ""
			data := []string{"arity", strconv.Itoa(arity[t.name])}
			if d, ok := typedefs[t.name]; ok {
				data = append(data, m.formula(d))
			}
			m.definitions[label] = sum(encoded(data))
		}
	}
	return key
}

func (m *meaning) constant(name string) {
	if m.names[name] {
		return
	}
	m.names[name] = true
	ty, ok := consts[name]
	need(ok && utf8.ValidString(name), "missing constant "+name)
	parts := []string{"constant", name, m.typ(ty)}
	if m.abstract && (name == "private_rep" || name == "pel_main_requires" || name == "pel_main_ensures") {
		m.definitions["constant "+name] = sum(encoded(append(parts, "checked by pel_public_law")))
		return
	}
	switch {
	case name == "program_machine", name == "program_size", m.x86 && (name == "xprogram_machine" || name == "xprogram_size"), m.image != "" && (name == m.image+"_machine" || name == m.image+"_size"):
		parts = append(parts, "checked against executable")
	default:
		if d, ok := defs[name]; ok {
			parts = append(parts, m.formula(d))
		}
	}
	m.definitions["constant "+name] = sum(encoded(parts))
}

func (m *meaning) formula(f frozen) string {
	h := sha256.New()
	for _, n := range f.nodes {
		h.Write([]byte{n.kind})
		switch n.kind {
		case 'v', 'c':
			if n.kind == 'c' {
				m.constant(n.name)
			}
			fmt.Fprintf(h, "%d:%s%s", len(n.name), n.name, m.typ(n.b))
		case 'b':
			fmt.Fprintf(h, "%d:%s", n.a, m.typ(n.b))
		case 'a':
			fmt.Fprintf(h, "%d:%d:", n.a, n.b)
		case 'l':
			fmt.Fprintf(h, "%s%d:", m.typ(n.a), n.b)
		default:
			panic(Bad{"unknown HOL term"})
		}
	}
	h.Write(encoded(f.ends))
	return hex.EncodeToString(h.Sum(nil))
}

func (m *meaning) digest() string { return sum(encoded(m.definitions)) }

func theorem(name string) frozen {
	f, ok := named[name]
	need(ok && len(f.ends) == 1, "missing checked theorem "+name)
	return f
}

func definition(name string) int {
	d, ok := defs[name]
	need(ok && len(d.ends) == 1, "missing definition "+name)
	return thaw(d)[0]
}

func natural(t int) uint64 {
	if items[t].kind == 'c' && items[t].name == "0" {
		return 0
	}
	v, ok := numeral(t)
	need(ok && v.IsUint64(), "expected a natural number")
	return v.Uint64()
}

func stackBytes(f frozen) uint64 {
	t := thaw(f)[0]
	found := map[int]bool{}
	seen := map[int]bool{}
	var visit func(int)
	visit = func(t int) {
		if seen[t] {
			return
		}
		seen[t] = true
		n := items[t]
		if n.kind == 'l' {
			visit(n.b)
		}
		if n.kind != 'a' {
			return
		}
		h := t
		for i := 0; i < 4 && items[h].kind == 'a'; i++ {
			h = items[h].a
		}
		if items[h].kind == 'c' && items[h].name == "stack" {
			args := 0
			for h = t; items[h].kind == 'a'; h = items[h].a {
				args++
			}
			if args == 4 {
				found[n.b] = true
			}
		}
		visit(n.a)
		visit(n.b)
	}
	visit(t)
	need(len(found) == 1, "expected one stack requirement")
	for v := range found {
		return natural(v)
	}
	panic(Bad{"missing stack bound"})
}

func linuxHeader(size int, dataSize uint64) []byte {
	const base, align, header = uint64(0x400000), uint64(65536), uint64(256)
	textSize := header + uint64(size)
	data := (base + textSize + align - 1) &^ (align - 1)
	b := new(bytes.Buffer)
	put := func(v any) { must(binary.Write(b, binary.LittleEndian, v)) }
	put([16]byte{0x7f, 'E', 'L', 'F', 2, 1, 1})
	put([2]uint16{2, 183})
	put(uint32(1))
	put([3]uint64{base + header, 64, 0})
	put(uint32(0))
	put([6]uint16{64, 56, 3, 64, 0, 0})
	put([2]uint32{1, 5})
	put([6]uint64{0, base, base, textSize, textSize, align})
	put([2]uint32{1, 6})
	put([6]uint64{0, data, data, 0, dataSize, align})
	put([2]uint32{0x6474e551, 6})
	put([6]uint64{0, 0, 0, 0, 0, 16})
	return append(b.Bytes(), make([]byte, int(header)-b.Len())...)
}

func checkImage(elf []byte, machine, prefix string, startBytes int, dataSize uint64) {
	linux := byteList(machine + "_machine")
	code := byteList("program_machine")
	start := byteList(prefix + "_machine")
	need(len(code) > 0 && len(code)%4 == 0, "expected ARM64 instructions")
	need(len(start) == startBytes && len(linux) == len(start)+len(code) && bytes.HasPrefix(linux, start) && bytes.HasSuffix(linux, code), "Linux start code and linked code disagree")
	need(natural(definition("program_size")) == uint64(len(code)) && natural(definition(machine+"_size")) == uint64(len(linux)), "checked code lengths disagree")
	need(len(elf) >= 256 && bytes.Equal(elf[:256], linuxHeader(len(linux), dataSize)), "ELF header does not match the checked Linux image")
	need(bytes.Equal(elf[256:], linux), "ELF code differs from the checked "+machine+"_machine")
}

type requirements struct {
	pinSteps, limit, observations, function, abstract bool
	serve, file, stream, region, atomic               bool
	state                                             string
	x86                                               []byte
	spare                                             []string
}

func abstractLaw() {
	f := theorem("pel_public_law")
	t := thaw(f)[0]
	head, args := stripApp(t)
	need(len(args) == 3 && monoTerm(t), "expected a monomorphic public_contract law")
	for i, term := range append([]int{head}, args...) {
		name := []string{"public_contract", "private_rep", "pel_main_requires", "pel_main_ensures"}[i]
		need(items[term].kind == 'c' && items[term].name == name, "expected public_contract private_rep pel_main_requires pel_main_ensures")
		definition(name)
	}
}

func independentDefinition(name string) *meaning {
	m := newMeaning()
	m.constant(name)
	for _, raw := range []string{"program_machine", "program_size", "linux_machine", "linux_size", "served_machine", "served_size", "file_machine", "file_size", "pel_main_requires", "pel_main_ensures"} {
		need(!m.names[raw], name+" depends on a private entry point")
	}
	if name == "public_contract" {
		need(!m.names["private_rep"], "public_contract must take its representation as a parameter")
	}
	return m
}

func observationClaim(stack uint64) string {
	agrees := "((x2 31) = (x3 31))"
	for _, reg := range []int{30, 3, 2, 1, 0} {
		agrees = fmt.Sprintf(`(((x2 %d) = (x3 %d)) /\ %s)`, reg, reg, agrees)
	}
	return fmt.Sprintf(`(?x0. ((!x1. (!x2. (((aligned x2) /\ ((loaded program_machine x1 x2) /\ ((x2 + program_size) < WORD))) ==> `+
		`(meets2 (oarm (within x2 (x2 + program_size) (fetch x1))) arm_std %d pel_main_writes obs_any (obs_z pel_main_spec (x0 x2)) x2)))) /\ `+
		`(!x1. (!x2. (!x3. (!x4. (%s ==> ((x0 x1 x2 x4) = (x0 x1 x3 x4)))))))))`, stack, agrees)
}

func checkedPolicy(image []byte, output string, axioms map[string]bool, requested requirements, base *delta) policy {
	clearTerms()
	checkLogic()
	need(requested.function || requested.atomic || word.MatchString(output), "invalid mutable slice name")
	need(requested.state == "" || (requested.serve || requested.file) && requested.state != output && word.MatchString(requested.state), "invalid state slice name")
	format := policyFormat
	machine := "linux"
	entry := "program_traces"
	modelNames := []string{"loaded", "stack", "fine", "abi", "runs", "Byte", "End", "BIT0", "BIT1", "0"}
	contractNames := []string{"pel_main_requires", "pel_main_ensures", "pel_main_writes", "pel_main_call", "pel_main_spec"}
	claims := []string{"program_machine_code", "program_sized"}
	var stack uint64
	var parameters *functionParameters
	var owners []ownerRecord
	var records []bufferRecord
	_, buffer := named["buffer_machine_code"]
	if buffer {
		need(requested.function && !requested.abstract && !requested.pinSteps && !requested.limit && !requested.observations &&
			len(requested.x86) == 0 && !requested.atomic && !requested.region && !requested.stream && !requested.serve && !requested.file && requested.state == "" && len(requested.spare) == 0, "incompatible owner record claims")
		_, signed := named["program_i32"]
		need(!signed, "owner records require unsigned parameters")
	}
	if requested.stream {
		stack = stackBytes(theorem(entry))
		need(thaw(theorem("program_contract"))[0] == streamContract(stack), "unexpected stream calling convention")
		claims = []string{"program_contract", "program_sized"}
		outputs := functionParameters{"&mut [u8]"}
		claims = append(claims, outputs.uniqueness(output, "", streamBindings()...)...)
	} else {
		stack = stackBytes(theorem("program_machine_code"))
		parameters = provedParameters(stack)
		if buffer {
			records = recordLayouts(parameters.types(), output)
			claims = append(claims, recordUniqueness(parameters.types(), output, records)...)
		} else if len(requested.spare) == 0 {
			claims = append(claims, parameters.uniqueness(output, requested.state)...)
		} else {
			need(requested.function && !requested.abstract && len(requested.x86) == 0, "owners need a concrete ARM64 function")
			var more []string
			more, owners = parameters.ownedUniqueness(output, requested.state, requested.spare)
			claims = append(claims, more...)
		}
	}
	result := ""
	if _, ok := named["program_i32"]; ok {
		need(requested.function && !requested.abstract, "i32 arguments need a concrete function contract")
		parameters, result = signedParameters(parameters)
		claims = append(claims, "program_i32")
	}
	if !requested.function && !requested.stream && !requested.region && !requested.atomic {
		if requested.state == "" {
			need(parameters == nil, "expected split executable ABI")
		} else {
			need(parameters.approval("") == "ARM64 function (&[u8], &mut [u8], &mut [u8]) -> usize", "expected stateful executable ABI")
			parameters = nil
		}
	}
	if requested.atomic {
		need(!requested.abstract && !requested.pinSteps && !requested.limit && !requested.observations &&
			len(requested.x86) == 0 && !requested.function && !requested.file && !requested.region &&
			!requested.stream && !requested.serve && output == "", "incompatible atomic claims")
		format, machine, entry = atomicFormat, "atomic", "atomic_machine_code"
		need(parameters.approval(result) == "ARM64 function (usize, usize, usize) -> usize", "unexpected atomic transition")
		need(stack < 1<<63 && stack%16 == 0, "invalid callback stack")
		stack += 48
		need(len(image) > 92 && len(image)%4 == 0 && natural(definition("atomic_size")) == uint64(len(image)) &&
			natural(definition("program_size")) == uint64(len(image)-92), "unexpected atomic image size")
		need(bytes.Equal(byteList("atomic_machine"), image) && bytes.Equal(byteList("program_machine"), image[92:]),
			"atomic entry or transition differs from proved machine code")
		need(thaw(theorem(entry))[0] == atomicEntry(stack), "unexpected atomic entry point or transition")
		modelNames = append(modelNames, "lse_owner", "lse_schedule", "lse_observe", "lse_commit", "lse_runs", "lse_post")
		claims = append(claims, "lse_ldar_decode", "lse_casal_decode", "lse_finite", "lse_linked", "atomic_made", "atomic_sized", "atomic_requires", entry)
	} else if requested.region {
		need(!requested.abstract && !requested.pinSteps && !requested.limit && !requested.observations &&
			len(requested.x86) == 0 && !requested.function && !requested.file && !requested.stream && !requested.serve,
			"incompatible region claims")
		format, machine, entry = regionFormat, "region", "region_machine_code"
		signature := parameters.approval(result)
		words := signature == "ARM64 function (&mut [u64], usize, usize, usize) -> usize"
		need(words || signature == "ARM64 function (&mut [u8], usize, usize, usize) -> usize", "unexpected region callback")
		prefix := 276
		if words {
			format = wordRegionFormat
			prefix += 8
			modelNames = append(modelNames, "region_words", "region_words_post", "region_word_bounds")
			claims = append(claims, "region_word_loaded", "region_word_adapter", "region_word_gate")
		}
		need(len(image) > prefix && len(image)%4 == 0 && natural(definition("region_size")) == uint64(len(image)) &&
			natural(definition("program_size")) == uint64(len(image)-prefix), "unexpected Linux region size")
		need(bytes.Equal(byteList("region_machine"), image) && bytes.Equal(byteList("region_stub"), image[:156]) &&
			bytes.Equal(byteList("vm_machine"), image[156:276]) && bytes.Equal(byteList("program_machine"), image[prefix:]),
			"region entry, allocator or callback differs from proved machine code")
		if words {
			need(bytes.Equal(byteList("region_word_stub"), image[276:prefix]), "word region adapter differs from proved machine code")
		}
		need(thaw(theorem(entry))[0] == regionEntry(stack, words), "unexpected region entry point or callback")
		modelNames = append(modelNames, "vm_step", "vm_live", "vm_ends", "vm_post", "region_owner", "region_post", "region_limit")
		claims = append(claims, "vm_machine_code", "region_made", "region_sized", "region_requires", "region_result", entry)
	} else if buffer {
		format, machine, entry = functionFormat, "buffer", "buffer_machine_code"
		checkRecordImage(image, parameters.types(), records, stack)
		contractNames = append(contractNames, "buffer_regs")
		claims = append(claims, "buffer_compiled", "buffer_installed", "buffer_bytes", "buffer_keeps", "buffer_fine", "buffer_step", "buffer_made", "buffer_sized", entry)
	} else if requested.function {
		machine = ""
		format = functionFormat
		if requested.abstract {
			abstractLaw()
			format = abstractFormat
		}
		need(len(image) > 0 && len(image)%4 == 0 && natural(definition("program_size")) == uint64(len(image)), "expected the proved ARM64 function size")
		need(bytes.Equal(byteList("program_machine"), image), "function bytes differ from program_machine")
	} else if requested.stream {
		format = streamFormat
		checkImage(image, machine, "start", 112, 1<<20)
		offset := (uint64(len(image))+65535)&^uint64(65535) - 256
		need(thaw(theorem(entry))[0] == streamEntry(stack, offset), "unexpected stream entry point or buffer placement")
		modelNames = append(modelNames, "treaches", "tlog", "sys_conv", "meets2", "stream_told", "rd_ok", "gread", "ecount")
		contractNames = append(contractNames, "pel_main_allowed", "program_allowed", "program_ensures")
		claims = append(claims, "linux_made", "linux_sized", entry)
	} else if requested.file {
		need(requested.state != "", "expected file state owner")
		machine, entry, format = "file", "program_file", fileFormat
		checkImage(image, machine, "fd", 260, 3<<20)
		modelNames = append(modelNames, "fd_reaches", "fd_next", "fd_safe", "fd_obeys", "fd_flow", "fd_turn")
		claims = append(claims, "file_ready", "file_made", "file_sized", entry)
	} else if requested.serve {
		machine, entry = "served", "program_serves"
		modelNames = append(modelNames, "treaches")
		contractNames = append(contractNames, "program_ensures")
		claims = append(claims, "program_again", "served_made", "served_sized", entry)
		if requested.state == "" {
			format = serviceFormat
			checkImage(image, machine, "serve", 156, 2<<20)
			modelNames = append(modelNames, "kept_word")
			claims = append(claims, "program_start")
		} else {
			format = stateFormat
			checkImage(image, machine, "keep", 168, 3<<20)
			modelNames = append(modelNames, "kept_state")
			contractNames = append(contractNames, "program_requires")
			claims = append(claims, "program_first", "program_next")
		}
	} else {
		checkImage(image, machine, "start", 172, 2<<20)
		modelNames = append(modelNames, "treaches", "told")
		contractNames = append(contractNames, "program_ensures")
		claims = append(claims, "program_start", "linux_made", "linux_sized", entry)
	}
	p := policy{Format: format, Output: output, Parameters: parameters, Result: result, Owners: owners, Records: records, Stack: stack, State: requested.state, Claims: map[string]string{}, Review: map[string]string{}}
	_, inner := named["program_read_code"]
	_, outer := named["buffer_read_code"]
	_, bound := named["program_read_window"]
	need(inner == bound && outer == (inner && buffer), "incomplete machine read window proof")
	if inner {
		need(requested.function && !requested.abstract && len(requested.x86) == 0 && !requested.limit && !requested.observations, "read windows require a concrete ARM64 function")
		p.ReadWindow = provedReadWindow(parameters.types(), owners, records, stack)
		modelNames = append(modelNames, "cup", "rmask")
		claims = append(claims, "program_read_code", "program_read_window")
		if buffer {
			claims = append(claims, "buffer_read_code")
		}
	}
	for name := range axioms {
		p.Axioms = append(p.Axioms, name)
	}
	sort.Strings(p.Axioms)
	model := newMeaning()
	for _, name := range modelNames {
		model.constant(name)
	}
	p.Model = model.digest()
	if len(requested.x86) > 0 {
		p.Format = portableFormat
		need(requested.function && !requested.abstract, "x86-64 needs a concrete function contract")
		need(natural(definition("xprogram_size")) == uint64(len(requested.x86)), "expected the proved x86-64 function size")
		need(bytes.Equal(byteList("xprogram_machine"), requested.x86), "function bytes differ from xprogram_machine")
		_, calls := defs["xprogram_stack"]
		need(thaw(theorem("xprogram_machine_code"))[0] == x86Claim(parameters.types(), calls), "unexpected x86-64 calling convention or contract")
		x86 := newMeaning()
		if calls {
			stack := natural(definition("xprogram_stack"))
			need(stack%16 == 0 && stack < 1<<63, "invalid x86-64 stack requirement")
			p.XStack = &stack
			for _, name := range []string{"xstack", "xwrites", "untouched", "xtrail"} {
				x86.constant(name)
			}
		}
		for _, name := range []string{"loaded", "fine", "xreaches", "regs", "mpc", "memory", "load", "Byte", "End", "BIT0", "BIT1", "0"} {
			x86.constant(name)
		}
		p.X86 = x86.digest()
		claims = append(claims, "xprogram_machine_code", "xprogram_sized")
	}
	contract := newMeaning()
	if requested.abstract {
		contract = independentDefinition("public_contract")
	} else {
		for _, name := range contractNames {
			contract.constant(name)
		}
	}
	p.Contract = contract.digest()
	for name := range contract.names {
		_, builtin := base.consts[name]
		_, defined := defs[name]
		if requested.abstract && defined && !builtin || strings.HasPrefix(name, "spec_") || name == "pel_main_requires" || name == "pel_main_ensures" || name == "program_ensures" || name == "program_requires" || requested.stream && (name == "program_allowed" || name == "pel_main_may") {
			p.Review[name] = show(definition(name), nil)
		}
	}
	closure := newMeaning()
	closure.abstract = requested.abstract
	closure.x86 = p.X86 != ""
	closure.image = machine
	for _, name := range claims {
		p.Claims[name] = closure.formula(theorem(name))
	}
	if requested.pinSteps {
		for _, name := range []string{"pel_main_steps", "pel_main_installed", "pel_main_bytes", "pel_main_sized", "program_made"} {
			p.Claims[name] = closure.formula(theorem(name))
		}
		need(bytes.Equal(byteList("pel_main_machine"), byteList("program_machine")), "counted steps currently require a single linked main")
		p.Counted = show(thaw(theorem("pel_main_steps"))[0], nil)
	}
	if requested.limit {
		f := theorem("program_step_limit")
		p.Claims["program_step_limit"] = closure.formula(f)
		p.StepLimit = show(thaw(f)[0], nil)
	}
	if requested.observations {
		f := theorem("program_observations")
		p.Claims["program_observations"] = closure.formula(f)
		p.Observations = show(thaw(f)[0], nil)
	}
	if _, ok := named["pel_public_law"]; (requested.function || requested.serve || requested.file) && ok {
		f := theorem("pel_public_law")
		p.Claims["pel_public_law"] = closure.formula(f)
		p.Law = show(thaw(f)[0], nil)
		if _, ok := named["pel_protocol"]; requested.function && ok {
			need(!requested.abstract, "a protocol requires concrete exports")
			joint := theorem("pel_protocol")
			p.Claims["pel_protocol"] = closure.formula(joint)
			p.Protocol = show(thaw(joint)[0], nil)
		}
		for name := range closure.names {
			if strings.HasPrefix(name, "public_") || !requested.abstract && strings.HasPrefix(name, "spec_") || p.Protocol != "" && strings.HasPrefix(name, "port_") {
				p.Review[name] = show(definition(name), nil)
			}
		}
	}
	p.Definitions = closure.digest()
	if !requested.function {
		need(stackBytes(theorem(entry)) == p.Stack, "entry point stack requirements differ")
	}
	if requested.observations {
		need(p.Observations == observationClaim(p.Stack), "expected observations of a split main with public entry registers only")
	}
	return p
}

func sameBound(a, b *uint64) bool {
	return a == nil && b == nil || a != nil && b != nil && *a == *b
}

func (p policy) require(got policy) {
	need(p.Format == got.Format && p.Output == got.Output && p.State == got.State, "unexpected policy format or output")
	need(bytes.Equal(encoded(p.Parameters), encoded(got.Parameters)), "function parameters differ from policy")
	need(p.Result == got.Result, "function result type differs from policy")
	need(bytes.Equal(encoded(p.Owners), encoded(got.Owners)), "owner records differ from policy")
	need(bytes.Equal(encoded(p.Records), encoded(got.Records)), "record layout differs from policy")
	need(p.Model == got.Model, "machine model differs from policy")
	need(p.X86 == got.X86, "x86-64 model differs from policy")
	need(sameBound(p.XStack, got.XStack), "x86-64 stack requirement differs from policy")
	need(p.Contract == got.Contract, "contract differs from policy")
	need(p.Stack == got.Stack, "stack requirement differs from policy")
	need(p.Counted == got.Counted, "counted step theorem differs from policy")
	need(p.StepLimit == got.StepLimit, "main step limit differs from policy")
	need(p.ReadWindow == got.ReadWindow, "machine read window differs from policy")
	need(p.Observations == got.Observations, "observation theorem differs from policy")
	need(p.Law == got.Law, "public law differs from policy")
	need(p.Protocol == got.Protocol, "protocol differs from policy")
	for k, v := range got.Claims {
		need(v == p.Claims[k], k+" differs from policy")
	}
	need(p.Definitions == got.Definitions, "theorem definitions differ from policy")
	need(bytes.Equal(encoded(p), encoded(got)), "policy details or axiom set differ")
}
