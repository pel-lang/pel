package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"os"
	"path/filepath"
)

type object struct {
	Path   string
	SHA256 string
	Piece  bool `json:",omitempty"`
}

type linked struct {
	Path    string
	SHA256  string
	Symbol  string
	Process bool `json:",omitempty"`
}

type layer struct {
	Policy   object
	Caller   object
	Assembly object
}

type composition struct {
	Policy   string
	Caller   string
	Assembly string
	Bytes    int
}

type request struct {
	Model     []object
	Reference object
	Demands   object
	Source    object
	Pieces    []object `json:",omitempty"`
	Candidate object
	Delivery  object
	Policy    *object `json:",omitempty"`
	Client    *object `json:",omitempty"`
	Layers    []layer `json:",omitempty"`
	Image     object
	Linked    *linked `json:",omitempty"`
}

type receipt struct {
	OK                bool
	Prepared          bool   `json:",omitempty"`
	Retained          bool   `json:",omitempty"`
	Layout            bool   `json:",omitempty"`
	Error             string `json:",omitempty"`
	Model             string
	Reference         string
	Demands           string
	Source            string
	Reused            []int
	Pieces            []string `json:",omitempty"`
	Candidate         string
	Delivery          string
	Policy            string        `json:",omitempty"`
	Client            string        `json:",omitempty"`
	Layers            []composition `json:",omitempty"`
	Image             string
	Text              string `json:",omitempty"`
	Room              uint64 `json:",omitempty"`
	Linked            string `json:",omitempty"`
	Symbol            string `json:",omitempty"`
	Platform          string `json:",omitempty"`
	Bytes             int
	Files             int
	Hits              int
	Steps             int
	Replayed          int
	Obligations       int `json:",omitempty"`
	ReusedObligations int `json:",omitempty"`
	ReusedSteps       int `json:",omitempty"`
}

type checked struct {
	key       [32]byte
	exports   *delta
	steps     int
	image     []byte
	layout    *imageLayout
	universal bool
}

const (
	modelFiles = 5
	pieceRole  = 8
	mostPieces = 48
	noRole     = -1
)

type judgment struct {
	layout bool
	model  string
	steps  int
}

type judgments struct {
	keys    [4096][32]byte
	entries map[[32]byte]judgment
	next    int
}

func (q request) localKey(files []object) [32]byte {
	identity := struct {
		Symbol string
		Image  string
		Policy bool
		Pieces int
		Proofs []string
	}{
		Symbol: q.Linked.Symbol,
		Image:  q.Image.SHA256,
		Policy: q.Policy != nil,
		Pieces: len(q.Pieces),
		Proofs: make([]string, len(files)),
	}
	for i, file := range files {
		identity.Proofs[i] = file.SHA256
	}
	payload, err := json.Marshal(identity)
	must(err)
	return sha256.Sum256(payload)
}

func (j *judgments) add(key [32]byte, r receipt) {
	if j.entries == nil {
		j.entries = make(map[[32]byte]judgment)
	}
	if len(j.entries) == len(j.keys) {
		delete(j.entries, j.keys[j.next])
	}
	j.entries[key] = judgment{r.Layout, r.Model, r.Steps}
	j.keys[j.next] = key
	j.next = (j.next + 1) % len(j.keys)
}

type revision struct {
	admitted frozen
	proofs   *obligations
	bytes    int
}

type session struct {
	revisions bool
	history   []revision
	linked    judgments
	model     []*checked
	recent    []*checked
	scratch   tables
}

func (s *session) previous(admitted frozen) *obligations {
	for _, r := range s.history {
		if r.admitted.equal(admitted) {
			return r.proofs
		}
	}
	if len(s.history) > 0 {
		return s.history[0].proofs
	}
	return nil
}

func (s *session) rememberRevision(admitted frozen, proofs *obligations) {
	if proofs == nil {
		s.history = nil
		return
	}
	size := proofs.source + proofs.size + 128*(len(proofs.signature)+len(proofs.types))
	size += 48*cap(admitted.nodes) + 8*cap(admitted.ends)
	for _, n := range admitted.nodes {
		size += len(n.name)
	}
	budget := 48<<20 - size
	if budget < 0 {
		s.history = nil
		return
	}
	next := []revision{{admitted, proofs, size}}
	for _, r := range s.history {
		if len(next) == 8 {
			break
		}
		if r.bytes <= budget && !r.admitted.equal(admitted) {
			next = append(next, r)
			budget -= r.bytes
		}
	}
	s.history = next
}

func init() { deliveryCommand = receive }

func loopAlignment(image []byte) uint32 {
	power := 4
	for pc := 0; pc+4 <= len(image); pc += 4 {
		word := binary.LittleEndian.Uint32(image[pc:])
		var delta int
		switch {
		case word&0xff000010 == 0x54000000:
			delta = int(int32(word<<8)>>13) * 4
		case word&0xfc000000 == 0x14000000:
			delta = int(int32(word<<6)>>6) * 4
		default:
			continue
		}
		target := pc + delta
		if target >= 0 && target < pc {
			if width := bits.Len(uint(pc ^ target)); width <= 6 && width > power {
				power = width
			}
		}
	}
	return uint32(power)
}

func receive(args []string) {
	if len(args) == 3 && args[0] == "--object" {
		need(linkedName(args[2]), "invalid symbol name")
		data, err := io.ReadAll(io.LimitReader(os.Stdin, 1<<20))
		must(err)
		need(len(data) > 0 && len(data)%4 == 0 && len(data) < 1<<20, "invalid image")
		code := exportCode{name: args[2], body: data}
		power := loopAlignment(data)
		var obj []byte
		switch args[1] {
		case "macos":
			obj = code.machObjectWithAlignment(power)
		case "linux":
			obj = code.elfObjectWithAlignment(power)
		default:
			panic(Bad{"expected macos or linux"})
		}
		_, err = os.Stdout.Write(obj)
		must(err)
		return
	}
	need(len(args) == 1, "expected one request file, --serve or --revisions")
	s := new(session)
	enc := json.NewEncoder(os.Stdout)
	if args[0] == "--serve" || args[0] == "--revisions" {
		s.revisions = args[0] == "--revisions"
		lines := bufio.NewScanner(os.Stdin)
		lines.Buffer(nil, 1<<20)
		for lines.Scan() {
			line := lines.Bytes()
			var reply receipt
			if raw, ok := bytes.CutPrefix(line, []byte("prepare ")); ok {
				reply = s.prepare(raw)
			} else {
				reply = s.verify(line)
			}
			if err := enc.Encode(reply); err != nil {
				panic(err)
			}
		}
		if err := lines.Err(); err != nil {
			panic(err)
		}
		return
	}
	data, err := os.ReadFile(args[0])
	need(err == nil, "cannot read request")
	need(os.Chdir(filepath.Dir(args[0])) == nil, "cannot enter request directory")
	r := s.verify(data)
	if err := enc.Encode(r); err != nil {
		panic(err)
	}
	if !r.OK {
		os.Exit(1)
	}
}

func (s *session) find(i int, key [32]byte) *checked {
	if i < len(s.model) && s.model[i].key == key {
		return s.model[i]
	}
	for idx, n := range s.recent {
		if n.key == key {
			copy(s.recent[1:idx+1], s.recent[:idx])
			s.recent[0] = n
			return n
		}
	}
	return nil
}

func (s *session) remember(i int, n *checked) {
	if i < modelFiles {
		s.model = append(s.model[:i], n)
		s.history = nil
		return
	}
	if len(s.recent) >= 24+2*mostPieces {
		s.recent = s.recent[:23+2*mostPieces]
	}
	s.recent = append(s.recent, nil)
	copy(s.recent[1:], s.recent)
	s.recent[0] = n
}

func (n *checked) approved(st *state, role int, parents []*delta) []byte {
	d := n.exports
	switch role {
	case 2:
		for _, name := range []string{"conforms", "certified", "invocation"} {
			_, defined := d.defs[name]
			need(defined, "missing target relation "+name)
		}
	case 5:
		for _, name := range []string{"admitted", "expected", "request"} {
			_, defined := d.defs[name]
			need(defined, "missing reference definition "+name)
		}
	case 6:
		for _, name := range []string{"possible", "definition_ok", "safe_steps", "laws", "guaranteed", "offered"} {
			_, defined := d.defs[name]
			need(defined, "missing obligation definition "+name)
		}
		if room, ok := d.defs["linux_room"]; ok {
			_, present := d.defs["prologue"]
			need(present, "missing Linux entry")
			size, ok := cnum(thaw(room)[0])
			need(ok && size.Sign() > 0 && size.BitLen() <= 32, "invalid Linux room")
			start := byteList("prologue")
			need(len(start) == 20, "unexpected Linux prologue")
			return binary.LittleEndian.AppendUint32(start, uint32(size.Uint64()))
		}
	case 7:
		need(len(st.proved) == 1 && st.proved[0].label == "source_valid", "expected the source theorem")
		editApp(thaw(st.proved[0].concl)[0], "definition_ok", 0)
	case 8:
		need(len(st.proved) == 1 && st.proved[0].label == "exact_image", "expected one image theorem")
		if layoutClaim(st.proved[0].concl, "request") {
			n.layout = readLayout(d, parents[:modelFiles])
			return nil
		}
		_, defined := d.defs["body"]
		need(defined, "missing local image")
		return byteList("body")
	case 9:
		need(len(st.proved) == 1, "expected one delivery theorem")
		n.universal = layoutClaim(st.proved[0].concl, "guaranteed")
		label := "delivered"
		if n.universal {
			label = "delivered_layout"
		}
		need(st.proved[0].label == label, "expected the delivery theorem")
	case 10:
		_, present := d.defs["policy"]
		need(present, "missing client policy")
	case 11:
		need(len(st.proved) == 1 && st.proved[0].label == "applies", "expected the client theorem")
		term := editApp(thaw(st.proved[0].concl)[0], "policy", 1)[0]
		editApp(term, "body", 0)
	default:
		if role >= 12 {
			level := fmt.Sprint((role-12)/3 + 1)
			switch (role - 12) % 3 {
			case 0:
				_, ok := d.defs["policy"+level]
				need(ok, "missing public contract "+level)
			case 1:
				_, ok := d.defs["front"+level]
				need(ok, "missing caller image "+level)
				need(len(st.proved) == 1 && st.proved[0].label == "transforms"+level, "expected the caller theorem")
				term, count := editAll(thaw(st.proved[0].concl)[0])
				need(count == 1, "expected one quantified target image")
				implication := editApp(term, "==>", 2)
				previous := "policy"
				if role > 13 {
					previous += fmt.Sprint((role - 13) / 3)
				}
				editBound(editApp(implication[0], previous, 1)[0], 0)
				linked := editApp(implication[1], "policy"+level, 1)[0]
				joined := editApp(linked, "join", 2)
				editApp(joined[0], "front"+level, 0)
				editBound(joined[1], 0)
				return byteList("front" + level)
			case 2:
				_, ok := d.defs["image"+level]
				need(ok, "missing composed image "+level)
				need(len(st.proved) == 1 && st.proved[0].label == "assembled"+level, "expected the linked theorem")
				term := editApp(thaw(st.proved[0].concl)[0], "policy"+level, 1)[0]
				editApp(term, "image"+level, 0)
				return byteList("image" + level)
			}
		}
	}
	return nil
}

func dependencies[T any](nodes []T, pieces int) []T {
	n := len(nodes)
	if n >= pieceRole && n <= pieceRole+pieces {
		return append(nodes[:6:6], nodes[pieceRole:]...)
	}
	n -= pieces
	at := func(i int) T {
		if i >= pieceRole {
			i += pieces
		}
		return nodes[i]
	}
	switch {
	case n == 10 || (n >= 12 && n%3 == 0):
		return nodes[:5]
	case n >= 12 && n%3 == 1:
		previous := n - 4
		if n == 13 {
			previous = 10
		}
		return append(nodes[:5:5], at(previous), at(n-1))
	default:
		return nodes
	}
}

func (s *session) replay(files []object, r *receipt) (nodes []*checked) {
	var parts []*delta
	var keys [][32]byte
	defer s.scratch.release()
	pieces := 0
	for i, file := range files {
		if file.Piece {
			need(i == pieceRole+pieces && pieces < mostPieces, "misplaced proof piece")
			pieces++
		}
	}
	for i, file := range files {
		parents := dependencies(parts, pieces)
		h, err := hex.DecodeString(file.SHA256)
		need(err == nil && len(h) == 32 && hex.EncodeToString(h) == file.SHA256, "invalid proof digest")
		role := i
		payload := append([]byte("pel-arm64-reference-1"), byte(i))
		if i >= pieceRole {
			role -= pieces
			if file.Piece {
				role = noRole
			}
			payload = append(payload, byte(role+1))
		}
		for _, prev := range dependencies(keys, pieces) {
			payload = append(payload, prev[:]...)
		}
		key := sha256.Sum256(append(payload, h...))
		keys = append(keys, key)
		if i == 4 {
			r.Model = hex.EncodeToString(key[:])
		}
		n := s.find(i, key)
		if n != nil {
			r.Hits++
			r.Reused = append(r.Reused, i)
		} else {
			st := &state{axioms: map[string]bool{}, tables: s.scratch}
			var partial reuse
			var admitted frozen
			if s.revisions && role == pieceRole {
				admitted = parents[modelFiles].defs["admitted"]
				partial.old = s.previous(admitted)
				partial.sequence = true
				st.digest = file.SHA256
				st.reuse = &partial
			}
			exports, steps, _, hash := readDelta(file.Path, parents, st)
			need(hash == file.SHA256, "wrong proof digest for "+file.Path)
			n = &checked{key: key, exports: exports, steps: steps}
			n.image = n.approved(st, role, parents)
			s.scratch = st.tables
			s.remember(i, n)
			if st.reuse != nil {
				s.rememberRevision(admitted, partial.next)
				r.Obligations += partial.count
				r.ReusedObligations += partial.hits
				r.ReusedSteps += partial.saved
			}
			r.Replayed += steps - partial.saved
		}
		parts = append(parts, n.exports)
		r.Files++
		r.Steps += n.steps
		nodes = append(nodes, n)
	}
	return
}

func decode(line []byte, out any) {
	dec := json.NewDecoder(bytes.NewReader(line))
	dec.DisallowUnknownFields()
	need(dec.Decode(out) == nil && dec.Decode(new(any)) == io.EOF, "invalid request")
}

func failure(r *receipt) {
	if e := recover(); e != nil {
		cur = nil
		r.OK = false
		r.Error = fmt.Sprint(e)
		if bad, ok := e.(Bad); ok {
			r.Error = bad.why
		}
	}
}

func marked(files []object) (n int) {
	for _, file := range files {
		if file.Piece {
			n++
		}
	}
	return
}

func (s *session) prepare(line []byte) (r receipt) {
	defer failure(&r)
	var files []object
	decode(line, &files)
	count := len(files) - marked(files)
	need(count >= 5 && count <= 9, "expected a proof prefix through the model, source or candidate")
	s.replay(files, &r)
	r.Prepared = true
	return
}

func (s *session) verify(line []byte) (r receipt) {
	defer failure(&r)
	var q request
	decode(line, &q)
	need(len(q.Model) == 5, "expected five approved model proofs")
	data, err := os.ReadFile(q.Image.Path)
	need(err == nil && len(data) > 0 && len(data)%4 == 0 && len(data) < 1<<20, "invalid image")
	r.Image = fmt.Sprintf("%x", sha256.Sum256(data))
	need(r.Image == q.Image.SHA256, "wrong image digest")
	r.Reference, r.Candidate = q.Reference.SHA256, q.Candidate.SHA256
	r.Demands, r.Source = q.Demands.SHA256, q.Source.SHA256
	r.Delivery = q.Delivery.SHA256
	files := append(q.Model, q.Reference, q.Demands, q.Source)
	for _, x := range q.Pieces {
		x.Piece = true
		files = append(files, x)
		r.Pieces = append(r.Pieces, x.SHA256)
	}
	files = append(files, q.Candidate, q.Delivery)
	need((q.Policy == nil) == (q.Client == nil), "a policy and its proof must be supplied together")
	if q.Policy != nil {
		files = append(files, *q.Policy, *q.Client)
		r.Policy, r.Client = q.Policy.SHA256, q.Client.SHA256
	}
	need(len(q.Layers) <= 8 && (len(q.Layers) == 0 || q.Client != nil), "invalid linked proof chain")
	for _, x := range q.Layers {
		files = append(files, x.Policy, x.Caller, x.Assembly)
		r.Layers = append(r.Layers, composition{x.Policy.SHA256, x.Caller.SHA256, x.Assembly.SHA256, 0})
	}
	need(marked(files) == len(q.Pieces), "misplaced proof piece")
	if q.Linked != nil && q.Linked.Process {
		need(q.Policy == nil && len(q.Layers) == 0, "a process needs a direct execution proof")
	}
	eligible := q.Linked != nil && !q.Linked.Process && len(q.Layers) == 0 && (q.Policy != nil || s.revisions)
	var key [32]byte
	if eligible {
		key = q.localKey(files)
		if prior, ok := s.linked.entries[key]; ok {
			r.Retained = true
			r.Layout, r.Model, r.Steps = prior.layout, prior.model, prior.steps
			r.Hits, r.Files = len(files), len(files)
			for i := range files {
				r.Reused = append(r.Reused, i)
			}
		}
	}
	var declaration []byte
	if !r.Retained {
		declaration = s.checkImage(q, files, data, &r)
	}
	if q.Linked != nil {
		l := q.Linked
		need(linkedName(l.Symbol), "invalid symbol name")
		executable, err := os.ReadFile(l.Path)
		must(err)
		r.Linked = fmt.Sprintf("%x", sha256.Sum256(executable))
		need(r.Linked == l.SHA256, "wrong executable digest")
		r.Symbol = l.Symbol
		r.Platform = checkLinkedImage(executable, []exportCode{{name: l.Symbol, body: data}}, nil)
		if l.Process {
			r.Text, r.Room = checkProcess(executable, data, declaration, l.Symbol)
		}
	}
	if eligible && !r.Retained {
		s.linked.add(key, r)
	}
	r.OK = true
	r.Bytes = len(data)
	return
}

func (s *session) checkImage(q request, files []object, data []byte, r *receipt) []byte {
	var image, declaration []byte
	for i, n := range s.replay(files, r) {
		if files[i].Piece {
			continue
		}
		if i >= pieceRole {
			i -= len(q.Pieces)
		}
		if i == 6 {
			declaration = n.image
		} else if i == 8 {
			image = n.image
			if n.layout != nil {
				need(q.Policy == nil && len(q.Layers) == 0 && (q.Linked == nil || !q.Linked.Process), "layouts require a direct execution proof")
				need(n.layout.matches(data), "the submitted bytes differ from the proved image")
				r.Layout = true
				image = data
			}
		} else if i == 9 {
			need(n.universal == r.Layout, "inconsistent image and delivery claims")
		} else if i >= 12 && i%3 == 1 {
			need(len(n.image) > 0 && len(n.image)%4 == 0 && len(n.image)+len(image) <= len(data), "invalid caller size")
			image = append(n.image[:len(n.image):len(n.image)], image...)
		} else if i >= 12 && i%3 == 2 {
			need(bytes.Equal(n.image, image), "mismatched components in the linked image")
			r.Layers[(i-12)/3].Bytes = len(image)
		}
	}
	need(bytes.Equal(image, data), "the submitted bytes differ from the proved image")
	return declaration
}

func checkProcess(file, body, declaration []byte, name string) (string, uint64) {
	const base, start, text, room = 0x400000, 4096, 4120, 0x10000000
	need(len(declaration) == 24, "expected the Linux process premises")
	size := uint64(binary.LittleEndian.Uint32(declaration[20:]))
	end := uint64(text + len(body))
	need(size != 0 && base+end <= room && end <= uint64(len(file)), "invalid process extent")
	var header bytes.Buffer
	order := binary.LittleEndian
	head := elf.Header64{
		Type: uint16(elf.ET_EXEC), Machine: uint16(elf.EM_AARCH64), Version: 1,
		Entry: base + start, Phoff: 64, Shoff: (end + 7) &^ 7, Ehsize: 64,
		Phentsize: 56, Phnum: 3, Shentsize: 64, Shnum: 5, Shstrndx: 4,
	}
	copy(head.Ident[:], "\x7fELF\x02\x01\x01")
	must(binary.Write(&header, order, head))
	for _, p := range []elf.Prog64{
		{Type: uint32(elf.PT_LOAD), Flags: 5, Vaddr: base, Paddr: base, Filesz: end, Memsz: end, Align: 65536},
		{Type: uint32(elf.PT_GNU_STACK), Flags: 6, Align: 16},
		{Type: uint32(elf.PT_LOAD), Flags: 6, Vaddr: room, Paddr: room, Memsz: size, Align: 65536},
	} {
		must(binary.Write(&header, order, p))
	}
	header.Write(make([]byte, start-header.Len()))
	need(bytes.Equal(file[:start], header.Bytes()), "unexpected Linux entry or loading instructions")
	need(bytes.Equal(file[start:start+20], declaration[:20]) && order.Uint32(file[start+20:text]) == 0xd4000001, "unproved Linux entry")
	need(bytes.Equal(file[text:end], body), "unproved Linux body")
	f, err := elf.NewFile(bytes.NewReader(file))
	must(err)
	symbols, err := f.Symbols()
	must(err)
	for _, s := range symbols {
		if s.Name == name {
			need(s.Value == base+text && s.Size == uint64(len(body)), "wrong placement after Linux entry")
		}
	}
	return fmt.Sprintf("%x", sha256.Sum256(file[start:end])), size
}
