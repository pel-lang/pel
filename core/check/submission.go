package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"unicode/utf8"
)

const format = "pel-arm64-1"

type judgment struct {
	Format       string
	Target       string
	Policy       string
	Predicate    string
	Claim        string
	Evidence     string         `json:",omitempty"`
	Image        string         `json:",omitempty"`
	Linked       string         `json:",omitempty"`
	Symbol       string         `json:",omitempty"`
	FirstSymbol  string         `json:",omitempty"`
	SecondSymbol string         `json:",omitempty"`
	Split        int            `json:",omitempty"`
	Regions      []linkedRegion `json:",omitempty"`
	Platform     string         `json:",omitempty"`
	Bytes        int            `json:",omitempty"`
	Files        int
	Steps        int
	Accepted     bool
}

func sequenceID(role string, hashes []string) string {
	h := sha256.New()
	fmt.Fprintf(h, "%s %s\n", format, role)
	for _, digest := range hashes {
		fmt.Fprintln(h, digest)
	}
	return hex.EncodeToString(h.Sum(nil))
}

func regular(path string, limit int64) {
	f, err := os.Lstat(path)
	must(err)
	need(f.Mode().IsRegular() && f.Size() > 0 && f.Size() <= limit, "invalid submission file "+path)
}

func init() { deliveryCommand = submission }

func packageSize(dir string) int {
	f, err := os.Open(dir)
	must(err)
	defer f.Close()
	entries, err := f.Readdirnames(66)
	if err != io.EOF {
		must(err)
	}
	need(len(entries) >= 2 && len(entries) <= 65, "expected an image and one to 64 proof files")
	return len(entries) - 1
}

type derivation struct {
	delta  *delta
	digest string
	steps  int
}

type recipient struct {
	still   bool
	claim   judgment
	model   []derivation
	last    []derivation
	scratch tables
}

func (a *recipient) replay(path string, parts []*delta) (derivation, []labelled) {
	regular(path, 1<<30)
	st := &state{axioms: map[string]bool{}, tables: a.scratch}
	d, steps, _, sum := readDelta(path, parts, st)
	checkLogic()
	a.scratch = st.tables
	return derivation{d, sum, steps}, st.proved
}

func selectClaim(dir string, prior *recipient) (*recipient, int) {
	a := new(recipient)
	r := judgment{Format: format}
	var parts []*delta
	var sums []string
	hits := 0
	defer a.scratch.release()
	for i, file := range []string{"base", "arm", "machine", "policy"} {
		path := filepath.Join(dir, file+".holproof")
		var proof derivation
		if prior != nil && hits == i && proofHash(path) == prior.model[i].digest {
			proof = prior.model[i]
			hits++
		} else {
			var exported []labelled
			proof, exported = a.replay(path, parts)
			need(len(exported) == 0, "unexpected theorem export in claim")
		}
		a.model = append(a.model, proof)
		parts = append(parts, proof.delta)
		r.Steps += proof.steps
		sums = append(sums, proof.digest)
	}
	r.Files = len(a.model)
	enter(parts)
	path := filepath.Join(dir, "predicate")
	regular(path, 256)
	name, err := os.ReadFile(path)
	must(err)
	need(len(name) > 1 && name[len(name)-1] == '\n' && symbolName.Match(name[:len(name)-1]), "invalid predicate name")
	r.Predicate = string(name[:len(name)-1])
	_, present := a.model[3].delta.defs[r.Predicate]
	need(present && consts[r.Predicate] == fun(ta("bytes"), BOOL), "expected a local predicate on byte strings")
	r.Target = sequenceID("target", sums[:3])
	r.Policy = sums[3]
	r.Claim = sequenceID("claim", []string{r.Target, r.Policy, r.Predicate})

	a.claim = r
	if prior != nil && hits == len(parts) && prior.claim.Claim == r.Claim {
		a.last = prior.last
	}
	return a, hits
}

func proofHash(path string) string {
	regular(path, 1<<30)
	file, err := os.Open(path)
	must(err)
	defer file.Close()
	h := sha256.New()
	_, err = io.Copy(h, file)
	must(err)
	return hex.EncodeToString(h.Sum(nil))
}

type intervalRequest struct {
	program string
	first   string
	second  string
	split   int
}

func parseInterval(fields []string) *intervalRequest {
	first, second := fields[1], fields[2]
	need(symbolName.MatchString(first) && symbolName.MatchString(second) && first != second, "expected distinct valid symbols")
	split, ok := plainNum(fields[3])
	need(ok && split > 0 && split < 1<<20 && split%4 == 0, "expected a positive aligned split in canonical decimal")
	return &intervalRequest{fields[0], first, second, split}
}

func (i *intervalRequest) match(r *judgment, image []byte) {
	split := i.split
	need(split < len(image), "interval split must be inside the proved image")
	data, err := os.ReadFile(i.program)
	must(err)
	platform, locations := linkedLocations(data, []exportCode{
		{name: i.first, body: image[:split]},
		{name: i.second, body: image[split:]},
	}, nil)
	a, b := locations[0], locations[1]
	need(b.address >= a.address && b.address-a.address == uint64(split) &&
		b.offset >= a.offset && b.offset-a.offset == uint64(split),
		"linked symbols do not form the selected interval")
	r.Linked = fmt.Sprintf("%x", sha256.Sum256(data))
	r.Platform = platform
	r.FirstSymbol = i.first
	r.SecondSymbol = i.second
	r.Split = split
}

type linkedRegion struct {
	Symbol string
	Offset uint32
	Bytes  uint32
}

type regionsRequest struct {
	program string
	names   []string
}

func parseRegions(program, selection string) *regionsRequest {
	names := strings.Split(selection, ",")
	need(len(names) <= 32, "expected one to 32 distinct valid symbols")
	seen := make(map[string]bool)
	for i, name := range names {
		symbol := strings.TrimPrefix(name, "@")
		need((i > 0 || name == symbol) && linkedName(symbol) && !seen[symbol], "expected one to 32 distinct valid symbols")
		seen[symbol] = true
	}
	return &regionsRequest{program, names}
}

func (s *regionsRequest) match(r *judgment, image []byte, still bool) {
	var codes []exportCode
	constants := make(map[string][]byte)
	var end uint64
	for i, name := range s.names {
		need(len(image) >= 8, "missing region header")
		offset := binary.LittleEndian.Uint32(image)
		size := binary.LittleEndian.Uint32(image[4:])
		image = image[8:]
		need(i > 0 || offset == 0, "first region must start at zero")
		need(offset%4 == 0 && uint64(offset) >= end, "expected aligned, ordered, nonoverlapping regions")
		need(size > 0 && size%4 == 0 && uint64(size) <= uint64(len(image)), "invalid region length")
		if strings.HasPrefix(name, "@") {
			constants[name] = image[:size]
		} else {
			if still {
				checkStill(image[:size])
			}
			codes = append(codes, exportCode{name: name, body: image[:size]})
		}
		r.Regions = append(r.Regions, linkedRegion{name, offset, size})
		end = uint64(offset) + uint64(size)
		image = image[size:]
	}
	need(len(image) == 0, "unexpected bytes after selected regions")
	data, err := os.ReadFile(s.program)
	must(err)
	platform, locations := linkedLocations(data, codes, nil)
	base := locations[0].address
	var lookup func(exportCode) uint64
	if len(constants) > 0 {
		lookup = constantReader(data, platform)
	}
	for _, region := range r.Regions {
		var address uint64
		if body, ok := constants[region.Symbol]; ok {
			address = lookup(exportCode{name: region.Symbol[1:], body: body})
		} else {
			address = locations[0].address
			locations = locations[1:]
		}
		need(address >= base && address-base == uint64(region.Offset),
			"linked region offset differs for "+region.Symbol)
	}
	r.Linked = fmt.Sprintf("%x", sha256.Sum256(data))
	r.Platform = platform
}

type candidate struct {
	interval   *intervalRequest
	regions    *regionsRequest
	Profile    string
	Claim      string
	Executable string
	Linked     string
	Symbol     string
	Package    string
	Image      string
	Evidence   string
}

type response struct {
	Result      judgment
	ReusedFiles int
	ReusedSteps int
	Error       string
}

func (a *recipient) verify(q candidate, opt []string, hits int) response {
	defer a.scratch.release()
	r := a.claim
	count := packageSize(q.Package)
	body := filepath.Join(q.Package, "body.bin")
	regular(body, (1<<20)-1)
	image, err := os.ReadFile(body)
	must(err)
	need(len(image) > 0 && len(image)%4 == 0 && len(image) < 1<<20, "invalid executable image")
	if a.still && q.regions == nil {
		checkStill(image)
	}

	r.Image = fmt.Sprintf("%x", sha256.Sum256(image))
	if q.Image != "" {
		need(q.Image == r.Image, "wrong requested image")
	}
	if len(opt) == 2 {
		wanted, err := os.ReadFile(opt[1])
		must(err)
		need(bytes.Equal(image, wanted), "wrong requested image")
	}
	reply := response{ReusedFiles: hits}
	var parts []*delta
	for i, d := range a.model {
		parts = append(parts, d.delta)
		if i < hits {
			reply.ReusedSteps += d.steps
		}
	}
	var sums []string
	var next []derivation
	var final []labelled
	prefix := true
	for i := 0; i < count; i++ {
		path := filepath.Join(q.Package, fmt.Sprintf("%03d.holproof", i))
		var proof derivation
		if prefix && i < count-1 && i < len(a.last) && proofHash(path) == a.last[i].digest {
			proof = a.last[i]
			reply.ReusedFiles++
			reply.ReusedSteps += proof.steps
		} else {
			prefix = false
			proof, final = a.replay(path, parts)
		}
		if i < count-1 {
			next = append(next, proof)
		}
		parts = append(parts, proof.delta)
		sums = append(sums, proof.digest)
		r.Files++
		r.Steps += proof.steps
	}
	r.Evidence = sequenceID("evidence", sums)
	if q.Evidence != "" {
		need(q.Evidence == r.Evidence, "wrong requested evidence")
	}
	need(len(final) == 1, "expected a single final theorem")
	ty := ta("bytes")
	head, terms := stripApp(thaw(final[0].concl)[0])
	need(head == mkConst(r.Predicate, fun(ty, BOOL)) && len(terms) == 1, "wrong final predicate")
	witness := items[terms[0]]
	need(witness.kind == 'c' && consts[witness.name] == ty, "expected an image constant")
	local := false
	for _, part := range parts[len(a.model):] {
		if _, ok := part.defs[witness.name]; ok {
			local = true
		}
	}
	need(local, "the proof must define its image")
	need(bytes.Equal(byteList(witness.name), image), "the submitted image differs from the proved image")
	if q.Linked != "" {
		opt = []string{"--linked", q.Executable, q.Symbol}
	}
	if q.regions != nil {
		q.regions.match(&r, image, a.still)
	} else if q.interval != nil {
		q.interval.match(&r, image)
	} else if len(opt) == 3 {
		need(linkedName(opt[2]), "invalid symbol name")
		data, err := os.ReadFile(opt[1])
		must(err)
		r.Linked = fmt.Sprintf("%x", sha256.Sum256(data))
		need(q.Linked == "" || q.Linked == r.Linked, "wrong requested executable")
		r.Symbol = opt[2]
		r.Platform = checkLinkedImage(data, []exportCode{{name: r.Symbol, body: image}}, nil)
	}

	r.Bytes = len(image)
	r.Accepted = true
	reply.Result = r
	a.last = next
	return reply
}

func decodeRequest(line []byte, batch bool) candidate {
	need(utf8.Valid(line), "invalid request encoding")
	dec := json.NewDecoder(bytes.NewReader(line))
	var q candidate
	fields := map[string]*string{
		"Package": &q.Package, "Image": &q.Image, "Evidence": &q.Evidence,
		"Executable": &q.Executable, "Symbol": &q.Symbol, "Linked": &q.Linked,
	}
	digests := []*string{&q.Image, &q.Evidence}
	if batch {
		fields["Profile"] = &q.Profile
		fields["Claim"] = &q.Claim
		digests = append(digests, &q.Claim)
	}
	token, err := dec.Token()
	need(err == nil && token == json.Delim('{'), "expected a request object")
	for dec.More() {
		key, err := dec.Token()
		name, ok := key.(string)
		dest := fields[name]
		need(err == nil && ok && dest != nil && *dest == "" && dec.Decode(dest) == nil && *dest != "", "invalid request fields")
	}
	token, err = dec.Token()
	need(err == nil && token == json.Delim('}') && dec.Decode(new(any)) == io.EOF, "invalid request")
	need(q.Package != "" && (!batch || q.Profile != ""), "invalid request fields")
	if q.Linked != "" || q.Executable != "" || q.Symbol != "" {
		need(q.Executable != "" && q.Symbol != "", "invalid request fields")
		digests = append(digests, &q.Linked)
	}
	for _, v := range digests {
		b, err := hex.DecodeString(*v)
		need(err == nil && len(b) == sha256.Size && hex.EncodeToString(b) == *v, "invalid digest")
	}
	return q
}

type session struct {
	still   bool
	batch   bool
	current *recipient
}

func (s *session) request(line []byte) (reply response) {
	defer func() {
		if e := recover(); e != nil {
			why := fmt.Sprint(e)
			if bad, ok := e.(Bad); ok {
				why = bad.why
			}
			reject := judgment{Format: format}
			if !s.batch {
				reject = s.current.claim
			}
			reply = response{Result: reject, Error: why}
		}
	}()
	q := decodeRequest(line, s.batch)
	if !s.batch {
		return s.current.verify(q, nil, len(s.current.model))
	}
	a, hits := selectClaim(q.Profile, s.current)
	need(q.Claim == a.claim.Claim, "the target or policy differs from the selected claim")
	a.still = s.still
	reply = a.verify(q, nil, hits)
	s.current = a
	return reply
}

func readRequest(in *bufio.Reader) ([]byte, bool) {
	line, err := in.ReadSlice('\n')
	if err == io.EOF && len(line) == 0 {
		return nil, false
	}
	for err == bufio.ErrBufferFull {
		_, err = in.ReadSlice('\n')
		line = nil
	}
	if err != io.EOF {
		must(err)
	}
	return line, true
}

func submission(args []string) {
	const usage = "pel-accept --identify CLAIM or [--still] --verify CLAIM ID PACKAGE [--image FILE | --linked EXECUTABLE SYMBOL | --interval PROGRAM FIRST SECOND SPLIT | --regions PROGRAM NAME1,NAME2,...] or --serve CLAIM ID or --batch"
	if len(args) == 1 && args[0] == "--help" {
		fmt.Println(usage)
		return
	}
	still := len(args) > 1 && args[0] == "--still"
	if still {
		args = args[1:]
	}
	enc := json.NewEncoder(os.Stdout)
	worker := session{still: still, batch: len(args) == 1 && args[0] == "--batch"}
	if !worker.batch {
		identify := len(args) == 2 && args[0] == "--identify"
		live := len(args) == 3 && args[0] == "--serve"
		verify := len(args) >= 4 && args[0] == "--verify"
		interval := len(args) == 9 && args[4] == "--interval"
		regions := len(args) == 7 && args[4] == "--regions"
		options := interval || regions || len(args) == 4 || len(args) == 6 && args[4] == "--image" || len(args) == 7 && args[4] == "--linked"
		need(identify && !still || live || verify && options, usage)
		var q candidate
		if interval {
			q.interval = parseInterval(args[5:])
		}
		if regions {
			q.regions = parseRegions(args[5], args[6])
		}
		a, _ := selectClaim(args[1], nil)
		a.still = still
		if !identify {
			need(args[2] == a.claim.Claim, "the target or policy differs from the selected claim")
		}
		if verify {
			q.Package = args[3]
			out := a.verify(q, args[4:], 0)
			must(enc.Encode(out.Result))
			return
		}
		must(enc.Encode(a.claim))
		if identify {
			return
		}
		worker.current = a
	}
	input := bufio.NewReaderSize(os.Stdin, 1<<16)
	for {
		line, ok := readRequest(input)
		if !ok {
			return
		}
		must(enc.Encode(worker.request(line)))
	}
}
