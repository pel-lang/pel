package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
)

const format = "pel-arm64-1"

type judgment struct {
	Format    string
	Target    string
	Policy    string
	Predicate string
	Claim     string
	Evidence  string `json:",omitempty"`
	Image     string `json:",omitempty"`
	Linked    string `json:",omitempty"`
	Symbol    string `json:",omitempty"`
	Platform  string `json:",omitempty"`
	Bytes     int    `json:",omitempty"`
	Files     int
	Steps     int
	Accepted  bool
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
	claim   judgment
	model   []*delta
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

func selectClaim(dir string) *recipient {
	a := new(recipient)
	r := judgment{Format: format}
	var sums []string
	defer a.scratch.release()
	for _, file := range []string{"base", "arm", "machine", "policy"} {
		proof, exported := a.replay(filepath.Join(dir, file+".holproof"), a.model)
		need(len(exported) == 0, "unexpected theorem export in claim")
		a.model = append(a.model, proof.delta)
		r.Steps += proof.steps
		sums = append(sums, proof.digest)
	}
	r.Files = len(a.model)
	path := filepath.Join(dir, "predicate")
	regular(path, 256)
	name, err := os.ReadFile(path)
	must(err)
	need(len(name) > 1 && name[len(name)-1] == '\n' && symbolName.Match(name[:len(name)-1]), "invalid predicate name")
	r.Predicate = string(name[:len(name)-1])
	_, present := a.model[3].defs[r.Predicate]
	need(present && consts[r.Predicate] == fun(ta("bytes"), BOOL), "expected a local predicate on byte strings")
	r.Target = sequenceID("target", sums[:3])
	r.Policy = sums[3]
	r.Claim = sequenceID("claim", []string{r.Target, r.Policy, r.Predicate})

	a.claim = r
	return a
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

type candidate struct {
	Package  string
	Image    string
	Evidence string
}

type response struct {
	Result      judgment
	ReusedFiles int
	ReusedSteps int
	Error       string
}

func (a *recipient) verify(q candidate, opt []string) response {
	defer a.scratch.release()
	r := a.claim
	count := packageSize(q.Package)
	body := filepath.Join(q.Package, "body.bin")
	regular(body, (1<<20)-1)
	image, err := os.ReadFile(body)
	must(err)
	need(len(image) > 0 && len(image)%4 == 0 && len(image) < 1<<20, "invalid executable image")

	r.Image = fmt.Sprintf("%x", sha256.Sum256(image))
	if q.Image != "" {
		need(q.Image == r.Image, "wrong requested image")
	}
	if len(opt) == 2 {
		wanted, err := os.ReadFile(opt[1])
		must(err)
		need(bytes.Equal(image, wanted), "wrong requested image")
	}
	reply := response{ReusedFiles: r.Files, ReusedSteps: r.Steps}
	parts := append([]*delta{}, a.model...)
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
	if len(opt) == 3 {
		need(symbolName.MatchString(opt[2]), "invalid symbol name")
		data, err := os.ReadFile(opt[1])
		must(err)
		r.Linked = fmt.Sprintf("%x", sha256.Sum256(data))
		r.Symbol = opt[2]
		r.Platform = checkLinkedImage(data, []exportCode{{name: r.Symbol, body: image}}, nil)
	}

	r.Bytes = len(image)
	r.Accepted = true
	reply.Result = r
	a.last = next
	return reply
}

func (a *recipient) request(line []byte) (reply response) {
	defer func() {
		if e := recover(); e != nil {
			why := fmt.Sprint(e)
			if bad, ok := e.(Bad); ok {
				why = bad.why
			}
			reply = response{Result: a.claim, Error: why}
		}
	}()
	dec := json.NewDecoder(bytes.NewReader(line))
	dec.DisallowUnknownFields()
	var q candidate
	need(dec.Decode(&q) == nil && dec.Decode(new(any)) == io.EOF, "invalid request")
	need(q.Package != "" && len(q.Image) == 64 && len(q.Evidence) == 64, "expected Package, Image and Evidence")
	return a.verify(q, nil)
}

func submission(args []string) {
	const usage = "pel-accept --identify CLAIM or --verify CLAIM ID PACKAGE [--image FILE | --linked EXECUTABLE SYMBOL] or --serve CLAIM ID"
	if len(args) == 1 && args[0] == "--help" {
		fmt.Println(usage)
		return
	}
	identify := len(args) == 2 && args[0] == "--identify"
	live := len(args) == 3 && args[0] == "--serve"
	verify := len(args) >= 4 && args[0] == "--verify"
	options := len(args) == 4 || len(args) == 6 && args[4] == "--image" || len(args) == 7 && args[4] == "--linked"
	need(identify || live || verify && options, usage)
	a := selectClaim(args[1])
	enc := json.NewEncoder(os.Stdout)
	if !identify {
		need(args[2] == a.claim.Claim, "the target or policy differs from the selected claim")
	}
	if verify {
		out := a.verify(candidate{Package: args[3]}, args[4:])
		must(enc.Encode(out.Result))
		return
	}
	must(enc.Encode(a.claim))
	if live {
		lines := bufio.NewScanner(os.Stdin)
		for lines.Scan() {
			must(enc.Encode(a.request(lines.Bytes())))
		}
		must(lines.Err())
	}
}
