package main

import (
	"archive/zip"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

func init() { libraryCommand = verifyLibrary }

const libraryFormat = "pel-library-1"
const libraryABI = "arm64-split-u8-1"
const registerABI = "arm64-registers-1"
const pairABI = "arm64-results-1"
const stackABI = "arm64-stack-1"
const recordABI = "arm64-records-1"
const portableABI = "arm64-x86_64-registers-1"
const valuesABI = "arm64-values-1"
const portableValuesABI = "arm64-x86_64-values-1"

type libraryPolicy struct {
	Format  string            `json:"format"`
	ABI     string            `json:"abi"`
	Name    string            `json:"name"`
	Exports map[string]policy `json:"exports"`
	Values  *valueInterface   `json:"values,omitempty"`
}

type libraryResult struct {
	Verified       bool                    `json:"verified"`
	Format         string                  `json:"format"`
	ABI            string                  `json:"abi"`
	Name           string                  `json:"name"`
	Policy         string                  `json:"policy_sha256"`
	Exports        map[string]replayResult `json:"exports"`
	Code           map[string]string       `json:"body_sha256"`
	X86            map[string]string       `json:"x86_64_body_sha256,omitempty"`
	Files          map[string]string       `json:"files_sha256"`
	Linked         []map[string]string     `json:"linked,omitempty"`
	Representation string                  `json:"representation_sha256,omitempty"`
	Protocol       string                  `json:"protocol_export,omitempty"`
	Contracts      map[string]string       `json:"protocol_contracts_sha256,omitempty"`
	Values         string                  `json:"values_sha256,omitempty"`
}

func (p libraryPolicy) abi() string {
	abi := libraryABI
	dual := 0
	stack, pair := false, false
	for _, export := range p.Exports {
		if pairSignature(export.Result) {
			export.publicParameters()
			pair = true
		}
		if export.StackWords > 0 {
			export.publicParameters()
			stack = true
		}
		need((export.Format == portableFormat) == (export.X86 != ""), "x86-64 model differs from export format")
		if export.X86 != "" {
			dual++
		}
		need(export.Result == "" || export.Result == "i32" || pairSignature(export.Result), "unknown function result type")
		if export.Parameters != nil || export.Result != "" {
			export.Parameters.outputs()
			abi = registerABI
		}
	}
	if pair {
		need(dual == 0 && p.Values == nil && len(p.recordTypes()) == 0, "Result returns require ARM64 scalar or slice exports")
		return pairABI
	}
	if stack {
		need(dual == 0 && p.Values == nil && len(p.recordTypes()) == 0, "stack arguments require ARM64 scalar or slice exports")
		return stackABI
	}
	if len(p.recordTypes()) != 0 {
		need(dual == 0 && p.Values == nil, "owner records require ARM64")
		return recordABI
	}
	if dual > 0 {
		need(dual == len(p.Exports), "all exports must support the same architectures")
		abi = portableABI
	}
	if p.Values != nil {
		p.checkValues(dual > 0)
		if dual > 0 {
			return portableValuesABI
		}
		return valuesABI
	}
	return abi
}

func declarations(params *functionParameters, owners ...ownerRecord) (string, string) {
	return exportDeclarations("", params, owners, nil)
}

func exportDeclarations(library string, params *functionParameters, owners []ownerRecord, records []bufferRecord) (string, string) {
	if params == nil {
		return "const uint8_t *input, size_t length, uint8_t *out, size_t capacity", "input: *const u8, length: usize, out: *mut u8, capacity: usize"
	}
	if len(*params) == 0 {
		return "void", ""
	}
	var c, rust []string
	next, record, hidden := 0, 0, 0
	for i, ty := range *params {
		if i < next {
			continue
		}
		if record < len(records) && records[record].Parameter == i {
			r := records[record]
			c = append(c, fmt.Sprintf("%s *a%d", r.cType(library), r.Position))
			rust = append(rust, fmt.Sprintf("a%d: *mut %s", r.Position, r.rustType()))
			hidden += len(r.owners())
			next = i + 1 + len(r.owners())
			record++
			continue
		}
		if ty == "i32" {
			c = append(c, fmt.Sprintf("int32_t a%d", i-hidden))
			rust = append(rust, fmt.Sprintf("a%d: i32", i-hidden))
			continue
		}
		if ty == "usize" {
			name := fmt.Sprintf("a%d", i-hidden)
			for _, o := range owners {
				if o.Length != nil && *o.Length == i {
					name = o.Name + "_len"
				}
			}
			c = append(c, fmt.Sprintf("size_t %s", name))
			rust = append(rust, fmt.Sprintf("%s: usize", name))
			continue
		}
		qual, ptr := "const ", "const"
		if strings.HasPrefix(ty, "&mut ") {
			qual, ptr = "", "mut"
		}
		bits := 8
		if strings.HasSuffix(ty, "[u64]") {
			bits = 64
		}
		data, length := fmt.Sprintf("a%d", i-hidden), fmt.Sprintf("n%d", i-hidden)
		for _, o := range owners {
			if o.Storage == i {
				data, length = o.Name+"_data", o.Name+"_cap"
			}
		}
		c = append(c, fmt.Sprintf("%suint%d_t *%s, size_t %s", qual, bits, data, length))
		rust = append(rust, fmt.Sprintf("%s: *%s u%d, %s: usize", data, ptr, bits, length))
	}
	return strings.Join(c, ", "), strings.Join(rust, ", ")
}

func libraryOutputs(p libraryPolicy, codes, x86 []exportCode) map[string][]byte {
	name := p.Name
	var header, rust strings.Builder
	guard := "PEL_" + strings.ToUpper(name) + "_H"
	fmt.Fprintf(&header, "#ifndef %s\n#define %s\n#include <stddef.h>\n#include <stdint.h>\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n", guard, guard)
	if p.abi() == pairABI {
		kinds := map[string]bool{}
		for _, export := range p.Exports {
			if pairSignature(export.Result) {
				if source := sliceResult(*export.publicParameters(), export.Output); source != nil {
					if source.write {
						kinds["mut "+source.element] = true
					} else {
						kinds[source.element] = true
					}
				} else {
					kinds["result"] = true
				}
			}
		}
		for _, elem := range []string{"u8", "u64"} {
			if kinds[elem] {
				fmt.Fprintf(&header, "struct %s_slice_%s { const uint%s_t *data; size_t len; };\n", name, elem, elem[1:])
				fmt.Fprintf(&rust, "#[repr(C)]\n#[derive(Clone, Copy, Debug, Eq, PartialEq)]\npub struct PelSliceU%s { pub data: *const %s, pub len: usize }\n", elem[1:], elem)
			}
			if kinds["mut "+elem] {
				fmt.Fprintf(&header, "struct %s_slice_mut_%s { uint%s_t *data; size_t len; };\n", name, elem, elem[1:])
				fmt.Fprintf(&rust, "#[repr(C)]\n#[derive(Clone, Copy, Debug, Eq, PartialEq)]\npub struct PelSliceMutU%s { pub data: *mut %s, pub len: usize }\n", elem[1:], elem)
			}
		}
		if kinds["result"] {
			fmt.Fprintf(&header, "struct %s_result { uintptr_t payload; uintptr_t tag; };\n", name)
			rust.WriteString("#[repr(C)]\n#[derive(Clone, Copy, Debug, Eq, PartialEq)]\npub struct PelResult { pub payload: usize, pub tag: usize }\n")
		}
	}
	p.recordBindings(&header, &rust)
	p.valueBindings(&header, &rust)
	fmt.Fprintf(&rust, "#[link(name = \"%s\", kind = \"static\")]\nunsafe extern \"C\" {\n", name)
	for _, c := range codes {
		export := p.Exports[c.name]
		cParams, rustParams := exportDeclarations(name, export.publicParameters(), export.Owners, export.Records)
		cType, rustType := "size_t", "usize"
		if pairSignature(export.Result) {
			if source := sliceResult(*export.publicParameters(), export.Output); source != nil {
				cType, rustType = "struct "+name+"_slice_"+source.element, "PelSliceU"+source.element[1:]
				if source.write {
					cType, rustType = "struct "+name+"_slice_mut_"+source.element, "PelSliceMutU"+source.element[1:]
				}
			} else {
				cType, rustType = "struct "+name+"_result", "PelResult"
			}
		} else if export.Result == "i32" {
			cType, rustType = "int32_t", "i32"
		}
		if p.Values != nil {
			decl := p.valueDeclaration(strings.TrimPrefix(c.name, p.Name+"_"))
			cParams, rustParams = decl.cArgs, decl.rustArgs
			cType, rustType = decl.cReturn, decl.rustReturn
		}
		fmt.Fprintf(&header, "%s %s(%s);\n", cType, c.name, cParams)
		fmt.Fprintf(&rust, "    pub fn %s(%s) -> %s;\n", c.name, rustParams, rustType)
	}
	rust.WriteString("}\n")
	p.callbackBindings(&header, &rust)
	header.WriteString("#ifdef __cplusplus\n}\n#endif\n#endif\n")
	archive := "lib" + name + ".a"
	files := map[string][]byte{
		name + ".h": []byte(header.String()), name + ".rs": []byte(rust.String()),
		"macos-arm64/" + archive: libraryArchive(codes, true),
		"linux-arm64/" + archive: libraryArchive(codes, false),
	}
	if len(x86) > 0 {
		files["macos-x86_64/"+archive] = libraryArchive(x86, true)
		files["linux-x86_64/"+archive] = libraryArchive(x86, false)
	}
	return files
}

var libraryIdentifier = regexp.MustCompile(`^[a-z][a-z0-9_]{0,46}$`)

func validIdentifier(s string) bool {
	return libraryIdentifier.MatchString(s) && !strings.HasSuffix(s, "_") && !strings.Contains(s, "__")
}

func sameRepresentation(expected *string, got string) {
	if *expected == "" {
		*expected = got
	}
	need(got != "" && got == *expected, "mixed private representations in library")
}

type protocolCheck struct {
	anchor              string
	contracts, expected map[string]string
}

func signature(prefix string) string {
	m := newMeaning()
	var parts []string
	for _, suffix := range []string{"_requires", "_ensures"} {
		name := prefix + suffix
		definition(name)
		parts = append(parts, m.typ(consts[name]), m.formula(defs[name]))
	}
	return sum(encoded(append(parts, m.digest())))
}

func (c *protocolCheck) collect(library, symbol string, p policy) {
	if c.contracts == nil {
		c.contracts = map[string]string{}
	}
	c.contracts[symbol] = signature("pel_main")
	if p.Protocol == "" {
		return
	}
	need(c.anchor == "", "multiple protocol theorems in library")
	c.anchor, c.expected = symbol, map[string]string{}
	t := thaw(theorem("pel_protocol"))[0]
	head, args := stripApp(t)
	need(items[head].kind == 'c' && items[head].name == "public_protocol" && monoTerm(t) &&
		len(args) > 0 && len(args)%2 == 0, "expected a concrete public_protocol with pairs of contracts")
	for name := range independentDefinition("public_protocol").names {
		need(!strings.HasPrefix(name, "port_"), "public_protocol must take contracts as parameters")
	}
	for i := 0; i < len(args); i += 2 {
		a, b := items[args[i]], items[args[i+1]]
		prefix, ok := strings.CutSuffix(a.name, "_requires")
		need(a.kind == 'c' && b.kind == 'c' && ok && b.name == prefix+"_ensures", "invalid protocol argument pair")
		port := symbol
		if prefix != "pel_main" {
			export, ok := strings.CutPrefix(prefix, "port_")
			port = library + "_" + export
			need(ok && validIdentifier(export) && port != symbol, "invalid protocol export")
		}
		need(c.expected[port] == "", "duplicate protocol export "+port)
		c.expected[port] = signature(prefix)
	}
}

func (c *protocolCheck) check() {
	if c.anchor == "" {
		return
	}
	need(len(c.contracts) == len(c.expected), "protocol must cover all exports")
	for name, got := range c.contracts {
		need(c.expected[name] == got, "protocol contract mismatch for "+name)
	}
}

func draftLibrary(args []string, abstract bool) {
	need(len(args) >= 2 && validIdentifier(args[0]), "invalid library draft")
	p := libraryPolicy{Format: libraryFormat, ABI: libraryABI, Name: args[0], Exports: map[string]policy{}}
	if args[1] == "--values" {
		need(!abstract && len(args) >= 4, "expected a concrete value interface")
		data := readFile(args[2])
		dec := json.NewDecoder(bytes.NewReader(data))
		dec.DisallowUnknownFields()
		must(dec.Decode(&p.Values))
		need(p.Values != nil && dec.Decode(new(any)) == io.EOF, "invalid value interface")
		args = args[2:]
	}
	need(len(args) <= 65, "invalid library draft")
	cache := &modelReplay{}
	representation := ""
	var protocol protocolCheck
	for _, path := range args[1:] {
		export := filepath.Base(path)
		name := p.Name + "_" + export
		need(validIdentifier(export) && export != "main" && p.Exports[name].Format == "", "invalid library export")
		pack, output, bound := localProject(path, false)
		need(pack.function, "expected a function project")
		p.Exports[name] = pack.localPolicy(output, bound, false, abstract, cache)
		protocol.collect(p.Name, name, p.Exports[name])
		if abstract {
			sameRepresentation(&representation, independentDefinition("private_rep").digest())
		}
	}
	protocol.check()
	p.ABI = p.abi()
	fmt.Print(string(encoded(p)))
}

func functionImages(path string, dual bool) ([]byte, []byte) {
	z, err := zip.OpenReader(path)
	must(err)
	defer z.Close()
	need(len(z.File) > 1 && z.File[0].Name == "program.arm64", "expected ARM64 function proof")
	need((z.File[1].Name == "program.x86_64") == dual, "x86-64 target differs from policy")
	var b, x bytes.Buffer
	member(z.File[0], &b, maxELFBytes)
	if dual {
		member(z.File[1], &x, maxELFBytes)
	}
	return b.Bytes(), x.Bytes()
}

func libraryProofs(args []string) {
	need(len(args) >= 3 && len(args) <= 66 && validIdentifier(args[1]), "expected destination, library and function projects")
	dir, library := args[0], args[1]
	var common []string
	projects := map[string]packageFiles{}
	for i, path := range args[2:] {
		pack, _, _ := localProject(path, false)
		need(pack.function, "expected a function project")
		export := filepath.Base(path)
		_, exists := projects[export]
		need(validIdentifier(export) && !exists && export != "main", "invalid library export")
		projects[export] = pack
		if i == 0 {
			common = pack.model
		} else {
			n := 0
			for n < len(common) && n < len(pack.model) && common[n] == pack.model[n] {
				n++
			}
			common = common[:n]
		}
	}
	need(len(common) > 0, "no common library model")
	must(os.Mkdir(dir, 0755))
	id := fingerprint(common)
	model := packageFiles{model: common}
	writeNew(filepath.Join(dir, "shared.model"), 0644, func(w io.Writer) { model.write(w, "", true) })
	for name, pack := range projects {
		pack.proofs = append(append([]string(nil), pack.model[len(common):]...), pack.proofs...)
		file := filepath.Join(dir, library+"_"+name+".pack")
		writeNew(file, 0644, func(w io.Writer) { pack.write(w, id, false) })
	}
}

func verifyLibrary(args []string) {
	if args[0] == "--library-proofs" {
		libraryProofs(args[1:])
		return
	}
	if args[0] == "--draft-library" || args[0] == "--draft-abstract" {
		draftLibrary(args[1:], args[0] == "--draft-abstract")
		return
	}
	need(len(args) >= 4, deliveryHelp)
	assembling := args[0] == "--assemble-library"
	dir := args[1]
	var expected string
	var hosts []string
	asJSON := false
	for j := 2; j < len(args); j++ {
		switch args[j] {
		case "--policy":
			j++
			need(j < len(args) && expected == "", deliveryHelp)
			expected = args[j]
		case "--linked":
			j++
			need(j < len(args) && !assembling, deliveryHelp)
			hosts = append(hosts, args[j])
		case "--json":
			asJSON = true
		default:
			need(false, deliveryHelp)
		}
	}
	need(expected != "", "a retained --policy is required")
	data := readFile(expected)
	var reviewed libraryPolicy
	must(json.Unmarshal(data, &reviewed))
	need(reviewed.Format == libraryFormat && reviewed.ABI == reviewed.abi() && bytes.Equal(data, encoded(reviewed)), "expected a canonical Pel ARM64 library policy")
	need(validIdentifier(reviewed.Name) && len(reviewed.Exports) > 0 && len(reviewed.Exports) <= 64, "invalid library policy")
	var names []string
	family := ""
	for name, p := range reviewed.Exports {
		export, ok := strings.CutPrefix(name, reviewed.Name+"_")
		if family == "" {
			family = p.Format
		}
		need(ok && validIdentifier(export) && export != "main" && p.Format == family && (family == functionFormat || family == abstractFormat || family == portableFormat), "invalid export policy")
		names = append(names, name)
	}
	sort.Strings(names)
	report := libraryResult{
		Format: libraryFormat, ABI: reviewed.ABI, Name: reviewed.Name, Policy: sum(data),
		Exports: map[string]replayResult{}, Code: map[string]string{}, Files: map[string]string{},
	}
	if reviewed.Values != nil {
		report.Values = sum(encoded(reviewed.Values))
	}
	temp, err := os.MkdirTemp("", "pel-library-")
	must(err)
	defer os.RemoveAll(temp)
	proofs := filepath.Join(dir, "proofs")
	var codes, x86 []exportCode
	if family == portableFormat {
		report.X86 = map[string]string{}
	}
	total := 0
	for _, name := range names {
		code, second := functionImages(filepath.Join(proofs, name+".pack"), family == portableFormat)
		total += len(code) + len(second)
		need(total <= maxELFBytes, "library code exceeds the supported size")
		codes = append(codes, exportCode{name: name, body: code})
		report.Code[name] = sum(code)
		if len(second) > 0 {
			x86 = append(x86, exportCode{name: name, body: second, x86: true})
			report.X86[name] = sum(second)
		}
	}
	files := libraryOutputs(reviewed, codes, x86)
	checkFiles := func() {
		for rel, payload := range files {
			need(bytes.Equal(payload, readFile(filepath.Join(dir, rel))), "library artifact differs: "+rel)
			report.Files[rel] = sum(payload)
		}
	}
	if !assembling {
		checkFiles()
	}
	for _, path := range hosts {
		image := readFile(path)
		platform := checkLinkedImage(image, codes, x86)
		report.Linked = append(report.Linked, map[string]string{"path": path, "platform": platform, "sha256": sum(image)})
	}
	if args[0] == "--inspect-links" {
		need(asJSON && len(hosts) > 0, "link inspection requires --linked and --json")
		fmt.Print(string(encoded(report)))
		return
	}
	model := loadModel(filepath.Join(proofs, "shared.model"), temp)
	cache := &modelReplay{}
	var protocol protocolCheck
	for _, c := range codes {
		path := filepath.Join(proofs, c.name+".pack")
		result := verifyOne(path, reviewed.Exports[c.name], cache, model, "", "", functionLink{})
		protocol.collect(reviewed.Name, c.name, reviewed.Exports[c.name])
		if family == abstractFormat {
			sameRepresentation(&report.Representation, result.Representation)
		}
		entry := "program_machine"
		if pairSignature(reviewed.Exports[c.name].Result) {
			entry = "duo_machine"
		} else if reviewed.Exports[c.name].StackWords > 0 {
			entry = "stackgate_machine"
		} else if len(reviewed.Exports[c.name].Records) != 0 {
			entry = "buffer_machine"
		}
		need(bytes.Equal(c.body, byteList(entry)), "proof and library bytes differ for "+c.name)
		need(result.X86 == report.X86[c.name], "x86-64 proof and library bytes differ for "+c.name)
		report.Exports[c.name] = result
	}
	protocol.check()
	if protocol.anchor != "" {
		report.Protocol, report.Contracts = protocol.anchor, protocol.contracts
	}
	if assembling {
		platforms := []string{"macos-arm64", "linux-arm64"}
		if len(x86) > 0 {
			platforms = append(platforms, "macos-x86_64", "linux-x86_64")
		}
		for _, platform := range platforms {
			must(os.Mkdir(filepath.Join(dir, platform), 0755))
		}
		for rel, payload := range files {
			writeData(filepath.Join(dir, rel), 0644, payload)
		}
		checkFiles()
	}
	report.Verified = true
	if asJSON {
		fmt.Print(string(encoded(report)))
	} else {
		fmt.Printf("Verified library %s, %d exports, %d linked executables.\nPolicy SHA256 %s\n", reviewed.Name, len(codes), len(hosts), report.Policy)
	}
}
