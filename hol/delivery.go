package main

import (
	"archive/zip"
	"bytes"
	"compress/flate"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
)

const (
	deliveryHelp = `pel-verify BUNDLE [BUNDLE ...] --policy FILE [--model FILE] [--json]
pel-verify BUNDLE --policy FILE [--model FILE] [--elf FILE] [--extract NEW_FILE] [--json]
pel-verify BUNDLE --policy FILE --symbol NAME [--object NEW_FILE | --mach-object NEW_FILE] [--linked EXECUTABLE ...] [--model FILE] [--json]
pel-verify --pair BUNDLE POLICY [--pair BUNDLE POLICY ...] [--model FILE] [--json]
pel-verify --library DIR --policy FILE [--linked EXECUTABLE] [--json]
Verify Linux ARM64 programs and ARM64 or dual ARM64/x86-64 functions against a retained policy.
Every proof is replayed. An identical model can be shared within this invocation.`
	maxDeliveryBytes = 2 << 30
	maxELFBytes      = 64 << 20
	maxProofs        = 4096
)

func init() { deliveryCommand = delivery }

func must(err error) {
	if err != nil {
		panic(Bad{err.Error()})
	}
}

func readFile(path string) []byte {
	v, err := os.ReadFile(path)
	must(err)
	return v
}

func writeNew(path string, mode os.FileMode, write func(io.Writer)) {
	need(path != "", "missing output path")
	dir := filepath.Dir(path)
	f, err := os.CreateTemp(dir, ".pel-output-*")
	must(err)
	defer os.Remove(f.Name())
	defer f.Close()
	write(f)
	must(f.Chmod(mode))
	must(f.Close())
	must(os.Link(f.Name(), path))
}

func writeData(path string, mode os.FileMode, data []byte) {
	writeNew(path, mode, func(w io.Writer) { _, err := w.Write(data); must(err) })
}

type deliveryReport struct {
	ReadWindow  string   `json:"read_window"`
	WindowClaim string   `json:"read_window_theorem"`
	Schema      string   `json:"schema"`
	Shape       string   `json:"shape"`
	Contract    string   `json:"contract_theorem"`
	Linked      uint64   `json:"linked_bytes"`
	Approval    string   `json:"approval"`
	Lock        string   `json:"lock_sha256"`
	Assumptions []string `json:"assumptions"`
	Exact       bool     `json:"exact"`
	LooseReason *string  `json:"loose_reason"`
	ResultFixed *bool    `json:"result_fixed"`
	BytesFixed  *bool    `json:"bytes_fixed"`
	Fixed       bool     `json:"main_fixed"`
	Free        []string `json:"free"`
	OwnerSpare  []string `json:"owner_spare"`
	Open        []string `json:"open"`
	Timing      *string  `json:"timing_theorem"`
	Stack       *uint64  `json:"stack_bytes"`
	XStack      *uint64  `json:"x86_64_stack_bytes"`
	StepLimit   []uint32 `json:"step_limit"`
	Law         string   `json:"law"`
	Targets     []struct {
		Target string `json:"target"`
		File   string `json:"file"`
		SHA    string `json:"sha256"`
		Entry  string `json:"entry_theorem"`
	} `json:"targets"`
}

type packageFiles struct {
	image      []byte
	x86        []byte
	xstack     *uint64
	function   bool
	target     string
	serve      bool
	file       bool
	stream     bool
	command    bool
	region     bool
	scoped     bool
	atomic     bool
	state      string
	law        bool
	model      []string
	sharedID   string
	proofs     []string
	stepLimit  []uint32
	timing     bool
	spare      []string
	ownerLock  string
	windowLock string
	buffer     bool
	stackEntry bool
	pairEntry  bool
}

type deliveryFreedom struct {
	Function string   `json:"function"`
	Face     string   `json:"face"`
	Marked   string   `json:"marked"`
	Missing  []string `json:"exact_mode"`
	Result   struct {
		Name  string `json:"name"`
		Fixed bool   `json:"fixed"`
		Free  bool   `json:"free"`
	} `json:"result"`
	Steps struct {
		Theorem string `json:"theorem"`
	} `json:"steps"`
	Bytes []struct {
		Owner string `json:"owner"`
		Fixed string `json:"fixed"`
		Free  string `json:"free"`
	} `json:"bytes"`
}

func commandApproval(lock []byte, scope string) map[string]string {
	lines := strings.Split(strings.TrimSuffix(string(lock), "\n"), "\n")
	need(scope == "all" && lines[0] == "# pel approve: every function" ||
		scope == "main-and-trusted" && lines[0] == "# pel approve: main and every trust fn", "command approval scope differs from report")
	approved := map[string]string{}
	for _, line := range lines[1:] {
		fields := strings.Fields(line)
		need(len(fields) == 2 && line == fields[0]+" "+fields[1] && approved[fields[0]] == "", "invalid or duplicate command approval")
		digest, err := hex.DecodeString(fields[1])
		need(err == nil && len(digest) == sha256.Size, "invalid command approval digest")
		need(!strings.HasSuffix(fields[0], ".assumption"), "command approval includes a trusted function")
		approved[fields[0]] = fields[1]
	}
	need(approved["main.target"] == sum([]byte("Linux ARM64 command v1 (arguments, stdin 0, stdout 1, 1048576-byte output, no initial read)")), "command target differs from approval")
	for _, key := range []string{"exact_mode", "owner", "read_window", "x86_64", "arm_model"} {
		need(approved["main."+key] == "", "incompatible command approval")
	}
	return approved
}

func checkStreamApproval(lock []byte) {
	const target = "Linux ARM64 stream v2 (stdin 0, stdout 1, 1048576-byte output, no initial read, excess result is exit status capped at 125)"
	want := "main.target " + sum([]byte(target))
	found := false
	for _, line := range strings.Split(string(lock), "\n") {
		if fields := strings.Fields(line); len(fields) != 0 && fields[0] == "main.target" {
			need(!found && line == want, "stream v2 target differs from approval")
			found = true
		}
	}
	need(found, "stream v2 target differs from approval")
}

func checkEventImage(dir string, r deliveryReport, image []byte, startup int, dataSize uint64) {
	const header = 256
	need(len(image) > header+startup && len(image)%4 == 0 && r.Linked == uint64(len(image)-header-startup) &&
		bytes.Equal(image[:header], linuxHeader(len(image)-header, dataSize)), "unexpected "+r.Shape+" image layout")
	need(bytes.Equal(image[header:], readFile(filepath.Join(dir, "linux.bin"))) &&
		bytes.Equal(image[header+startup:], readFile(filepath.Join(dir, "program.bin"))), r.Shape+" image differs from linked code")
}

func checkCommandBuild(dir string, r deliveryReport, main deliveryFreedom, lock, image []byte) {
	checkEventImage(dir, r, image, 100+140, 2<<20)
	approved := commandApproval(lock, r.Approval)
	marks := map[string]string{}
	for _, line := range r.Free {
		name, mark, ok := strings.Cut(line, ": ")
		need(ok && word.MatchString(name) && strings.HasPrefix(mark, "free ") && marks[name] == "", "invalid or duplicate command free clause")
		if name != "main" {
			var f deliveryFreedom
			must(json.Unmarshal(readFile(filepath.Join(dir, name+".freedom.json")), &f))
			need(f.Function == name && f.Marked == mark && f.Missing != nil && len(f.Missing) == 0 &&
				f.Face == sum(readFile(filepath.Join(dir, name+"_face.thy"))), "command callee freedom differs from build")
		}
		if name == "main" || r.Approval == "all" && (approved[name+".requires"] != "" || approved[name+".free"] != "") {
			need(approved[name+".free"] == sum([]byte(mark)), "command free clause differs from approval")
		}
		marks[name] = mark
	}
	if r.Approval == "all" {
		for key := range approved {
			name, free := strings.CutSuffix(key, ".free")
			if !free || name == "main" || marks[name] != "" {
				continue
			}
			need(word.MatchString(name), "invalid command helper name")
			_, err := os.Stat(filepath.Join(dir, name+".freedom.json"))
			need(os.IsNotExist(err), "command free clause differs from approval")
		}
	}
	need(main.Function == "main" && main.Missing != nil && len(main.Missing) == 0 && len(main.Bytes) == 1 &&
		main.Marked == marks["main"] && (main.Marked == "") == (approved["main.free"] == ""), "command main freedom differs from report or approval")
	b, v := main.Bytes[0], main.Result
	need(word.MatchString(b.Owner) && word.MatchString(v.Name) && b.Owner != v.Name && (v.Fixed || v.Free),
		"invalid command output or result")
	need(r.ResultFixed != nil && *r.ResultFixed == v.Fixed && r.BytesFixed != nil && *r.BytesFixed == (b.Fixed == "all") &&
		r.Fixed == (v.Fixed && b.Fixed == "all" && main.Marked == ""), "command uniqueness differs from report")
	var parts []string
	if v.Free {
		parts = append(parts, v.Name)
	}
	if b.Free != "" {
		if b.Free == b.Owner {
			need(b.Fixed == "all" || b.Fixed == "none shown" || b.Fixed == "below the result", "invalid free command output")
		} else {
			from, ok := strings.CutPrefix(b.Free, b.Owner+"[")
			bound, end := strings.CutSuffix(from, "..]")
			need(ok && end && bound != "" && !strings.ContainsAny(bound, "[],\r\n") &&
				(b.Fixed == "below the free mark" || b.Fixed == "all"), "invalid command output free mark")
		}
		parts = append(parts, b.Free)
	} else {
		need(b.Fixed == "all", "command output needs a free mark")
	}
	if len(parts) == 2 && main.Marked == "free "+parts[1]+", "+parts[0] {
		slices.Reverse(parts)
	}
	need(len(parts) == 0 && main.Marked == "" || len(parts) != 0 && main.Marked == "free "+strings.Join(parts, ", "),
		"unexpected command free clause")
	face := readFile(filepath.Join(dir, "main_face.thy"))
	need(sum(face) == main.Face, "command freedom differs from its contract")
	text := strings.Join(strings.Fields(string(face)), " ")
	for _, name := range []string{"requires", "ensures", "may", "allowed", "call", "spec", "writes"} {
		prefix := "define pel_main_" + name + " "
		_, rest, found := strings.Cut(text, prefix)
		body, _, end := strings.Cut(rest, ";")
		fields := strings.Fields(prefix + body + ";")
		key := name
		switch name {
		case "may":
			key = "reads"
		case "allowed", "call", "spec", "writes":
			key = "layout." + name
		}
		need(found && end && !strings.Contains(rest, prefix) &&
			approved["main."+key] == sum([]byte(strings.Join(fields, " "))), "command contract differs from approval")
		if name == "ensures" {
			need(len(fields) > 5 && fields[2] == "(s_"+b.Owner+":seq)" && fields[4] == "(t_"+b.Owner+":seq)" &&
				fields[5] == "(v_"+v.Name+":num)", "command freedom names differ from contract")
		}
	}
}

func localProject(root string, serve bool) (packageFiles, string, *uint64) {
	path, err := filepath.Abs(root)
	must(err)
	path, err = filepath.EvalSymlinks(path)
	must(err)
	dir := filepath.Join(path, "build")
	var r deliveryReport
	must(json.Unmarshal(readFile(filepath.Join(dir, "report.json")), &r))
	need(r.Schema == "pel-report-1", "unrecognized build report")
	if serve {
		need(r.Shape == "split" || r.Shape == "arena", "service delivery requires a split or arena main")
	} else {
		need(r.Shape == "split" || r.Shape == "function" || r.Shape == "file" || r.Shape == "stream" || r.Shape == "command" || r.Shape == "region" || r.Shape == "scope" || r.Shape == "atomic", "delivery requires a Linux ARM64 split batch build, file, stream, command, region, atomic or function target, use --serve for services")
	}
	need(len(r.Assumptions) == 0, "delivery does not allow trusted functions")
	need(r.Timing == nil || *r.Timing == "program_ct", "unknown timing theorem")
	if r.Shape == "command" {
		need(r.Exact && r.LooseReason == nil && r.Assumptions != nil && r.Open != nil && len(r.Open) == 0 &&
			r.Free != nil && len(r.OwnerSpare) == 0, "command delivery requires exact contracts without open results")
		need(len(r.Targets) == 1 && r.Contract == "program_contract" && r.Timing == nil && r.StepLimit == nil &&
			r.XStack == nil && r.Law == "" && r.ReadWindow == "" && r.WindowClaim == "", "invalid command report")
	} else {
		need(r.Exact && (r.Fixed || len(r.OwnerSpare) > 0 && r.Shape == "function") && len(r.Free) == 0 && len(r.Open) == 0, "delivery requires exact contracts with no free or open results")
	}
	need(r.Approval == "main-and-trusted" || r.Approval == "all", "review the contract with pel approve, then rebuild first")
	lock := readFile(filepath.Join(path, "approved.lock"))
	need(sum(lock) == r.Lock, "approval changed since build")
	var required, timing, calls, depth, ownerLock, windowLock string
	for _, line := range strings.Split(string(lock), "\n") {
		if hash, ok := strings.CutPrefix(line, "main.step_limit "); ok {
			required = hash
		}
		if hash, ok := strings.CutPrefix(line, "main.constant_time "); ok {
			timing = hash
		}
		if hash, ok := strings.CutPrefix(line, "main.x86_calls "); ok {
			need(calls == "" && hash != "", "invalid x86-64 call approval")
			calls = hash
		}
		if hash, ok := strings.CutPrefix(line, "main.read_window "); ok {
			need(windowLock == "" && len(hash) == 64, "invalid read window approval")
			windowLock = hash
		}
		if hash, ok := strings.CutPrefix(line, "main.owner "); ok {
			need(ownerLock == "" && len(hash) == 64, "invalid owner approval")
			ownerLock = hash
		}
		if hash, ok := strings.CutPrefix(line, "main.x86_64_stack_bytes "); ok {
			need(depth == "" && hash != "", "invalid x86-64 stack approval")
			depth = hash
		}
	}
	need((r.StepLimit != nil) == (required != ""), "step limit is missing from the approval or report")
	need((r.Timing == nil && timing == "") || (r.Timing != nil && timing == sum([]byte("constant_time = true"))),
		"timing claim differs from approval")
	pack := packageFiles{function: r.Shape == "function", serve: serve, file: r.Shape == "file", stream: r.Shape == "stream", command: r.Shape == "command", region: r.Shape == "region" || r.Shape == "scope", scoped: r.Shape == "scope", atomic: r.Shape == "atomic"}
	pack.law = r.Law == "pel_public_law"
	pack.ownerLock = ownerLock
	pack.windowLock = windowLock
	need((r.Law == "" || pack.law) && pack.law == strings.Contains(string(lock), "\nmain.law "), "public law differs from approval")
	need(!pack.law || pack.function || pack.serve || pack.file, "use --serve to deliver an executable with a public law")
	target, entry, suffix := "linux-arm64", "program_traces", ".linux"
	if pack.function {
		for _, line := range strings.Split(string(lock), "\n") {
			if hash, ok := strings.CutPrefix(line, "main.target "); ok {
				pack.target = hash
			}
		}
		need(len(pack.target) == 64, "missing approved function ABI")
		target, entry, suffix = "arm64-function", "program_machine_code", ""
		for _, t := range r.Targets {
			if t.Target == target && t.Entry == "duo_machine_code" {
				need(!pack.pairEntry && len(r.Targets) == 1 && pack.ownerLock == "" && !pack.law && pack.windowLock == "", "invalid Result entry report")
				entry, pack.pairEntry = t.Entry, true
			}
			if t.Target == target && t.Entry == "stackgate_machine_code" {
				need(!pack.stackEntry && len(r.Targets) == 1 && pack.ownerLock == "" && !pack.law && pack.windowLock == "", "invalid stack entry report")
				entry, pack.stackEntry = t.Entry, true
			}
			if t.Target == target && t.Entry == "buffer_machine_code" {
				need(!pack.buffer && len(r.Targets) == 1 && pack.ownerLock == "" && !pack.law, "invalid record entry report")
				entry, pack.buffer = t.Entry, true
			}
		}
	} else if pack.atomic {
		need(strings.Contains(string(lock), "\nmain.target "+sum([]byte("ARM64 LSE atomic v1 (shared aligned u64 pointer, action, argument) -> prior usize, acquire load, acquire-release compare exchange, 48-byte frame plus callback (usize, usize, usize) -> usize, finite interference"))+"\n"), "atomic target differs from approval")
		need(r.Stack != nil && r.Timing == nil && r.StepLimit == nil, "expected an atomic stack bound without a timing or step claim")
		target, entry, suffix = "arm64-lse-atomic", "atomic_machine_code", ""
	} else if pack.scoped {
		ordinary := sum([]byte("Linux ARM64 scope v1 (owner pointer, requested bytes, argument) -> (value, cleanup), callback (&mut [u8], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, release after success, failure per field = 2^64-1"))
		words := sum([]byte("Linux ARM64 scope64 v1 (owner pointer, requested bytes, argument) -> (value, cleanup), callback (&mut [u64], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, release after success, failure per field = 2^64-1"))
		need(strings.Count(string(lock), "\nmain.target ") == 1, "expected a single approved scope target")
		target, entry, suffix, pack.target = "linux-arm64-scope", "scope_machine_code", "", scopeFormat
		if strings.Contains(string(lock), "\nmain.target "+words+"\n") {
			target, pack.target = "linux-arm64-scope64", wordScopeFormat
		} else {
			need(strings.Contains(string(lock), "\nmain.target "+ordinary+"\n"), "scope target differs from approval")
		}
	} else if pack.region {
		ordinary := sum([]byte("Linux ARM64 region v1 (owner pointer, requested bytes, argument) -> usize, callback (&mut [u8], previous, requested, argument), 65536-byte blocks, request < 2^48, failure = 2^64-1"))
		words := sum([]byte("Linux ARM64 region64 v1 (owner pointer, requested bytes, argument) -> usize, callback (&mut [u64], previous bytes, requested bytes, argument), 65536-byte blocks, request < 2^48, failure = 2^64-1"))
		need(strings.Count(string(lock), "\nmain.target ") == 1, "expected a single approved region target")
		target, entry, suffix, pack.target = "linux-arm64-region", "region_machine_code", "", regionFormat
		if strings.Contains(string(lock), "\nmain.target "+words+"\n") {
			target, pack.target = "linux-arm64-region64", wordRegionFormat
		} else {
			need(strings.Contains(string(lock), "\nmain.target "+ordinary+"\n"), "region target differs from approval")
		}
	} else if pack.command {
		target = "linux-arm64-command"
	} else if pack.stream {
		checkStreamApproval(lock)
		target = "linux-arm64-stream"
	} else if pack.file {
		need(strings.Contains(string(lock), "\nmain.target "+sum([]byte("Linux ARM64 file v1 (stdin 0, stdout 1, file 3, 1-byte transfers, 1048576-byte state)"))+"\n"), "file target differs from approval")
		target, entry, suffix = "linux-arm64-file", "program_file", ".linux"
	} else if serve {
		target, entry, suffix = "linux-arm64-serve", "program_serves", ".serve"
	}
	if windowLock == "" {
		need(r.ReadWindow == "" && r.WindowClaim == "", "unapproved read window")
	} else {
		need(pack.function && sum([]byte(r.ReadWindow)) == windowLock &&
			r.WindowClaim == strings.Replace(entry, "_machine_code", "_read_code", 1), "reported read window differs from approval")
	}
	for _, t := range r.Targets {
		if t.Target == "x86_64-function" {
			need(pack.function && pack.x86 == nil && t.File == filepath.Base(path)+".x86_64" && t.Entry == "xprogram_machine_code", "invalid x86-64 function report")
			pack.x86 = readFile(filepath.Join(dir, t.File))
			need(len(pack.x86) > 0 && len(pack.x86) <= maxELFBytes && sum(pack.x86) == t.SHA, "x86-64 function changed since build")
		}
		if t.Target == target && t.Entry == entry {
			need(t.File == filepath.Base(path)+suffix, "unexpected executable name")
			pack.image = readFile(filepath.Join(dir, t.File))
			need(sum(pack.image) == t.SHA, "executable changed since build")
		}
	}
	need((pack.x86 != nil) == strings.Contains(string(lock), "\nmain.x86_64 "+sum([]byte("x86_64 = true"))+"\n"), "x86-64 target differs from approval")
	pack.xstack = r.XStack
	if pack.xstack == nil {
		need(calls == "" && depth == "", "x86-64 calls differ from approval")
	} else {
		need(pack.x86 != nil && calls == sum([]byte("x86_calls = true")), "x86-64 calls differ from approval")
		need(depth == sum([]byte(fmt.Sprintf("x86_64_stack_bytes = %d", *pack.xstack))), "x86-64 stack differs from approval")
	}
	need(len(pack.image) > 0 && len(pack.image) <= maxELFBytes, "missing or oversized ARM64 code")
	if pack.stream {
		checkEventImage(dir, r, pack.image, streamStartSize, 1<<20)
	}
	var main deliveryFreedom
	must(json.Unmarshal(readFile(filepath.Join(dir, "main.freedom.json")), &main))
	var owners []string
	if pack.command {
		checkCommandBuild(dir, r, main, lock, pack.image)
		owners = append(owners, main.Bytes[0].Owner)
	} else if pack.atomic {
		need(len(main.Bytes) == 0, "atomic transition must be scalar")
	} else if pack.function {
		for _, b := range main.Bytes {
			spare := b.Fixed == "below the free mark" && slices.ContainsFunc(spareMarks(b.Owner), func(mark string) bool {
				return slices.Contains(r.OwnerSpare, "main: free "+b.Owner+"["+mark+"..]")
			})
			record := pack.buffer && b.Fixed == "below the free mark" && recordSpare(b.Owner, owners, r.OwnerSpare)
			need((b.Fixed == "all" || spare || record) && word.MatchString(b.Owner), "function output is not uniquely determined")
			if spare {
				pack.spare = append(pack.spare, b.Owner)
			}
			owners = append(owners, b.Owner)
		}
		need(r.Fixed || len(pack.spare) > 0 || pack.buffer, "function output is not uniquely determined")
		need((len(pack.spare) > 0) == (pack.ownerLock != ""), "owner record differs from approval")
	} else if r.Shape == "arena" || pack.file {
		need(len(main.Bytes) == 2 && main.Bytes[0].Fixed == "all" && main.Bytes[1].Fixed == "all" && main.Bytes[1].Owner != "" && main.Bytes[0].Owner != main.Bytes[1].Owner, "service needs uniquely determined output and state slices")
		pack.state = main.Bytes[1].Owner
		owners = append(owners, main.Bytes[0].Owner)
	} else {
		need(len(main.Bytes) == 1 && main.Bytes[0].Fixed == "all", "main needs one uniquely determined output slice")
		owners = append(owners, main.Bytes[0].Owner)
	}
	seen := map[string]byte{}
	var visit func(string)
	visit = func(lib string) {
		need(strings.HasSuffix(lib, ".lib"), "expected a proof library")
		lib, err := filepath.Abs(lib)
		must(err)
		lib, err = filepath.EvalSymlinks(lib)
		must(err)
		if seen[lib] == 2 {
			return
		}
		need(seen[lib] == 0, "proof dependency cycle")
		seen[lib] = 1
		need(len(seen) <= maxProofs, "too many proof files")
		stem := strings.TrimSuffix(lib, ".lib")
		deps, err := os.ReadFile(stem + ".uses")
		if !os.IsNotExist(err) {
			must(err)
		}
		for _, line := range strings.Split(string(deps), "\n") {
			dep := strings.TrimPrefix(strings.TrimSuffix(line, "\r"), "--use ")
			if dep != "" && dep != "--use" {
				visit(dep)
			}
		}
		proof := stem + ".holproof"
		if filepath.Dir(lib) == dir || filepath.Dir(lib) == filepath.Join(dir, "ct") {
			pack.proofs = append(pack.proofs, proof)
		} else {
			pack.model = append(pack.model, proof)
		}
		seen[lib] = 2
	}
	roots := []string{"traces"}
	if pack.atomic {
		roots = []string{"atomicentry"}
	} else if pack.scoped {
		roots = []string{"scopeentry"}
	} else if pack.region {
		roots = []string{"regionentry"}
	} else if pack.function {
		roots = []string{"program"}
		if pack.x86 != nil {
			roots = append(roots, "xprogram")
		}
	}
	if pack.law {
		roots = append(roots, "law")
	}
	if main.Steps.Theorem == "pel_main_steps" {
		roots = append(roots, "main_steps")
	}
	if r.StepLimit != nil {
		need(len(r.StepLimit) == 2 && main.Steps.Theorem == "pel_main_steps", "expected a counted main for step_limit")
		claim := fmt.Sprintf("steps <= %d + %d * input.len()", r.StepLimit[0], r.StepLimit[1])
		need(sum([]byte(claim)) == required, "step limit differs from approval")
		roots = append(roots, "step_limit")
		pack.stepLimit = r.StepLimit
	}
	if r.Timing != nil {
		roots = append(roots, "ct/program_ct")
		pack.timing = true
	}
	for _, name := range append(roots, "main_facts") {
		visit(filepath.Join(dir, name+".lib"))
	}
	if !pack.function {
		var shared, own []string
		for _, proof := range pack.model {
			if strings.HasPrefix(filepath.Base(filepath.Dir(proof)), "extension-") {
				own = append(own, proof)
			} else {
				shared = append(shared, proof)
			}
		}
		pack.model = shared
		pack.proofs = append(own, pack.proofs...)
	}
	return pack, strings.Join(owners, ","), r.Stack
}

func memberName(group string, i int) string {
	return fmt.Sprintf("%s/%04d.holproof", group, i)
}

type archiveModel struct {
	id    string
	files []string
	bytes uint64
}

func fileHashes(paths []string) string {
	var ids strings.Builder
	for _, p := range paths {
		f, err := os.Open(p)
		must(err)
		h := sha256.New()
		_, err = io.Copy(h, f)
		must(f.Close())
		must(err)
		fmt.Fprintf(&ids, "%x", h.Sum(nil))
	}
	return ids.String()
}

func fingerprint(paths []string) string {
	return sum([]byte("pel-model-1\n" + fileHashes(paths)))
}

func (pack packageFiles) write(w io.Writer, modelID string, onlyModel bool) {
	z := zip.NewWriter(w)
	z.RegisterCompressor(zip.Deflate, func(w io.Writer) (io.WriteCloser, error) { return flate.NewWriter(w, flate.BestSpeed) })
	total := int64(0)
	add := func(name string, r io.Reader) {
		dst, err := z.Create(name)
		must(err)
		n, err := io.Copy(dst, io.LimitReader(r, maxDeliveryBytes-total+1))
		must(err)
		total += n
		need(n > 0 && total <= maxDeliveryBytes, "empty proof or delivery too large")
	}
	group := func(label string, files []string) {
		for i, path := range files {
			f, err := os.Open(path)
			must(err)
			add(memberName(label, i), f)
			must(f.Close())
		}
	}
	if !onlyModel {
		name := "program.elf"
		if pack.function {
			name = "program.arm64"
		} else if pack.atomic {
			name = "atomic.arm64"
		} else if pack.scoped {
			name = "scope.arm64"
		} else if pack.region {
			name = "region.arm64"
		} else if pack.serve {
			name = "service.elf"
		} else if pack.file {
			name = "file.elf"
		} else if pack.command {
			name = "command.elf"
		} else if pack.stream {
			name = "stream.elf"
		}
		add(name, bytes.NewReader(pack.image))
		if pack.x86 != nil {
			add("program.x86_64", bytes.NewReader(pack.x86))
		}
	}
	if modelID == "" {
		group("model", pack.model)
	} else {
		add("model.sha256", strings.NewReader(modelID))
	}
	if !onlyModel {
		group("proofs", pack.proofs)
	}
	must(z.Close())
}

func member(f *zip.File, w io.Writer, limit uint64) uint64 {
	need(f.UncompressedSize64 > 0 && f.UncompressedSize64 <= limit, "empty file or delivery too large")
	src, err := f.Open()
	must(err)
	defer src.Close()
	n, err := io.Copy(w, io.LimitReader(src, int64(f.UncompressedSize64)+1))
	must(err)
	need(uint64(n) == f.UncompressedSize64, "incomplete delivery file")
	return uint64(n)
}

func proofFile(f *zip.File, dir, group string, i int, total *uint64) string {
	need(f.Name == memberName(group, i), "unexpected or missing proof entry")
	filename := filepath.Join(dir, fmt.Sprintf("%s-%04d.holproof", group, i))
	dst, err := os.OpenFile(filename, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	must(err)
	defer dst.Close()
	*total += member(f, dst, maxDeliveryBytes-*total)
	return filename
}

func loadModel(path, dir string) archiveModel {
	z, err := zip.OpenReader(path)
	must(err)
	defer z.Close()
	need(len(z.File) > 0 && len(z.File) <= maxProofs, "wrong number of model entries")
	var m archiveModel
	for i, f := range z.File {
		m.files = append(m.files, proofFile(f, dir, "model", i, &m.bytes))
	}
	m.id = fingerprint(m.files)
	return m
}

func unpack(path, dir string, model archiveModel) packageFiles {
	z, err := zip.OpenReader(path)
	must(err)
	defer z.Close()
	need(len(z.File) > 1 && len(z.File) <= maxProofs+1, "wrong number of bundle entries")
	var pack packageFiles
	var image bytes.Buffer
	pack.function = z.File[0].Name == "program.arm64"
	pack.serve = z.File[0].Name == "service.elf"
	pack.file = z.File[0].Name == "file.elf"
	pack.stream = z.File[0].Name == "stream.elf"
	pack.command = z.File[0].Name == "command.elf"
	pack.scoped = z.File[0].Name == "scope.arm64"
	pack.region = pack.scoped || z.File[0].Name == "region.arm64"
	pack.atomic = z.File[0].Name == "atomic.arm64"
	need(pack.function || pack.serve || pack.file || pack.stream || pack.command || pack.region || pack.atomic || z.File[0].Name == "program.elf", "expected ARM64 code first")
	total := member(z.File[0], &image, maxELFBytes)
	pack.image = image.Bytes()
	entries := z.File[1:]
	if entries[0].Name == "program.x86_64" {
		need(pack.function && len(entries) > 1, "expected x86-64 function and proofs")
		var code bytes.Buffer
		total += member(entries[0], &code, maxELFBytes)
		pack.x86 = code.Bytes()
		entries = entries[1:]
	}
	if entries[0].Name == "model.sha256" {
		need(model.id != "", "this bundle needs --model FILE")
		var id strings.Builder
		member(entries[0], &id, 64)
		need(id.String() == model.id, "shared model proof files differ")
		need(model.bytes <= maxDeliveryBytes-total, "delivery too large")
		total += model.bytes
		pack.model = model.files
		pack.sharedID = model.id
		entries = entries[1:]
	} else {
		need(model.id == "", "this bundle already contains its model")
		for len(entries) > 0 && strings.HasPrefix(entries[0].Name, "model/") {
			pack.model = append(pack.model, proofFile(entries[0], dir, "model", len(pack.model), &total))
			entries = entries[1:]
		}
	}
	need(len(entries) > 0 && len(pack.model)+len(entries) <= maxProofs, "missing project proofs or too many entries")
	for i, f := range entries {
		pack.proofs = append(pack.proofs, proofFile(f, dir, "proofs", i, &total))
	}
	return pack
}

type modelReplay struct {
	id     string
	facts  *delta
	axioms map[string]bool
	steps  int
}

type replayResult struct {
	Symbol         string              `json:"symbol,omitempty"`
	Object         string              `json:"object_sha256,omitempty"`
	Linked         []map[string]string `json:"linked,omitempty"`
	Verified       bool                `json:"verified"`
	Target         string              `json:"target"`
	Policy         string              `json:"policy_sha256"`
	ELF            string              `json:"elf_sha256,omitempty"`
	Function       string              `json:"function_sha256,omitempty"`
	X86            string              `json:"x86_64_sha256,omitempty"`
	Representation string              `json:"representation_sha256,omitempty"`
	Proofs         int                 `json:"proofs"`
	Steps          int                 `json:"inference_steps"`
	Shared         int                 `json:"shared_model_proofs"`
	Stack          uint64              `json:"stack_bytes"`
	XStack         *uint64             `json:"x86_64_stack_bytes,omitempty"`
	Claims         []string            `json:"checked_theorems"`
}

func replayFiles(paths []string, st *state) (string, int) {
	var digests []string
	total := 0
	for _, path := range paths {
		count, _, digest := read(path, st)
		need(len(st.open) == 0, "a proof ends inside a block")
		if cur != nil {
			for k, v := range st.fresh {
				cur.named[k] = v
			}
		}
		total += count
		digests = append(digests, digest)
	}
	return strings.Join(digests, ""), total
}

func (pack packageFiles) replay(output string, requested requirements, cache *modelReplay) (policy, replayResult) {
	shared := 0
	if cache.facts != nil {
		if (pack.sharedID != "" && pack.sharedID == sum([]byte("pel-model-1\n"+cache.id))) ||
			(pack.sharedID == "" && fileHashes(pack.model) == cache.id) {
			shared = len(pack.model)
		}
	}
	if shared == 0 {
		enter(nil)
		cur = newDelta()
		cache.axioms = map[string]bool{}
		cache.id, cache.steps = replayFiles(pack.model, &state{axioms: cache.axioms})
		cache.facts = cur
		cur = nil
	} else {
		enter([]*delta{cache.facts})
	}
	if pack.sharedID != "" {
		need(pack.sharedID == sum([]byte("pel-model-1\n"+cache.id)), "checked model differs from shared proof files")
	}
	st := &state{axioms: map[string]bool{}}
	for k, v := range cache.axioms {
		st.axioms[k] = v
	}
	_, steps := replayFiles(pack.proofs, st)
	requested.function = pack.function
	requested.x86 = pack.x86
	requested.serve = pack.serve
	requested.file = pack.file
	requested.stream = pack.stream
	requested.command = pack.command
	requested.region = pack.region
	requested.scoped = pack.scoped
	requested.atomic = pack.atomic
	p := checkedPolicy(pack.image, output, st.axioms, requested, cache.facts)
	var claims []string
	for name := range p.Claims {
		claims = append(claims, name)
	}
	sort.Strings(claims)
	result := replayResult{Verified: true, Target: p.Format, Policy: sum(encoded(p)), Proofs: len(pack.model) + len(pack.proofs), Steps: cache.steps + steps, Shared: shared, Stack: p.Stack, XStack: p.XStack, Claims: claims}
	if pack.function || pack.region || pack.atomic {
		result.Function = sum(pack.image)
		if pack.x86 != nil {
			result.X86 = sum(pack.x86)
		}
		if requested.abstract {
			result.Representation = independentDefinition("private_rep").digest()
		}
	} else {
		result.ELF = sum(pack.image)
	}
	return p, result
}

func (pack packageFiles) localPolicy(output string, bound *uint64, pinSteps, abstract bool, cache *modelReplay) policy {
	requested := requirements{pinSteps: pinSteps, limit: pack.stepLimit != nil, observations: pack.timing, abstract: abstract, state: pack.state, spare: pack.spare}
	p, _ := pack.replay(output, requested, cache)
	need((p.ReadWindow == "" && pack.windowLock == "") || (p.ReadWindow != "" && sum([]byte(p.ReadWindow)) == pack.windowLock), "machine read window differs from approval")
	if pack.ownerLock != "" {
		need(len(p.Owners) == 1 && pack.ownerLock == sum([]byte(ownerText(p.Owners[0]))), "owner record differs from approval")
	}
	if pack.region {
		need(pack.target == p.Format, "proved region callback differs from approval")
	}
	if pack.function {
		need(pack.buffer == (len(p.Records) > 0), "wrong approved record entry")
		need(pack.pairEntry == (pairSignature(p.Result)), "wrong approved Result entry")
		need(pack.stackEntry == (p.StackWords > 0), "wrong approved stack entry")
		need(pack.target == sum([]byte(p.functionApproval())), "proved function ABI differs from approval")
	}
	need(pack.law == (p.Law != ""), "public law missing from proofs or report")
	need(bound == nil || *bound == p.Stack, "reported stack does not match the proved stack")
	need(sameBound(pack.xstack, p.XStack), "reported x86-64 stack does not match the proved stack")
	if limit := pack.stepLimit; limit != nil {
		want := fmt.Sprintf(`(!x0. (!x1. (!x2. (((aligned x1) /\ ((loaded program_machine x0 x1) /\ ((x1 + program_size) < WORD))) ==> (meets_in (\x3. (%d + (%d * (x3 1)))) (within x1 (x1 + program_size) (fetch x0)) x1 x2 pel_main_writes pel_main_spec)))))`, limit[0], limit[1])
		need(p.StepLimit == want, "step limit theorem differs from approval")
	}
	return p
}

func readPolicy(path string) policy {
	need(path != "", "a separate --policy FILE is required")
	b := readFile(path)
	var p policy
	must(json.Unmarshal(b, &p))
	need(p.Format != "pel-linux-arm64-stream-1", "stream v1 policy requires its original verifier or a rebuild and fresh approval for stream v2")
	need((p.Format == policyFormat || p.Format == functionFormat || p.Format == portableFormat || p.Format == serviceFormat || p.Format == stateFormat || p.Format == fileFormat || p.Format == streamFormat || p.Format == commandFormat || p.Format == regionFormat || p.Format == wordRegionFormat || p.Format == scopeFormat || p.Format == wordScopeFormat || p.Format == atomicFormat) && (p.Format == stateFormat || p.Format == fileFormat) == (p.State != "") && (p.Format == portableFormat) == (p.X86 != "") && bytes.Equal(b, encoded(p)), "expected a canonical Pel policy file")
	if p.Format == commandFormat || p.Format == streamFormat {
		checkEventStack(p.Stack)
	}
	return p
}

type functionLink struct {
	symbol, object, mach string
	images               []string
}

func (link functionLink) check(body []byte, result *replayResult) {
	export := exportCode{name: link.symbol, body: body}
	result.Symbol = link.symbol
	for _, path := range link.images {
		image := readFile(path)
		platform := checkLinkedImage(image, []exportCode{export}, nil)
		need(platform == "linux-arm64" || (result.Target == atomicFormat || result.Target == functionFormat) && platform == "macos-arm64", "unexpected ARM64 caller platform")
		result.Linked = append(result.Linked, map[string]string{"path": path, "platform": platform, "sha256": sum(image)})
	}
	if link.object != "" || link.mach != "" {
		var object []byte
		path := link.object
		if link.mach != "" {
			path, object = link.mach, export.machObject()
		} else {
			object = export.elfObject()
		}
		writeData(path, 0o644, object)
		result.Object = sum(object)
	}
}

func verifyOne(path string, expected policy, cache *modelReplay, model archiveModel, extract, elf string, link functionLink) replayResult {
	dir, err := os.MkdirTemp("", "pel-verify-")
	must(err)
	defer os.RemoveAll(dir)
	pack := unpack(path, dir, model)
	need(pack.function == (expected.Format == functionFormat || expected.Format == portableFormat || expected.Format == abstractFormat), "bundle target differs from policy")
	need((pack.x86 != nil) == (expected.X86 != ""), "x86-64 target differs from policy")
	need(pack.scoped == (expected.Format == scopeFormat || expected.Format == wordScopeFormat), "bundle scope differs from policy")
	need(pack.region == (expected.Format == regionFormat || expected.Format == wordRegionFormat || expected.Format == scopeFormat || expected.Format == wordScopeFormat), "bundle target differs from policy")
	need(pack.atomic == (expected.Format == atomicFormat), "bundle target differs from policy")
	function := pack.function && expected.Format == functionFormat
	need(link.symbol == "" || pack.region || pack.atomic || function, "expected an ARM64 function, region or atomic bundle for --symbol")
	need(link.mach == "" || pack.atomic || function, "expected an ARM64 function or atomic bundle for --mach-object")
	need(!pack.atomic || elf == "", "atomic functions do not contain an ELF")
	need(!pack.region || elf == "", "region functions do not contain an ELF")
	need(pack.stream == (expected.Format == streamFormat), "bundle target differs from policy")
	need(pack.command == (expected.Format == commandFormat), "bundle target differs from policy")
	need(pack.file == (expected.Format == fileFormat), "bundle target differs from policy")
	need(pack.serve == (expected.Format == serviceFormat || expected.Format == stateFormat), "bundle target differs from policy")
	need(!pack.function || (extract == "" && elf == ""), "functions do not contain an ELF")
	if elf != "" {
		need(bytes.Equal(pack.image, readFile(elf)), "supplied ELF differs from the bundle")
	}
	requested := requirements{pinSteps: expected.Counted != "", limit: expected.StepLimit != "", observations: expected.Observations != "", abstract: expected.Format == abstractFormat, state: expected.State, spare: ownerOutputs(expected.Owners)}
	actual, result := pack.replay(expected.Output, requested, cache)
	expected.require(actual)
	if link.symbol != "" {
		link.check(pack.image, &result)
	}
	if extract != "" && (pack.region || pack.atomic) {
		writeData(extract, 0o644, pack.image)
	} else if extract != "" {
		writeData(extract, 0o755, pack.image)
	}
	return result
}

var libraryCommand func([]string)

func delivery(args []string) {
	if len(args) == 1 {
		switch args[0] {
		case "--help", "-h":
			fmt.Println(deliveryHelp)
			return
		case "--version", "-V":
			fmt.Println("pel-verify " + toolVersion + "  pel-hol-3  " + policyFormat)
			return
		}
	}
	if len(args) >= 4 && (args[0] == "--write-policy" || args[0] == "--pack" || args[0] == "--model-only") && args[2] == "-o" {
		_, err := os.Lstat(args[3])
		need(os.IsNotExist(err), "output must be a new file")
		serve := len(args) > 4 && args[4] == "--serve"
		if serve {
			args = append(args[:4:4], args[5:]...)
		}
		pack, output, bound := localProject(args[1], serve)
		if args[0] == "--write-policy" {
			need(len(args) == 4 || (len(args) == 5 && args[4] == "--pin-steps"), deliveryHelp)
			p := pack.localPolicy(output, bound, len(args) == 5, false, &modelReplay{})
			data := encoded(p)
			writeData(args[3], 0o644, data)
			fmt.Printf("Wrote %s for independent review. SHA256 %s\n", args[3], sum(data))
			if names := p.unseen(); len(names) > 0 {
				fmt.Printf("Only a hash of these statements is in the policy. They were not compared: %s\n", strings.Join(names, ", "))
			}
			return
		}
		only := args[0] == "--model-only"
		need(len(args) == 4 || (!only && len(args) == 6 && args[4] == "--model"), deliveryHelp)
		id := ""
		if len(args) == 6 {
			dir, err := os.MkdirTemp("", "pel-model-")
			must(err)
			defer os.RemoveAll(dir)
			model := loadModel(args[5], dir)
			if pack.function && len(model.files) < len(pack.model) {
				n := len(model.files)
				pack.proofs = append(append([]string(nil), pack.model[n:]...), pack.proofs...)
				pack.model = pack.model[:n]
			}
			need(model.id == fingerprint(pack.model), "shared model proof files differ from build")
			id = model.id
		}
		writeNew(args[3], 0o644, func(w io.Writer) { pack.write(w, id, only) })
		count := len(pack.model) + len(pack.proofs)
		if only {
			count = len(pack.model)
		} else if id != "" {
			count = len(pack.proofs)
		}
		fmt.Printf("Wrote %s with %d proof files. Verification pending.\n", args[3], count)
		return
	}
	var paths, policies []string
	var link functionLink
	var expected, extract, elf, modelPath string
	asJSON := false
	checking := ""
	for _, arg := range args {
		if arg == "--json" {
			deliveryError = func(why string) {
				failure := map[string]any{"verified": false, "error": why}
				if checking != "" {
					failure["bundle"] = checking
				}
				fmt.Print(string(encoded(failure)))
			}
		}
	}
	if libraryCommand != nil && len(args) > 0 && (args[0] == "--library" || args[0] == "--library-proofs" || args[0] == "--assemble-library" || args[0] == "--inspect-links" || args[0] == "--draft-library" || args[0] == "--draft-abstract") {
		libraryCommand(args)
		return
	}
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch a {
		case "--pair":
			need(i+2 < len(args), "expected --pair BUNDLE POLICY")
			paths = append(paths, args[i+1])
			policies = append(policies, args[i+2])
			i += 2
		case "--linked":
			i++
			need(i < len(args) && args[i] != "", "expected a linked executable")
			link.images = append(link.images, args[i])
		case "--policy", "--extract", "--elf", "--model", "--symbol", "--object", "--mach-object":
			i++
			need(i < len(args) && args[i] != "", "missing argument for "+a)
			dst := map[string]*string{"--policy": &expected, "--extract": &extract, "--elf": &elf, "--model": &modelPath, "--symbol": &link.symbol, "--object": &link.object, "--mach-object": &link.mach}[a]
			need(*dst == "", "duplicate option "+a)
			*dst = args[i]
		case "--json":
			asJSON = true
		default:
			need(!strings.HasPrefix(a, "-"), deliveryHelp)
			paths = append(paths, a)
		}
	}
	need(len(paths) > 0 && (len(paths) == 1 || (extract == "" && elf == "")), deliveryHelp)
	if link.symbol != "" || link.object != "" || link.mach != "" || len(link.images) > 0 {
		need(link.object == "" || link.mach == "", "choose either --object or --mach-object")
		need(validIdentifier(link.symbol) && (link.object != "" || link.mach != "" || len(link.images) > 0),
			"expected --symbol NAME and --object NEW_FILE, --mach-object NEW_FILE or --linked EXECUTABLE")
		need(len(paths) == 1 && len(policies) == 0 && extract == "" && elf == "", deliveryHelp)
	}
	var p policy
	if len(policies) == 0 {
		p = readPolicy(expected)
	} else {
		need(len(policies) == len(paths) && expected == "" && extract == "" && elf == "", "use --pair BUNDLE POLICY for each candidate, without --policy, --elf or --extract")
	}
	var model archiveModel
	if modelPath != "" {
		dir, err := os.MkdirTemp("", "pel-model-")
		must(err)
		defer os.RemoveAll(dir)
		model = loadModel(modelPath, dir)
	}
	cache := &modelReplay{}
	var results []replayResult
	for i, path := range paths {
		checking = path
		if len(policies) > 0 {
			p = readPolicy(policies[i])
		}
		results = append(results, verifyOne(path, p, cache, model, extract, elf, link))
	}
	if asJSON {
		if len(results) == 1 && len(policies) == 0 {
			fmt.Print(string(encoded(results[0])))
		} else {
			fmt.Print(string(encoded(results)))
		}
		return
	}
	for i, result := range results {
		target, label, hash := "Linux ARM64 batch", "ELF", result.ELF
		if result.Target == functionFormat || result.Target == portableFormat {
			target, label, hash = "ARM64 function", "Function", result.Function
			if result.Symbol != "" {
				fmt.Printf("Function symbol %s, checked %d linked callers.\n", result.Symbol, len(result.Linked))
			}
			if result.X86 != "" {
				target = "ARM64 and x86-64 functions"
				fmt.Printf("x86-64 function SHA256 %s\n", result.X86)
			}
		} else if result.Target == serviceFormat {
			target = "Linux ARM64 service"
		} else if result.Target == stateFormat {
			target = "Linux ARM64 stateful service"
		} else if result.Target == fileFormat {
			target = "Linux ARM64 file program"
		} else if result.Target == atomicFormat {
			target, label, hash = "ARM64 LSE atomic update", "Function", result.Function
			if result.Symbol != "" {
				fmt.Printf("Atomic symbol %s, checked %d linked callers.\n", result.Symbol, len(result.Linked))
			}
		} else if result.Target == regionFormat || result.Target == wordRegionFormat || result.Target == scopeFormat || result.Target == wordScopeFormat {
			target, label, hash = "Linux ARM64 region", "Function", result.Function
			if result.Target == scopeFormat || result.Target == wordScopeFormat {
				target = "Linux ARM64 scoped region"
			}
			if result.Symbol != "" {
				fmt.Printf("Region symbol %s, checked %d linked callers.\n", result.Symbol, len(result.Linked))
			}
		} else if result.Target == streamFormat {
			target = "Linux ARM64 stream program"
		} else if result.Target == commandFormat {
			target = "Linux ARM64 command"
		}
		fmt.Printf("Verified %s for %s, %d proofs, %d inferences, %d model proofs reused.\n", paths[i], target, result.Proofs, result.Steps, result.Shared)
		fmt.Printf("%s SHA256 %s\nPolicy SHA256 %s\n", label, hash, result.Policy)
	}
}
