package main

import (
	"archive/zip"
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func commandRejected(t *testing.T, reason string, f func()) {
	t.Helper()
	defer func() {
		got := recover()
		bad, ok := got.(Bad)
		if !ok || !strings.Contains(bad.why, reason) {
			t.Fatalf("expected rejection %q, got %v", reason, got)
		}
	}()
	f()
}

type commandFixture struct {
	report deliveryReport
	main   deliveryFreedom
	lock   string
	files  map[string][]byte
}

const commandTargetText = "Linux ARM64 command v1 (arguments, stdin 0, stdout 1, 1048576-byte output, no initial read)"
const streamTargetText = "Linux ARM64 stream v2 (stdin 0, stdout 1, 1048576-byte output, no initial read, excess result is exit status capped at 125)"
const commandMarks = "free code, work[0..]"

func commandLockLine(key, text string) string {
	return key + " " + sum([]byte(strings.Join(strings.Fields(text), " "))) + "\n"
}

func (f *commandFixture) setLock(lock string) {
	f.lock = lock
	f.report.Lock = sum([]byte(lock))
}

func newCommandFixture(mark string) *commandFixture {
	f := &commandFixture{files: make(map[string][]byte)}
	r, m := &f.report, &f.main
	must(json.Unmarshal([]byte(`{
		"schema":"pel-report-1", "shape":"command", "contract_theorem":"program_contract",
		"approval":"main-and-trusted", "exact":true, "assumptions":[], "open":[], "free":[],
		"targets":[{"target":"linux-arm64-command","entry_theorem":"program_traces","file":"reader.linux"}]
	}`), r))
	must(json.Unmarshal([]byte(`{
		"function":"main", "result":{"name":"code"}, "bytes":[{"owner":"work","fixed":"all"}], "exact_mode":[]
	}`), m))
	m.Marked = mark
	b := &m.Bytes[0]
	for _, part := range strings.Split(strings.TrimPrefix(mark, "free "), ", ") {
		switch {
		case part == "code":
			m.Result.Free = true
		case part == "work":
			b.Fixed, b.Free = "none shown", part
		case strings.HasPrefix(part, "work["):
			b.Fixed, b.Free = "below the free mark", part
		}
	}
	m.Result.Fixed = !m.Result.Free
	result, output := m.Result.Fixed, b.Fixed == "all"
	r.ResultFixed, r.BytesFixed, r.Fixed = &result, &output, result && output && mark == ""
	lock := "# pel approve: main and every trust fn\n" + commandLockLine("main.target", commandTargetText)
	if mark != "" {
		lock += commandLockLine("main.free", mark)
		r.Free = append(r.Free, "main: "+mark)
	}
	for _, def := range []struct{ key, text string }{
		{"requires", "define pel_main_requires (s_work:seq) (s_args:seq) =\n  sq_len s_work = 1048576;"},
		{"ensures", "define pel_main_ensures (s_work:seq) (s_args:seq) (t_work:seq) (v_code:num) (s_read:seq) (n_read:num) (s_write:seq) (n_write:num) =\n  v_code = 0;"},
		{"reads", "define pel_main_may (s_work:seq) (s_args:seq) (t:elog) (t1:elog) =\n  io_any  t t1;"},
		{"layout.allowed", "define pel_main_allowed a h t t1 = pel_main_may (sq_of (a 1) (view a h 0)) (sq_of (a 3) (view a h 2)) t t1;"},
		{"layout.call", `define pel_main_call s_work s_args t Q = contract_any (pel_main_requires s_work s_args) (\w v g. pel_main_ensures s_work s_args w v g) t Q;`},
		{"layout.spec", `define pel_main_spec U V r h t Q = evlog t /\ ?s_work s_args. pel_main_call s_work s_args t (\v w t1. Q v h t1);`},
		{"layout.writes", `define pel_main_writes = \r p. owned (UPDATE (UPDATE (\y. Dead) 0 Unique) 2 Shared) (lens r) r p;`},
	} {
		f.files["main_face.thy"] = append(f.files["main_face.thy"], def.text+"\n\n"...)
		lock += commandLockLine("main."+def.key, def.text)
	}
	m.Face = sum(f.files["main_face.thy"])
	f.setLock(lock)
	code := []byte{0xc0, 0x03, 0x5f, 0xd6}
	linux := append(make([]byte, 100+140), code...)
	image := append(linuxHeader(len(linux), 2<<20), linux...)
	f.files["program.bin"], f.files["linux.bin"], f.files["reader.linux"] = code, linux, image
	r.Linked, r.Targets[0].SHA = uint64(len(code)), sum(image)
	for _, name := range []string{"traces", "main_facts"} {
		f.files[name+".lib"] = nil
		f.files[name+".holproof"] = []byte(name)
	}
	return f
}

func (f *commandFixture) project(t *testing.T) string {
	t.Helper()
	root := filepath.Join(t.TempDir(), "reader")
	dir := filepath.Join(root, "build")
	must(os.MkdirAll(dir, 0o700))
	must(os.WriteFile(filepath.Join(root, "approved.lock"), []byte(f.lock), 0o600))
	f.files["report.json"], f.files["main.freedom.json"] = encoded(f.report), encoded(f.main)
	for name, data := range f.files {
		must(os.WriteFile(filepath.Join(dir, name), data, 0o600))
	}
	return root
}

func TestCommandFreedom(t *testing.T) {
	for _, mark := range []string{commandMarks, "free work[0..], code", "free work[0..]", "free work[code..]", "free code", "free work", ""} {
		t.Run(mark, func(t *testing.T) {
			f := newCommandFixture(mark)
			p, owner, _ := localProject(f.project(t), false)
			if !p.command || p.stream || owner != "work" || !bytes.Equal(p.image, f.files["reader.linux"]) ||
				len(p.proofs) != 2 || filepath.Base(p.proofs[0]) != "traces.holproof" || filepath.Base(p.proofs[1]) != "main_facts.holproof" {
				t.Fatal("unexpected command target, output, image or proof roots")
			}
		})
	}
	f := newCommandFixture(commandMarks)
	f.main.Result.Fixed, *f.report.ResultFixed = true, true
	f.main.Bytes[0].Fixed, *f.report.BytesFixed = "all", true
	localProject(f.project(t), false)
}

func TestCommandContract(t *testing.T) {
	for _, change := range []struct{ name, from, to string }{
		{"requires", "1048576", "1048575"},
		{"ensures", "v_code = 0", "v_code = 1"},
		{"may", "io_any  t t1", "io_any  t1 t"},
		{"allowed", "view a h 2", "view a h 0"},
		{"call", "pel_main_requires s_work s_args", "pel_main_requires s_args s_work"},
		{"spec", "pel_main_call s_work s_args t (", "pel_main_call s_args s_work t ("},
		{"writes", "2 Shared", "2 Unique"},
	} {
		t.Run(change.name, func(t *testing.T) {
			f := newCommandFixture(commandMarks)
			f.files["main_face.thy"] = bytes.Replace(f.files["main_face.thy"], []byte(change.from), []byte(change.to), 1)
			f.main.Face = sum(f.files["main_face.thy"])
			commandRejected(t, "command contract differs from approval", func() { localProject(f.project(t), false) })
		})
	}
	for _, prefix := range []string{"define pel_main_writes ", "define\t  pel_main_writes\n  "} {
		t.Run("duplicate", func(t *testing.T) {
			f := newCommandFixture(commandMarks)
			face := append(f.files["main_face.thy"], prefix+"= \\r p. T;\n"...)
			f.files["main_face.thy"], f.main.Face = face, sum(face)
			commandRejected(t, "command contract differs from approval", func() { localProject(f.project(t), false) })
		})
	}
}

func TestCommandCallee(t *testing.T) {
	f := newCommandFixture(commandMarks)
	mainLock := f.lock
	f.report.Approval = "all"
	face := "define pel_take_requires (s_data:seq) = T;"
	free := deliveryFreedom{Function: "take", Face: sum([]byte(face)), Marked: "free n", Missing: []string{}}
	all := strings.Replace(f.lock, "main and every trust fn", "every function", 1)
	lock := all + commandLockLine("take.requires", face)
	f.setLock(lock + commandLockLine("take.free", free.Marked))
	localProject(f.project(t), false)
	f.files["take_face.thy"] = []byte(face)
	f.files["take.freedom.json"] = encoded(free)
	commandRejected(t, "free clause differs from approval", func() { localProject(f.project(t), false) })
	f.report.Free = append(f.report.Free, "take: free n")
	localProject(f.project(t), false)
	f.setLock(lock)
	commandRejected(t, "free clause differs from approval", func() { localProject(f.project(t), false) })
	f.setLock(all + commandLockLine("take.free", "free other"))
	commandRejected(t, "free clause differs from approval", func() { localProject(f.project(t), false) })
	f.report.Approval = "main-and-trusted"
	f.setLock(mainLock)
	localProject(f.project(t), false)
	f.files["take_face.thy"] = []byte(face + "\n")
	commandRejected(t, "callee freedom differs", func() { localProject(f.project(t), false) })
}

func TestStreamApprovalAndStartup(t *testing.T) {
	f := newCommandFixture("")
	f.report.Shape = "stream"
	f.report.Targets[0].Target = "linux-arm64-stream"
	setImage := func(prefix int) {
		linux := append(make([]byte, prefix), f.files["program.bin"]...)
		image := append(linuxHeader(len(linux), 1<<20), linux...)
		f.files["linux.bin"], f.files["reader.linux"] = linux, image
		f.report.Targets[0].SHA = sum(image)
	}
	setImage(140)
	v2 := commandLockLine("main.target", streamTargetText)
	old := commandLockLine("main.target", "Linux ARM64 stream v1 (stdin 0, stdout 1, 1048576-byte output, no initial read)")
	command := commandLockLine("main.target", commandTargetText)
	base := strings.Replace(f.lock, command, "", 1)
	f.setLock(base + v2)
	p, _, _ := localProject(f.project(t), false)
	if !p.stream || p.command || !bytes.Equal(p.image, f.files["reader.linux"]) {
		t.Fatal("unexpected stream target or image")
	}
	for _, lines := range []string{"", old, old + v2, v2 + old, v2 + v2, command, strings.Replace(v2, " ", "\t", 1)} {
		f.setLock(base + lines)
		commandRejected(t, "stream v2 target differs", func() { localProject(f.project(t), false) })
	}
	f.setLock(base + v2)
	setImage(112)
	commandRejected(t, "unexpected stream image layout", func() { localProject(f.project(t), false) })
	setImage(140)
	f.files["program.bin"][0] ^= 1
	commandRejected(t, "stream image differs from linked code", func() { localProject(f.project(t), false) })
}

func TestCommandRejectsInconsistentBuild(t *testing.T) {
	target := commandLockLine("main.target", commandTargetText)
	stream := commandLockLine("main.target", streamTargetText)
	timing := "program_ct"
	for _, test := range []struct {
		name, reason string
		change       func(*commandFixture)
	}{
		{"trusted", "does not allow trusted", func(f *commandFixture) { f.report.Assumptions = []string{"read"} }},
		{"open", "requires exact contracts", func(f *commandFixture) { f.report.Open = []string{"main: code"} }},
		{"inexact", "requires exact contracts", func(f *commandFixture) { f.report.Exact = false }},
		{"spare", "requires exact contracts", func(f *commandFixture) { f.report.OwnerSpare = f.report.Free }},
		{"timing", "invalid command report", func(f *commandFixture) { f.report.Timing = &timing }},
		{"step-limit", "invalid command report", func(f *commandFixture) { f.report.StepLimit = []uint32{1, 0} }},
		{"contract", "invalid command report", func(f *commandFixture) { f.report.Contract = "program_status" }},
		{"entry", "missing or oversized ARM64", func(f *commandFixture) { f.report.Targets[0].Entry = "program_status" }},
		{"stream-target", "missing or oversized ARM64", func(f *commandFixture) { f.report.Targets[0].Target = "linux-arm64-stream" }},
		{"stream-free", "no free or open results", func(f *commandFixture) { f.report.Shape = "stream" }},
		{"duplicate-target", "invalid command report", func(f *commandFixture) { f.report.Targets = append(f.report.Targets, f.report.Targets[0]) }},
		{"missing-target", "invalid command report", func(f *commandFixture) { f.report.Targets = nil }},
		{"filename", "unexpected executable name", func(f *commandFixture) { f.report.Targets[0].File = "other.linux" }},
		{"stale-image", "executable changed", func(f *commandFixture) { f.files["reader.linux"][0] ^= 1 }},
		{"wrong-data-size", "command image layout", func(f *commandFixture) {
			image := f.files["reader.linux"]
			copy(image, linuxHeader(len(image)-256, 1<<20))
			f.report.Targets[0].SHA = sum(image)
		}},
		{"linked-size", "command image layout", func(f *commandFixture) { f.report.Linked += 4 }},
		{"startup", "differs from linked code", func(f *commandFixture) { f.files["linux.bin"][0] ^= 1 }},
		{"program", "differs from linked code", func(f *commandFixture) { f.files["program.bin"][0] ^= 1 }},
		{"stale-lock", "approval changed", func(f *commandFixture) { f.lock += "\n" }},
		{"wrong-scope", "approval scope", func(f *commandFixture) { f.report.Approval = "all" }},
		{"duplicate-approval", "duplicate command approval", func(f *commandFixture) { f.setLock(f.lock + target) }},
		{"stream-approval", "target differs from approval", func(f *commandFixture) { f.setLock(strings.Replace(f.lock, target, stream, 1)) }},
		{"malformed-hash", "approval digest", func(f *commandFixture) { f.setLock(f.lock + "take.requires 123\n") }},
		{"trusted-lock", "includes a trusted", func(f *commandFixture) { f.setLock(f.lock + commandLockLine("take.assumption", "trust fn take")) }},
		{"loose-lock", "incompatible command approval", func(f *commandFixture) { f.setLock(f.lock + commandLockLine("main.exact_mode", "exact = false")) }},
		{"missing-approval", "contract differs from approval", func(f *commandFixture) { f.setLock(strings.Replace(f.lock, "main.reads ", "take.reads ", 1)) }},
		{"duplicate-mark", "duplicate command free", func(f *commandFixture) { f.report.Free = append(f.report.Free, f.report.Free[0]) }},
		{"wrong-mark", "free clause differs from approval", func(f *commandFixture) { f.report.Free[0] = "main: free work" }},
		{"missing-mark", "main freedom differs", func(f *commandFixture) { f.main.Marked = "" }},
		{"missing-slot", "main freedom differs", func(f *commandFixture) { f.main.Bytes = nil }},
		{"duplicate-slot", "main freedom differs", func(f *commandFixture) { f.main.Bytes = append(f.main.Bytes, f.main.Bytes[0]) }},
		{"alias", "invalid command output", func(f *commandFixture) { f.main.Result.Name = "work" }},
		{"unmarked-result", "invalid command output", func(f *commandFixture) { f.main.Result.Free = false }},
		{"missing-range", "output needs a free mark", func(f *commandFixture) { f.main.Bytes[0].Free = "" }},
		{"wrong-owner", "invalid command output free mark", func(f *commandFixture) { f.main.Bytes[0].Free = "args[0..]" }},
		{"wrong-cut", "unexpected command free clause", func(f *commandFixture) { f.main.Bytes[0].Free = "work[1..]" }},
		{"invalid-cut", "invalid command output free mark", func(f *commandFixture) { f.main.Bytes[0].Free = "work[..]" }},
		{"missing-fact", "main freedom differs", func(f *commandFixture) { f.main.Missing = []string{"result"} }},
		{"result-fixed", "uniqueness differs", func(f *commandFixture) { *f.report.ResultFixed = true }},
		{"bytes-fixed", "uniqueness differs", func(f *commandFixture) { f.report.BytesFixed = nil }},
		{"main-fixed", "uniqueness differs", func(f *commandFixture) { f.report.Fixed = true }},
		{"stale-face", "freedom differs from its contract", func(f *commandFixture) { f.main.Face = sum(nil) }},
		{"missing-traces", "traces.lib", func(f *commandFixture) { delete(f.files, "traces.lib") }},
		{"missing-facts", "main_facts.lib", func(f *commandFixture) { delete(f.files, "main_facts.lib") }},
	} {
		t.Run(test.name, func(t *testing.T) {
			f := newCommandFixture(commandMarks)
			test.change(f)
			root := f.project(t)
			commandRejected(t, test.reason, func() { localProject(root, false) })
		})
	}
	f := newCommandFixture("")
	f.main.Result.Name = "other"
	commandRejected(t, "freedom names differ", func() { localProject(f.project(t), false) })
	f.main.Result.Name, f.main.Bytes[0].Owner = "code", "args"
	commandRejected(t, "freedom names differ", func() { localProject(f.project(t), false) })
	f.main.Bytes[0].Owner = "work"
	commandRejected(t, "service delivery", func() { localProject(f.project(t), true) })
}

func TestCommandPackage(t *testing.T) {
	pack, _, _ := localProject(newCommandFixture(commandMarks).project(t), false)
	bundle := func() string {
		path := filepath.Join(t.TempDir(), "delivery.zip")
		f, err := os.Create(path)
		must(err)
		pack.write(f, "", false)
		must(f.Close())
		return path
	}
	path := bundle()
	got := unpack(path, t.TempDir(), archiveModel{})
	if !got.command || got.stream || !bytes.Equal(got.image, pack.image) || len(got.proofs) != len(pack.proofs) {
		t.Fatal("command package lost its target, executable or proofs")
	}
	for i, proof := range got.proofs {
		if !bytes.Equal(readFile(proof), readFile(pack.proofs[i])) {
			t.Fatalf("proof %d changed in transit", i)
		}
	}
	mismatch := func(path, format string) {
		commandRejected(t, "bundle target differs from policy", func() {
			verifyOne(path, policy{Format: format}, &modelReplay{}, archiveModel{}, "", "", functionLink{})
		})
	}
	mismatch(path, streamFormat)
	mismatch(path, policyFormat)
	other := filepath.Join(t.TempDir(), "other.elf")
	must(os.WriteFile(other, got.image[:len(got.image)-4], 0o600))
	commandRejected(t, "supplied ELF differs from the bundle", func() {
		verifyOne(path, policy{Format: commandFormat}, &modelReplay{}, archiveModel{}, "", other, functionLink{})
	})
	pack.command = false
	mismatch(bundle(), commandFormat)
	pack.stream = true
	mismatch(bundle(), commandFormat)
}

func TestCommandArchiveShape(t *testing.T) {
	for _, test := range []struct{ first, second, reason string }{
		{"argv.elf", "proofs/0000.holproof", "expected ARM64 code first"},
		{"command.elf", "command.elf", "unexpected or missing proof"},
		{"command.elf", "stream.elf", "unexpected or missing proof"},
		{"command.elf", "program.x86_64", "expected x86-64 function"},
		{"command.elf", "model/0000.holproof", "missing project proofs"},
		{"command.elf", "proofs/0001.holproof", "unexpected or missing proof"},
	} {
		var buf bytes.Buffer
		z := zip.NewWriter(&buf)
		for _, name := range []string{test.first, test.second} {
			w, err := z.Create(name)
			must(err)
			_, err = w.Write([]byte(name))
			must(err)
		}
		must(z.Close())
		path := filepath.Join(t.TempDir(), "malformed.zip")
		writeData(path, 0o600, buf.Bytes())
		commandRejected(t, test.reason, func() { unpack(path, t.TempDir(), archiveModel{}) })
	}
}

func TestCommandSharedModel(t *testing.T) {
	base := newDelta()
	base.consts["command_status"] = 1
	base.named["stream_told_exit"] = frozen{}
	commandModel(base)
	for _, name := range []string{"program_machine", "linux_machine", "program_allowed", "program_ensures", "pel_main_spec"} {
		base.consts[name] = 1
		commandRejected(t, "command definition in shared model", func() { commandModel(base) })
		delete(base.consts, name)
	}
	for _, name := range []string{"program_contract", "program_traces", "program_status", "linux_made", "pel_main_steps"} {
		base.named[name] = frozen{}
		commandRejected(t, "command theorem in shared model", func() { commandModel(base) })
		delete(base.named, name)
	}
}

func TestEventStack(t *testing.T) {
	for _, target := range []struct{ format, output string }{{commandFormat, "workspace"}, {streamFormat, "out"}} {
		t.Run(target.format, func(t *testing.T) {
			read := func(p policy) policy {
				path := filepath.Join(t.TempDir(), "policy.json")
				writeData(path, 0o600, encoded(p))
				return readPolicy(path)
			}
			p := policy{Format: target.format, Output: target.output}
			for _, n := range []uint64{0, 16, 96, 1<<63 - 16} {
				p.Stack = n
				checkEventStack(n)
				read(p).require(p)
			}
			for _, n := range []uint64{1, 8, 17, 1<<63 - 1, 1 << 63, 1<<64 - 16, 1<<64 - 1} {
				p.Stack = n
				commandRejected(t, "invalid command or stream stack", func() { checkEventStack(n) })
				commandRejected(t, "invalid command or stream stack", func() { read(p) })
			}
			p.Stack = 16
			expected := read(p)
			p.Stack = 32
			commandRejected(t, "stack requirement differs", func() { expected.require(p) })
		})
	}
}

func TestStreamPolicyVersion(t *testing.T) {
	read := func(data []byte) policy {
		path := filepath.Join(t.TempDir(), "policy.json")
		writeData(path, 0o600, data)
		return readPolicy(path)
	}
	p := policy{Format: "pel-linux-arm64-stream-2", Output: "out"}
	if streamFormat != p.Format {
		t.Fatal("expected the v2 stream format")
	}
	raw := encoded(p)
	read(raw).require(p)
	legacy := policy{Format: "pel-linux-arm64-stream-1", Output: "out"}
	commandRejected(t, "stream v1 policy", func() { read(encoded(legacy)) })
	commandRejected(t, "unexpected policy format", func() { p.require(legacy) })
	duplicate := bytes.Replace(raw, []byte(`"format":`), []byte(`"format": "pel-linux-arm64-stream-1", "format":`), 1)
	commandRejected(t, "canonical Pel policy", func() { read(duplicate) })
	for _, label := range []string{"pel-linux-arm64-stream-02", "pel-linux-arm64-STREAM-2", "pel-linux-arm64-stream-3"} {
		commandRejected(t, "canonical Pel policy", func() { read(encoded(policy{Format: label})) })
	}
	for _, other := range []policy{
		{Format: "pel-linux-arm64-command-1"},
		{Format: "pel-linux-arm64-serve-1"},
		{Format: "pel-linux-arm64-serve-state-1", State: "state"},
		{Format: "pel-linux-arm64-file-1", State: "state"},
		{Format: "pel-linux-arm64-region-1"},
		{Format: "pel-linux-arm64-region64-1"},
		{Format: "pel-linux-arm64-scope-1"},
		{Format: "pel-linux-arm64-scope64-1"},
	} {
		read(encoded(other)).require(other)
	}
}

func TestCommandPolicy(t *testing.T) {
	read := func(data []byte) policy {
		path := filepath.Join(t.TempDir(), "policy.json")
		writeData(path, 0o600, data)
		return readPolicy(path)
	}
	p := policy{Format: commandFormat, Output: "workspace", Claims: map[string]string{"program_status": sum([]byte("status"))}}
	raw := encoded(p)
	expected := read(raw)
	expected.require(p)
	duplicate := bytes.Replace(raw, []byte(`"program_status":`), []byte(`"program_status": "other", "program_status":`), 1)
	commandRejected(t, "canonical Pel policy", func() { read(duplicate) })
	for _, wrong := range []policy{{Format: commandFormat, State: "buffer"}, {Format: commandFormat, X86: "foreign"}} {
		commandRejected(t, "canonical Pel policy", func() { read(encoded(wrong)) })
	}
	p.Claims["program_status"] = sum([]byte("different"))
	commandRejected(t, "program_status differs", func() { expected.require(p) })
	delete(p.Claims, "program_status")
	commandRejected(t, "policy details", func() { expected.require(p) })
	commandRejected(t, "program_status differs", func() { p.require(expected) })
}
