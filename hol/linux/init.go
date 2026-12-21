package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"syscall"
	"time"
	"unsafe"
)

type test struct {
	Name, Binary, InputFile, Pipe            string
	Input, Output, Errors                    []byte
	ErrCheck                                 bool
	Extra, ExtraWant                         [][]byte
	Named, Made                              map[string][]byte
	Links                                    map[string]string
	Dirs                                     []string
	Args                                     []string
	Endpoints                                []string
	Control                                  string
	ExtraCheck                               []bool
	Failure, Terminal, Socket, Quota, Rounds bool
	Full, ReadError, Rosetta, Profile        bool
	Code                                     int
	Handled, WouldBlock, WriteError          bool
	File                                     *fileTest
}

type fileTest struct {
	Before, After []byte
	Resume        bool
	Status        int
	Mode          string
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func terminal() (*os.File, *os.File) {
	master, err := os.OpenFile("/dev/pts/ptmx", os.O_RDWR|syscall.O_NOCTTY, 0)
	must(err)
	index := uint32(0)
	for _, op := range []uintptr{syscall.TIOCSPTLCK, syscall.TIOCGPTN} {
		_, _, e := syscall.Syscall(syscall.SYS_IOCTL, master.Fd(), op, uintptr(unsafe.Pointer(&index)))
		if e != 0 {
			panic(e)
		}
	}
	slave, err := os.OpenFile(fmt.Sprintf("/dev/pts/%d", index), os.O_RDWR|syscall.O_NOCTTY, 0)
	must(err)
	return master, slave
}

func socketTest(cmd *exec.Cmd, t test) ([]byte, error) {
	pair, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_STREAM|syscall.SOCK_CLOEXEC, 0)
	must(err)
	peer := os.NewFile(uintptr(pair[0]), "peer")
	defer peer.Close()
	service := os.NewFile(uintptr(pair[1]), "service")
	cmd.Stdin = service
	err = cmd.Start()
	service.Close()
	must(err)
	written := make(chan error, 1)
	go func() {
		_, err := peer.Write(t.Input)
		if err == nil {
			err = syscall.Shutdown(pair[0], syscall.SHUT_WR)
		}
		written <- err
	}()
	data, err := io.ReadAll(io.LimitReader(peer, int64(len(t.Output))+1))
	status := cmd.Wait()
	must(<-written)
	must(err)
	return data, status
}

func roundTest(cmd *exec.Cmd, t test) ([]byte, error) {
	in, err := cmd.StdinPipe()
	must(err)
	out, err := cmd.StdoutPipe()
	must(err)
	must(cmd.Start())
	answer := make([]byte, len(t.Input))
	for i := range t.Input {
		_, err := in.Write(t.Input[i : i+1])
		must(err)
		_, err = io.ReadFull(out, answer[i:i+1])
		must(err)
	}
	must(in.Close())
	extra, err := io.ReadAll(io.LimitReader(out, 1))
	must(err)
	return append(answer, extra...), cmd.Wait()
}

func pipeTest(ctx context.Context, first *exec.Cmd, t test) ([]byte, error) {
	r, w, err := os.Pipe()
	must(err)
	second := exec.CommandContext(ctx, "/"+t.Pipe)
	second.Dir = first.Dir
	first.Stdout = w
	second.Stdin = r
	var output bytes.Buffer
	second.Stdout = &output
	must(second.Start())
	must(r.Close())
	err = first.Start()
	must(w.Close())
	if err == nil {
		err = first.Wait()
	}
	last := second.Wait()
	if err != nil {
		return nil, err
	}
	return output.Bytes(), last
}

func interruptTest(cmd *exec.Cmd, t test) ([]byte, error) {
	in, err := cmd.StdinPipe()
	must(err)
	defer in.Close()
	out, err := cmd.StdoutPipe()
	must(err)
	must(cmd.Start())
	_, err = in.Write(t.Input)
	must(err)
	answer := make([]byte, len(t.Output))
	_, err = io.ReadFull(out, answer)
	must(err)
	must(cmd.Process.Kill())
	err = cmd.Wait()
	if cmd.ProcessState.Sys().(syscall.WaitStatus).Signal() != syscall.SIGKILL {
		panic(t.Name + " did not stop on SIGKILL")
	}
	return answer, err
}

func fileProgram(cmd *exec.Cmd, t test) {
	f := t.File
	path := cmd.Dir + "/journal"
	if !f.Resume {
		must(os.WriteFile(path, f.Before, 0600))
	}
	var journal *os.File
	var err error
	switch f.Mode {
	case "missing":
	case "sync-error":
		var w *os.File
		journal, w, err = os.Pipe()
		must(err)
		must(w.Close())
	case "write-only":
		journal, err = os.OpenFile(path, os.O_WRONLY|os.O_APPEND, 0)
	case "read-only":
		journal, err = os.Open(path)
	default:
		journal, err = os.OpenFile(path, os.O_RDWR|os.O_APPEND, 0)
	}
	must(err)
	if journal != nil {
		defer journal.Close()
		cmd.ExtraFiles = []*os.File{journal}
	}
	var output []byte
	if f.Mode == "interrupt" {
		output, err = interruptTest(cmd, t)
	} else if f.Mode == "rounds" {
		output, err = roundTest(cmd, t)
	} else {
		if f.Mode == "read-error" {
			dir, e := os.Open("/tmp")
			must(e)
			defer dir.Close()
			cmd.Stdin = dir
		} else {
			cmd.Stdin = bytes.NewReader(t.Input)
		}
		if f.Mode == "output-error" {
			ro, e := os.Open(path)
			must(e)
			defer ro.Close()
			cmd.Stdout = ro
			err = cmd.Run()
		} else {
			output, err = cmd.Output()
		}
	}
	got, e := os.ReadFile(path)
	must(e)
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != f.Status || (err != nil) != (f.Status != 0) ||
		!bytes.Equal(output, t.Output) || !bytes.Equal(got, f.After) {
		panic(fmt.Sprintf("%s returned %v, %d output bytes, %d file bytes, expected status %d, %d and %d",
			t.Name, err, len(output), len(got), f.Status, len(t.Output), len(f.After)))
	}
}

func checkMade(dir string, t test) {
	for name, want := range t.Made {
		got, err := os.ReadFile(dir + "/" + name)
		if err != nil || !bytes.Equal(got, want) {
			panic(fmt.Sprintf("%s left %d bytes (%x) in %s (%v), expected %d bytes (%x)", t.Name, len(got), got[:min(len(got), 24)], name, err, len(want), want[:min(len(want), 24)]))
		}
	}
}

func check(t test) {
	start := time.Now()
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, "/"+t.Binary, t.Args...)
	if t.Rosetta {
		cmd = exec.CommandContext(ctx, "/rosetta/rosetta", "/"+t.Binary)
	}
	cmd.Dir = "/tmp"
	if len(t.Endpoints) > 0 {
		checkEndpoints(cmd, t)
		return
	}
	if t.Quota || t.Full || t.File != nil && t.File.Mode == "quota" {
		dir, err := os.MkdirTemp("/tmp", "quota")
		must(err)
		defer os.Remove(dir)
		must(syscall.Mount("tmpfs", dir, "tmpfs", 0, "size=4096"))
		defer syscall.Unmount(dir, 0)
		cmd.Dir = dir
	}
	if len(t.Named) > 0 || len(t.Made) > 0 || len(t.Links) > 0 || len(t.Dirs) > 0 {
		dir, err := os.MkdirTemp(cmd.Dir, "named")
		must(err)
		defer os.RemoveAll(dir)
		for _, name := range t.Dirs {
			must(os.Mkdir(dir+"/"+name, 0700))
		}
		for name, data := range t.Named {
			must(os.WriteFile(dir+"/"+name, data, 0600))
		}
		for name, old := range t.Links {
			must(os.Link(dir+"/"+old, dir+"/"+name))
		}
		cmd.Dir = dir
	}
	if t.File != nil {
		fileProgram(cmd, t)
		checkMade(cmd.Dir, t)
		return
	}
	for i, data := range t.Extra {
		f, err := os.CreateTemp("/tmp", "extra")
		must(err)
		defer os.Remove(f.Name())
		defer f.Close()
		if i < len(t.ExtraCheck) && t.ExtraCheck[i] {
			want, number := t.ExtraWant[i], 3+i
			defer func() {
				if r := recover(); r != nil {
					panic(r)
				}
				got, err := os.ReadFile(f.Name())
				must(err)
				if !bytes.Equal(got, want) {
					panic(fmt.Sprintf("%s left %d bytes (%x) in descriptor %d, expected %d bytes (%x)", t.Name, len(got), got[:min(len(got), 24)], number, len(want), want[:min(len(want), 24)]))
				}
			}()
		}
		_, err = f.Write(data)
		must(err)
		_, err = f.Seek(0, 0)
		must(err)
		cmd.ExtraFiles = append(cmd.ExtraFiles, f)
	}
	if t.WouldBlock {
		var pipe [2]int
		must(syscall.Pipe2(pipe[:], syscall.O_CLOEXEC))
		r, w := os.NewFile(uintptr(pipe[0]), "reader"), os.NewFile(uintptr(pipe[1]), "writer")
		defer r.Close()
		defer w.Close()
		must(syscall.SetNonblock(pipe[0], true))
		n, err := w.Write(t.Input)
		must(err)
		if n != len(t.Input) {
			panic("incomplete nonblocking fixture")
		}
		cmd.Stdin = r
	} else if t.ReadError || t.Handled {
		f, err := os.Open("/tmp")
		must(err)
		defer f.Close()
		cmd.Stdin = f
	} else if t.Terminal {
		master, slave := terminal()
		defer master.Close()
		defer slave.Close()
		cmd.Stdin = slave
		_, err := master.Write(t.Input)
		must(err)
	} else if t.InputFile != "" {
		f, err := os.Open("/" + t.InputFile)
		must(err)
		defer f.Close()
		cmd.Stdin = f
	} else if !t.Rounds {
		cmd.Stdin = bytes.NewReader(t.Input)
	}
	var stdout []byte
	var err error
	var errors bytes.Buffer
	if t.ErrCheck {
		cmd.Stderr = &errors
	}
	if t.Pipe != "" {
		stdout, err = pipeTest(ctx, cmd, t)
	} else if t.Socket {
		stdout, err = socketTest(cmd, t)
	} else if t.Rounds {
		stdout, err = roundTest(cmd, t)
	} else if t.WriteError {
		f, e := os.Open("/tmp")
		must(e)
		defer f.Close()
		cmd.Stdout = f
		err = cmd.Run()
	} else if t.Full {
		f, e := os.CreateTemp(cmd.Dir, "response")
		must(e)
		cmd.Stdout = f
		err = cmd.Run()
		must(f.Close())
		stdout, e = os.ReadFile(f.Name())
		must(e)
	} else {
		stdout, err = cmd.Output()
	}
	if ctx.Err() != nil {
		panic(t.Name + " timed out")
	}
	checkMade(cmd.Dir, t)
	if t.ErrCheck && !bytes.Equal(errors.Bytes(), t.Errors) {
		panic(fmt.Sprintf("%s wrote %d bytes (%x) to stderr, expected %d bytes (%x)", t.Name, errors.Len(), errors.Bytes()[:min(errors.Len(), 24)], len(t.Errors), t.Errors[:min(len(t.Errors), 24)]))
	}
	if t.Full || t.ReadError || t.WriteError {
		want := 2
		if t.Code != 0 {
			want = t.Code
		}
		if err == nil || cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != want || !bytes.Equal(stdout, t.Output) {
			panic(fmt.Sprintf("%s returned %v and %d bytes, expected exit %d and %d bytes", t.Name, err, len(stdout), want, len(t.Output)))
		}
		return
	}
	if t.Failure && err != nil && cmd.ProcessState != nil && t.Code != 0 && cmd.ProcessState.ExitCode() != t.Code {
		panic(fmt.Sprintf("%s exited with status %d, expected %d", t.Name, cmd.ProcessState.ExitCode(), t.Code))
	}
	if t.Failure && err != nil && cmd.ProcessState != nil && cmd.ProcessState.ExitCode() > 0 && bytes.Equal(stdout, t.Output) {
		return
	}
	if err != nil || t.Failure || !bytes.Equal(stdout, t.Output) {
		panic(fmt.Sprintf("%s returned %v and %d bytes (%x), expected %d bytes (%x)", t.Name, err, len(stdout), stdout[:min(len(stdout), 24)], len(t.Output), t.Output[:min(len(t.Output), 24)]))
	}
	if t.Profile {
		usage := cmd.ProcessState.SysUsage().(*syscall.Rusage)
		cpu := cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
		fmt.Printf("PEL LINUX PROFILE %s %d %d %d\n", t.Name, time.Since(start).Nanoseconds(), cpu.Nanoseconds(), usage.Maxrss)
	}
}

func verify() {
	cmd := exec.Command("/pel-verify", "/candidate.pack", "--policy", "/policy.json", "--extract", "/tmp/checked", "--json")
	output, err := cmd.CombinedOutput()
	if err != nil {
		panic(fmt.Sprintf("Linux receiver: %v: %s", err, output))
	}
	var result struct {
		Verified   bool   `json:"verified"`
		Inferences int    `json:"inference_steps"`
		ELF        string `json:"elf_sha256"`
	}
	must(json.Unmarshal(output, &result))
	if !result.Verified || result.Inferences < 1 {
		panic("incomplete verification")
	}
	fmt.Printf("PEL LINUX VERIFIED %d %s\n", result.Inferences, result.ELF)
}

func verifyPlan(data []byte, label string) {
	var kits []struct {
		Kit, Policy, Expected, Extract, Model, Symbol string
		Linked                                        []string
	}
	must(json.Unmarshal(data, &kits))
	for _, k := range kits {
		args := []string{"--library", k.Kit, "--policy", k.Policy, "--json"}
		if k.Symbol != "" {
			args = []string{k.Kit, "--policy", k.Policy, "--symbol", k.Symbol, "--json"}
		} else if k.Extract != "" {
			args = []string{k.Kit, "--policy", k.Policy, "--extract", k.Extract, "--json"}
		}
		if k.Model != "" {
			args = append(args, "--model", k.Model)
		}
		for _, name := range k.Linked {
			args = append(args, "--linked", name)
		}
		actual, err := exec.Command("/pel-verify", args...).CombinedOutput()
		if err != nil {
			panic(fmt.Sprintf("Linux receiver %s: %v: %s", k.Kit, err, actual))
		}
		expected, err := os.ReadFile(k.Expected)
		must(err)
		if !bytes.Equal(expected, actual) {
			panic(fmt.Sprintf("Linux receipt for %s differs (%d vs %d bytes)", k.Kit, len(actual), len(expected)))
		}
		fmt.Printf("PEL LINUX CHECKED %s %d\n", k.Kit, len(k.Linked))
	}
	fmt.Println("PEL LINUX", label, len(kits))
}

type production struct {
	Project, Source, Policy, Receipt, Symbol string
	Linked                                   []string
	Lock, Review                             []byte
	Serve                                    bool
	Sample                                   test
}

const linuxTools = "/Linux Pel"

func pel(reject string, args ...string) []byte {
	cmd := exec.Command(linuxTools+"/bin/pel", args...)
	cmd.Dir = "/tmp"
	cmd.Env = []string{"HOME=/tmp", "PATH=" + linuxTools + "/bin", "PEL_APPROVED=1", "PEL_CACHE=/tmp/model cache", "PEL_JOBS=2"}
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	if reject == "" && err == nil {
		return stdout.Bytes()
	}
	log := stdout.String() + stderr.String()
	if reject != "" && cmd.ProcessState != nil && cmd.ProcessState.ExitCode() == 1 && bytes.Contains([]byte(log), []byte(reject)) {
		return nil
	}
	panic(fmt.Sprintf("pel %q: %v, expected %q: %s", args, err, reject, log[max(0, len(log)-2400):]))
}

func produce(p production) {
	dir, err := os.MkdirTemp("/tmp", "work ")
	must(err)
	defer os.RemoveAll(dir)
	project := dir + "/" + p.Project
	inputs := p.Source
	if inputs == "" {
		inputs = linuxTools + "/share/pel/examples/" + p.Project
	}
	must(os.CopyFS(project, os.DirFS(inputs)))
	must(os.WriteFile(project+"/approved.lock", p.Lock, 0600))
	must(os.WriteFile(project+"/approved.text", p.Review, 0600))
	start := time.Now()
	pel("", "build", project)
	first := time.Since(start)
	var report struct {
		Lock  string `json:"lock_sha256"`
		Exact bool   `json:"exact"`
	}
	must(json.Unmarshal(pel("", "report", project, "--json"), &report))
	if !report.Exact || report.Lock != fmt.Sprintf("%x", sha256.Sum256(p.Lock)) {
		panic("Linux build changed the approval for " + p.Project)
	}
	start = time.Now()
	pel("", "build", project)
	warm := time.Since(start)
	bundle := dir + "/new.pack"
	args := []string{"pack", project, "-o", bundle}
	suffix := ".linux"
	if p.Symbol != "" {
		suffix = ""
	} else if p.Serve {
		args = append(args, "--serve")
		suffix = ".serve"
	}
	pel("", args...)
	image := project + "/build/" + p.Project + suffix
	verify := []string{"verify", bundle, "--policy", p.Policy, "--json"}
	if p.Symbol == "" {
		verify = append(verify, "--elf", image, "--extract", dir+"/checked")
		p.Sample.Binary = dir[1:] + "/checked"
	} else {
		verify = append(verify, "--symbol", p.Symbol)
		for _, name := range p.Linked {
			verify = append(verify, "--linked", name)
		}
	}
	actual := pel("", verify...)
	if p.Symbol != "" {
		var receipt struct {
			Body string `json:"function_sha256"`
		}
		must(json.Unmarshal(actual, &receipt))
		contents, err := os.ReadFile(image)
		must(err)
		if receipt.Body != fmt.Sprintf("%x", sha256.Sum256(contents)) {
			panic("Linux function image differs for " + p.Project)
		}
	}
	expected, err := os.ReadFile(p.Receipt)
	must(err)
	if !bytes.Equal(expected, actual) {
		panic(fmt.Sprintf("Linux producer receipt differs for %s\n%s\n%s", p.Project, expected, actual))
	}
	check(p.Sample)
	main := project + "/main.pel"
	source, err := os.ReadFile(main)
	must(err)
	must(os.WriteFile(main, append(source, '\n'), 0600))
	pel("stale build receipt", "pack", project, "-o", dir+"/stale.pack")
	if _, err := os.Stat(dir + "/stale.pack"); !os.IsNotExist(err) {
		panic("stale delivery for " + p.Project)
	}
	fmt.Printf("PEL LINUX PRODUCED %s%s %d %d %x\n", p.Project, suffix, first.Milliseconds(), warm.Milliseconds(), sha256.Sum256(actual))
}

func main() {
	syscall.Mount("devtmpfs", "/dev", "devtmpfs", 0, "")
	if console, err := os.OpenFile("/dev/console", os.O_RDWR, 0); err == nil {
		must(syscall.Dup3(int(console.Fd()), 1, 0))
		must(syscall.Dup3(int(console.Fd()), 2, 0))
		must(console.Close())
	}
	os.Mkdir("/dev/pts", 0755)
	defer func() {
		if e := recover(); e != nil {
			fmt.Println("PEL LINUX ERROR", e)
		}
		time.Sleep(100 * time.Millisecond)
		syscall.Reboot(syscall.LINUX_REBOOT_CMD_POWER_OFF)
		for {
			time.Sleep(time.Second)
		}
	}()
	must(syscall.Mount("proc", "/proc", "proc", 0, ""))
	must(syscall.Mount("devpts", "/dev/pts", "devpts", 0, "newinstance,ptmxmode=0666"))
	builds, err := os.ReadFile("/builds.json")
	space := "size=384m"
	if err == nil {
		space = "size=1600m"
	} else if !os.IsNotExist(err) {
		panic(err)
	}
	must(syscall.Mount("tmpfs", "/tmp", "tmpfs", 0, space))
	version, err := os.ReadFile("/proc/sys/kernel/osrelease")
	must(err)
	fmt.Printf("Pel tests on %s %s %s", runtime.GOOS, runtime.GOARCH, version)
	if builds != nil {
		var inputs []production
		must(json.Unmarshal(builds, &inputs))
		for _, p := range inputs {
			produce(p)
		}
		fmt.Println("PEL LINUX PRODUCERS", len(inputs))
	}
	if plan, err := os.ReadFile("/libraries.json"); err == nil {
		verifyPlan(plan, "LIBRARIES")
	}
	if plan, err := os.ReadFile("/atomics.json"); err == nil {
		verifyPlan(plan, "ATOMICS")
	}
	if plan, err := os.ReadFile("/regions.json"); err == nil {
		verifyPlan(plan, "REGIONS")
	}
	if plan, err := os.ReadFile("/services.json"); err == nil {
		verifyPlan(plan, "SERVICES")
	}
	if _, err := os.Stat("/candidate.pack"); err == nil {
		verify()
	}
	data, err := os.ReadFile("/tests.json")
	must(err)
	var tests []test
	must(json.Unmarshal(data, &tests))
	if _, err := os.Stat("/rosetta"); err == nil {
		must(syscall.Mount("rosetta", "/rosetta", "virtiofs", syscall.MS_RDONLY, ""))
	}
	for _, t := range tests {
		check(t)
		if t.Rosetta {
			fmt.Println("PEL LINUX ROSETTA", t.Name)
		}
	}
	for _, fd := range []int{1, 2} {
		_, err := os.Stat(fmt.Sprintf("/proc/self/fd/%d", fd))
		must(err)
	}
	fmt.Println("PEL LINUX PASS", len(tests))
}
