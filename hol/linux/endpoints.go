package main

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"os/exec"
	"os/signal"
	"syscall"
)

func checkEndpoints(cmd *exec.Cmd, t test) {
	if !signal.Ignored(syscall.SIGPIPE) {
		signal.Ignore(syscall.SIGPIPE)
		defer signal.Reset(syscall.SIGPIPE)
	}
	var output bytes.Buffer
	cmd.Stdout, cmd.Stderr = &output, &output
	var err error
	if len(t.Endpoints) == 1 {
		err = checkWriter(cmd, t.Endpoints[0])
	} else {
		err = checkPeers(cmd, t)
	}
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != t.Code || (err != nil) != (t.Code != 0) || output.Len() != 0 {
		panic(fmt.Sprintf("%s returned %v and %d bytes, expected status %d and silence", t.Name, err, output.Len(), t.Code))
	}
	fmt.Printf("PEL ENDPOINTS %s %d\n", t.Name, t.Code)
}

func expectBytes(reader *os.File, want []byte, last bool) {
	got := make([]byte, len(want))
	_, err := io.ReadFull(reader, got)
	must(err)
	if !bytes.Equal(got, want) {
		panic(fmt.Sprintf("%s returned %d unexpected bytes", reader.Name(), len(got)))
	}
	var next [1]byte
	if last {
		if n, err := reader.Read(next[:]); n != 0 || err != io.EOF {
			panic(fmt.Sprintf("%s expected EOF, got %d bytes and %v", reader.Name(), n, err))
		}
	} else {
		_, _, err := syscall.Recvfrom(int(reader.Fd()), next[:], syscall.MSG_DONTWAIT|syscall.MSG_PEEK)
		if err != syscall.EAGAIN {
			panic("unexpected reply or shutdown before the next request")
		}
	}
}

func argvBytes(args []string) []byte {
	var data []byte
	for _, arg := range args {
		data = append(data, arg...)
		data = append(data, 0)
	}
	return data
}

func checkWriter(cmd *exec.Cmd, mode string) error {
	cmd.Args[0] = "writer"
	var want []byte
	var reader, writer *os.File
	switch mode {
	case "complete", "short", "blocked":
		var pipe [2]int
		must(syscall.Pipe2(pipe[:], syscall.O_CLOEXEC))
		reader = os.NewFile(uintptr(pipe[0]), "pipe")
		defer reader.Close()
		writer = os.NewFile(uintptr(pipe[1]), "writer")
		page := os.Getpagesize()
		size, _, e := syscall.Syscall(syscall.SYS_FCNTL, uintptr(pipe[1]), syscall.F_SETPIPE_SZ, uintptr(page))
		if e != 0 || int(size) != page {
			panic(fmt.Sprintf("cannot size pipe to one page, got %d (%v)", size, e))
		}
		must(syscall.SetNonblock(pipe[1], true))
		want = argvBytes(cmd.Args)
		if mode == "short" {
			first := make([]byte, page-len(want)-1)
			for i := range first {
				first[i] = byte(33 + i%90)
			}
			cmd.Args = append(cmd.Args, string(first), string(bytes.Repeat([]byte{'z'}, page-1)))
			want = argvBytes(cmd.Args)[:page]
		} else if mode == "blocked" {
			want = bytes.Repeat([]byte{0xa5}, page)
			n, err := syscall.Write(pipe[1], want)
			must(err)
			if n != len(want) {
				panic("incomplete pipe fill")
			}
		}
	case "disconnected":
		pair, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_STREAM|syscall.SOCK_CLOEXEC, 0)
		must(err)
		must(syscall.Close(pair[0]))
		writer = os.NewFile(uintptr(pair[1]), "disconnected")
	case "closed":
	default:
		panic("unknown writer fixture")
	}
	cmd.ExtraFiles = []*os.File{writer}
	must(cmd.Start())
	if writer != nil {
		must(writer.Close())
	}
	err := cmd.Wait()
	if reader != nil {
		expectBytes(reader, want, true)
	}
	return err
}

func fillSocket(fd int) []byte {
	chunk := bytes.Repeat([]byte{0xa5}, 4096)
	var filled []byte
	for len(filled) < 1048576 {
		n, err := syscall.Write(fd, chunk)
		if err == syscall.EAGAIN && len(filled) != 0 {
			return filled
		}
		must(err)
		if n <= 0 {
			panic("empty write to socket")
		}
		filled = append(filled, chunk[:n]...)
	}
	panic("socket did not block")
}

func checkPeers(cmd *exec.Cmd, t test) error {
	input := append([][]byte{t.Input}, t.Extra...)
	output := append([][]byte{t.Output}, t.ExtraWant...)
	count := len(t.Endpoints)
	dialog := t.Endpoints[0] == "dialog"
	exchanges := count
	if dialog {
		exchanges *= 2
	}
	if len(input) != exchanges || len(output) != exchanges {
		panic("endpoint exchange count mismatch")
	}
	peers := make([]*os.File, count)
	for i, mode := range t.Endpoints {
		pair, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_STREAM|syscall.SOCK_CLOEXEC, 0)
		must(err)
		peers[i] = os.NewFile(uintptr(pair[0]), fmt.Sprintf("%s peer %d", t.Name, i))
		defer peers[i].Close()
		for _, option := range []int{syscall.SO_SNDTIMEO, syscall.SO_RCVTIMEO} {
			must(syscall.SetsockoptTimeval(pair[0], syscall.SOL_SOCKET, option, &syscall.Timeval{Sec: 2}))
		}
		server := os.NewFile(uintptr(pair[1]), "server")
		cmd.ExtraFiles = append(cmd.ExtraFiles, server)
		if dialog {
			if mode != "dialog" || len(output[i]) == 0 {
				panic("missing dialog prefix")
			}
			continue
		}
		must(syscall.SetNonblock(pair[1], true))
		switch mode {
		case "blocked":
			output[i] = fillSocket(pair[1])
		case "shutdown":
			must(syscall.Shutdown(pair[0], syscall.SHUT_RD))
		case "eof", "idle":
		default:
			panic("unknown socket fixture")
		}
	}
	var result error
	for phase := 0; phase < len(input); phase += count {
		last := phase+count == len(input)
		for i, peer := range peers {
			data := input[phase+i]
			n, err := peer.Write(data)
			must(err)
			if n != len(data) {
				panic("short client request")
			}
			if last && t.Endpoints[i] != "idle" {
				must(syscall.Shutdown(int(peer.Fd()), syscall.SHUT_WR))
			}
		}
		if phase == 0 {
			must(cmd.Start())
			for _, file := range cmd.ExtraFiles {
				must(file.Close())
			}
		}
		if last {
			result = cmd.Wait()
		}
		for i, peer := range peers {
			expectBytes(peer, output[phase+i], last)
		}
	}
	return result
}
