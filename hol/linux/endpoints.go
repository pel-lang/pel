package main

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"os/exec"
	"os/signal"
	"syscall"
	"time"
)

func checkEndpoints(cmd *exec.Cmd, t test) {
	if !signal.Ignored(syscall.SIGPIPE) {
		signal.Ignore(syscall.SIGPIPE)
		defer signal.Reset(syscall.SIGPIPE)
	}
	var output bytes.Buffer
	cmd.Stdout, cmd.Stderr = &output, &output
	var err error
	if len(t.Endpoints) == 1 && t.Endpoints[0] == "stdio" {
		err = checkStdio(cmd, t)
	} else if len(t.Endpoints) == 1 {
		err = checkWriter(cmd, t.Endpoints[0])
	} else if t.Endpoints[0] == "pipe" || t.Endpoints[0] == "full" {
		err = checkWritePair(cmd, t)
	} else {
		err = checkPeers(cmd, t)
	}
	if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != t.Code || (err != nil) != (t.Code != 0) || output.Len() != 0 {
		panic(fmt.Sprintf("%s returned %v and %d bytes, expected status %d and silence", t.Name, err, output.Len(), t.Code))
	}
	fmt.Printf("PEL ENDPOINTS %s %d\n", t.Name, t.Code)
}

func waitConsumed(server int) {
	deadline := time.Now().Add(2 * time.Second)
	for {
		var b [1]byte
		n, _, err := syscall.Recvfrom(server, b[:], syscall.MSG_PEEK|syscall.MSG_DONTWAIT)
		if err == syscall.EAGAIN {
			return
		}
		must(err)
		if n == 0 || time.Now().After(deadline) {
			panic("request was not consumed")
		}
		time.Sleep(100 * time.Microsecond)
	}
}

func checkStdio(cmd *exec.Cmd, t test) error {
	input := append([][]byte{t.Input}, t.Extra...)
	output := append([][]byte{t.Output}, t.ExtraWant...)
	if len(input) != len(output) {
		panic("incomplete stream script")
	}
	pair, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_STREAM|syscall.SOCK_CLOEXEC, 0)
	must(err)
	peer := os.NewFile(uintptr(pair[0]), "stdio peer")
	defer peer.Close()
	server := os.NewFile(uintptr(pair[1]), "stdio server")
	defer server.Close()
	cmd.Stdin, cmd.Stdout = server, server
	must(cmd.Start())
	for i, data := range input {
		n, err := peer.Write(data)
		must(err)
		if n != len(data) {
			panic("short stream input")
		}
		waitConsumed(pair[1])
		expectBytes(peer, output[i], false)
	}
	must(server.Close())
	must(syscall.Shutdown(pair[0], syscall.SHUT_WR))
	err = cmd.Wait()
	expectBytes(peer, nil, true)
	return err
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

func pagePipe(blocking bool) (*os.File, *os.File) {
	var pipe [2]int
	must(syscall.Pipe2(pipe[:], syscall.O_CLOEXEC))
	page := os.Getpagesize()
	size, _, e := syscall.Syscall(syscall.SYS_FCNTL, uintptr(pipe[1]), syscall.F_SETPIPE_SZ, uintptr(page))
	if e != 0 || int(size) != page {
		panic(fmt.Sprintf("cannot size pipe to one page, got %d (%v)", size, e))
	}
	reader := os.NewFile(uintptr(pipe[0]), "pipe")
	writer := os.NewFile(uintptr(pipe[1]), "writer")
	must(syscall.SetNonblock(pipe[1], !blocking))
	return reader, writer
}

func fillPipe(writer *os.File, data []byte) {
	fd := int(writer.Fd())
	n, err := syscall.Write(fd, data)
	must(err)
	if n != os.Getpagesize() || n != len(data) {
		panic("incomplete pipe fill")
	}
	if _, err := syscall.Write(fd, []byte{0}); err != syscall.EAGAIN {
		panic("pipe was not full")
	}
}

func checkWriter(cmd *exec.Cmd, mode string) error {
	cmd.Args[0] = "writer"
	var want []byte
	var reader, writer *os.File
	switch mode {
	case "complete", "short", "blocked":
		reader, writer = pagePipe(false)
		defer reader.Close()
		page := os.Getpagesize()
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
			fillPipe(writer, want)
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

func checkWritePair(cmd *exec.Cmd, t test) error {
	page := os.Getpagesize()
	if len(t.Endpoints) != 2 || len(t.Extra) != 1 || len(t.ExtraWant) != 1 {
		panic("expected two pipe fixtures")
	}
	seed := [2][]byte{t.Input, t.Extra[0]}
	want := [2][]byte{t.Output, t.ExtraWant[0]}
	var readers [2]*os.File
	for i, mode := range t.Endpoints {
		reader, writer := pagePipe(mode == "gate")
		readers[i] = reader
		defer reader.Close()
		cmd.ExtraFiles = append(cmd.ExtraFiles, writer)
		switch mode {
		case "pipe":
			if len(seed[i]) != 0 {
				panic("unexpected pipe contents")
			}
		case "full":
			fillPipe(writer, seed[i])
			want[i] = append(bytes.Clone(seed[i]), want[i]...)
		case "gate":
			if i != 1 || len(seed[i]) != 0 || len(want[i]) != 2*page || len(want[0]) < page {
				panic("bad handoff size")
			}
		default:
			panic("unknown pipe fixture")
		}
	}
	must(cmd.Start())
	for _, file := range cmd.ExtraFiles {
		must(file.Close())
	}
	if t.Endpoints[1] == "gate" {
		consume := func(i, n int) {
			got := make([]byte, n)
			_, err := io.ReadFull(readers[i], got)
			must(err)
			if !bytes.Equal(got, want[i][:n]) {
				panic("wrong prefix at pipe handoff")
			}
			want[i] = want[i][n:]
		}
		consume(1, 1)
		consume(0, page)
		consume(1, page-1)
	}
	err := cmd.Wait()
	for i, reader := range readers {
		expectBytes(reader, want[i], true)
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

func checkHandoff(cmd *exec.Cmd, peers []*os.File, held int, input, output [][]byte, stop func()) error {
	if len(peers) != 2 || len(input) != 6 || len(output) != 6 || len(input[held]) == 0 ||
		len(output[held]) == 0 || len(input[held+2])+len(output[held+2]) != 0 {
		panic("invalid handoff")
	}
	active := 1 - held
	server := int(cmd.ExtraFiles[held].Fd())
	must(syscall.SetNonblock(server, true))
	fill := fillSocket(server)
	if _, err := syscall.Write(server, []byte{1}); err != syscall.EAGAIN {
		panic("held socket still accepts a byte")
	}
	send := func(i, round int) {
		data := input[i+2*round]
		n, err := peers[i].Write(data)
		must(err)
		if n != len(data) {
			panic("short handoff request")
		}
	}
	send(held, 0)
	must(cmd.Start())
	waitConsumed(server)
	for _, file := range cmd.ExtraFiles {
		must(file.Close())
	}
	for round := 0; round < 2; round++ {
		want := output[active+2*round]
		if len(want) == 0 {
			panic("missing active reply")
		}
		send(active, round)
		expectBytes(peers[active], want, false)
	}
	if stop != nil {
		stop()
		err := cmd.Wait()
		expectBytes(peers[held], fill, true)
		expectBytes(peers[active], nil, true)
		return err
	}
	got := make([]byte, len(fill))
	_, err := io.ReadFull(peers[held], got)
	must(err)
	if !bytes.Equal(got, fill) {
		panic("wrong socket fill")
	}
	expectBytes(peers[held], output[held], false)
	for _, i := range []int{held, active} {
		if len(input[i+4]) != 0 {
			send(i, 2)
		}
		must(syscall.Shutdown(int(peers[i].Fd()), syscall.SHUT_WR))
	}
	err = cmd.Wait()
	for i, peer := range peers {
		expectBytes(peer, output[i+4], true)
	}
	return err
}

func checkPeers(cmd *exec.Cmd, t test) error {
	input := append([][]byte{t.Input}, t.Extra...)
	output := append([][]byte{t.Output}, t.ExtraWant...)
	count := len(t.Endpoints)
	dialog := t.Endpoints[0] == "dialog"
	exchanges := count
	held := -1
	if t.Endpoints[0] == "hold" || t.Endpoints[0] == "active" {
		if count != 2 || t.Endpoints[1] == t.Endpoints[0] ||
			(t.Endpoints[1] != "hold" && t.Endpoints[1] != "active") {
			panic("expected one held and one active endpoint")
		}
		held = 0
		if t.Endpoints[0] == "active" {
			held = 1
		}
		exchanges *= 3
	} else if dialog {
		exchanges *= 2
	} else if t.Endpoints[0] == "staggered" {
		exchanges = len(input)
		if exchanges < 3*count || exchanges%count != 0 {
			panic("missing client turns")
		}
		for _, mode := range t.Endpoints {
			if mode != "staggered" {
				panic("mixed client turns")
			}
		}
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
		case "hold", "active":
			if held < 0 {
				panic("missing held endpoint")
			}
		case "eof", "idle", "staggered":
		default:
			panic("unknown socket fixture")
		}
	}
	var stop func()
	if t.Control != "" {
		if count != 2 || len(cmd.ExtraFiles) != 2 {
			panic("expected two sockets before the control descriptor")
		}
		reader, writer, err := os.Pipe()
		must(err)
		defer writer.Close()
		cmd.ExtraFiles = append(cmd.ExtraFiles, reader)
		cancel := func() {
			_, err := writer.Write([]byte{1})
			must(err)
		}
		switch t.Control {
		case "quiet":
		case "ready":
			cancel()
		case "cancel":
			stop = cancel
		case "hangup":
			stop = func() { must(writer.Close()) }
		case "timeout":
			stop = func() {}
		default:
			panic("unknown control fixture")
		}
		if stop != nil && held < 0 {
			panic("expected a pending response")
		}
	}
	if held >= 0 {
		return checkHandoff(cmd, peers, held, input, output, stop)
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
