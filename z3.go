package main

// z3.go: talks to Z3, which runs as a program of its own.
//
// One Z3 runs as long as gocube does. It gets each question as text in SMT-LIB, the language that
// all such solvers read, and forgets it after the answer. The limit is on steps and not on time, so that
// a slow computer gives the same answers. What Z3 looked at before can change how many steps it
// takes. So if it gives up, it gets the question again, after it really starts from nothing. That
// is slower, by about a millisecond, and there are thousands of questions.

import (
	"bufio"
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strings"
	"sync"
)

// steps is how much work Z3 may do for one question. After that it says that it doesn't know,
// which counts as not proved.
const steps = 3_000_000

var options = fmt.Sprintf("(set-option :rlimit %d)\n(set-logic ALL)\n", steps)

type solver struct {
	sync.Mutex
	in  io.WriteCloser
	out *bufio.Reader
	log io.Writer // all that is sent, if GOCUBE_Z3_LOG names a file

	// Many questions come up twice, because a loop or a func is often looked at more than once. These are
	// the hashes of those that had an answer. The text has all that Z3 knows, so the same text has the same answer.
	answers map[[sha256.Size]byte]bool
}

var z3 solver

// noZ3 is the error if Z3 isn't there. It isn't about any place in a file.
type noZ3 struct{ why string }

func (e *noZ3) Error() string {
	return e.why + "\n    gocube asks Z3 whether conditions hold. Install it with  brew install z3,  apt install z3,  winget install Microsoft.Z3" +
		"  or  pip install z3-solver,  or set GOCUBE_Z3 to where it is"
}

func (z *solver) start() error {
	name := os.Getenv("GOCUBE_Z3")
	if name == "" {
		name = "z3"
	}
	path, err := exec.LookPath(name)
	if err != nil {
		return &noZ3{"can't find Z3: " + err.Error()}
	}
	cmd := exec.Command(path, "-in", "-smt2")
	cmd.Stderr = os.Stderr
	in, err1 := cmd.StdinPipe()
	out, err2 := cmd.StdoutPipe()
	if err1 != nil || err2 != nil {
		return &noZ3{fmt.Sprint("can't talk to Z3: ", err1, err2)}
	}
	if err := cmd.Start(); err != nil {
		return &noZ3{"can't start Z3: " + err.Error()}
	}
	z.in, z.out = in, bufio.NewReader(out)
	if file := os.Getenv("GOCUBE_Z3_LOG"); file != "" && z.log == nil {
		if z.log, err = os.OpenFile(file, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o600); err != nil {
			return &noZ3{"can't write what Z3 is asked: " + err.Error()}
		}
	}
	if line := z.ask(options + "(echo \"ready\")\n"); line != "ready" {
		z.in.Close()
		z.in = nil
		return &noZ3{path + " isn't Z3, or it's too old: " + line}
	}
	return nil
}

// contradicts reports whether Z3 is sure that the assertions in text can't all be true. Anything
// that goes wrong is a panic, and never a yes.
func (z *solver) contradicts(text string) bool {
	z.Lock()
	defer z.Unlock()
	hash := sha256.Sum256([]byte(text))
	if answer, ok := z.answers[hash]; ok {
		return answer
	}
	answer := z.decides(text)
	if z.answers == nil {
		z.answers = map[[sha256.Size]byte]bool{}
	}
	z.answers[hash] = answer
	return answer
}

func (z *solver) decides(text string) bool {
	if z.in == nil {
		if err := z.start(); err != nil {
			panic(err)
		}
	}
	line := z.ask("(push)\n" + text + "(check-sat)\n(pop)\n")
	if line == "unknown" {
		line = z.ask("(reset)\n" + options + text + "(check-sat)\n")
		z.ask("(reset)\n" + options + "(echo \"ready\")\n")
	}
	switch line {
	case "unsat":
		return true
	case "sat", "unknown":
		return false
	}
	z.in.Close() // it may have more to say
	z.in = nil
	panic("Z3 doesn't understand a question, which is a bug in gocube: " + line)
}

// ask sends something, and reads one line.
func (z *solver) ask(text string) string {
	if z.log != nil {
		io.WriteString(z.log, text)
	}
	_, err := io.WriteString(z.in, text)
	line := ""
	if err == nil {
		line, err = z.out.ReadString('\n')
	}
	if err != nil {
		z.in.Close()
		z.in = nil
		panic(&noZ3{"Z3 stopped: " + err.Error()})
	}
	return strings.TrimSpace(line)
}
