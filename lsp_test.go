package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// editor plays the other side of the protocol.
type editor struct {
	t       *testing.T
	in      io.WriteCloser
	msgs    chan map[string]any
	id      int
	version int
	done    chan error
}

func newEditor(t *testing.T) *editor {
	toServer, fromEditor := io.Pipe()
	toEditor, fromServer := io.Pipe()
	e := &editor{t: t, in: fromEditor, msgs: make(chan map[string]any, 100), done: make(chan error, 1)}
	go func() {
		s := newServer(toServer, fromServer)
		s.wait = 5 * time.Millisecond
		e.done <- s.run()
		fromServer.Close()
	}()
	go func() {
		r := bufio.NewReader(toEditor)
		for {
			var n int
			if _, err := fmt.Fscanf(r, "Content-Length: %d\r\n\r\n", &n); err != nil {
				return
			}
			b := make([]byte, n)
			io.ReadFull(r, b)
			var m map[string]any
			json.Unmarshal(b, &m)
			e.msgs <- m
		}
	}()
	e.ask("initialize", map[string]any{})
	return e
}

func (e *editor) send(m map[string]any) {
	b, _ := json.Marshal(m)
	fmt.Fprintf(e.in, "Content-Length: %d\r\n\r\n%s", len(b), b)
}

func (e *editor) next() map[string]any {
	e.t.Helper()
	select {
	case m := <-e.msgs:
		return m
	case <-time.After(time.Minute):
		e.t.Fatal("no answer")
		return nil
	}
}

func (e *editor) ask(method string, params any) string {
	e.t.Helper()
	e.id++
	e.send(map[string]any{"id": e.id, "method": method, "params": params})
	for {
		if m := e.next(); m["id"] == float64(e.id) {
			b, _ := json.Marshal(m["result"])
			if m["error"] != nil {
				b, _ = json.Marshal(m["error"])
			}
			return string(b)
		}
	}
}

func (e *editor) tell(method, path string, more map[string]any) {
	p := map[string]any{"textDocument": map[string]any{"uri": "file://" + path}}
	for k, v := range more {
		p[k] = v
	}
	e.send(map[string]any{"method": method, "params": p})
}

func (e *editor) openFile(path, text string) {
	e.send(map[string]any{"method": "textDocument/didOpen", "params": map[string]any{
		"textDocument": map[string]any{"uri": "file://" + path, "text": text}}})
}

func (e *editor) change(path, text string) {
	e.tell("textDocument/didChange", path, map[string]any{"contentChanges": []any{map[string]any{"text": text}}})
}

// problems waits for the next problems in a file: "line:from-to message", with
// lines and columns from 0.
func (e *editor) problems(path string) (out []string) {
	e.t.Helper()
	for {
		m := e.next()
		p, _ := m["params"].(map[string]any)
		if m["method"] == "window/logMessage" {
			e.t.Log(p["message"])
		}
		if m["method"] != "textDocument/publishDiagnostics" || p["uri"] != "file://"+path {
			continue
		}
		for _, d := range p["diagnostics"].([]any) {
			d := d.(map[string]any)
			r := d["range"].(map[string]any)
			a, b := r["start"].(map[string]any), r["end"].(map[string]any)
			out = append(out, fmt.Sprintf("%v:%v-%v %v", a["line"], a["character"], b["character"], d["message"]))
		}
		return out
	}
}

func (e *editor) expect(path string, want ...string) {
	e.t.Helper()
	got := e.problems(path)
	ok := len(got) == len(want)
	for i := range got {
		ok = ok && strings.HasPrefix(got[i], want[i])
	}
	if !ok {
		e.t.Errorf("got problems %q, want %q", got, want)
	}
}

func TestServer(t *testing.T) {
	dir := module(t, map[string]string{"a.cube": doubleCube, "z.cube": natCube})
	z := filepath.Join(dir, "z.cube")
	e := newEditor(t)

	// Two mistakes, and something that builds on one of them. The text is only in
	// the editor. The emoji checks that columns are counted as editors do.
	bad := `package m

proof One() Path(Nat, Zero(), Succ(Zero())) { return func(i Interval) Nat { return Zero() } }
proof Two() Path(Nat, Zero(), Succ(Zero())) { return One() }
pure func Three(n Nat) Nat { return /* 🎄 */ nope }
pure func Four(n Nat) Nat { return n }
`
	b := filepath.Join(dir, "b.cube")
	write(t, dir, "b.cube", "package m\n")
	e.openFile(b, bad)
	e.expect(b, "2:53-57 this path ends in the wrong place", "3:0-5 not checked, because it uses One", "4:45-49 ")

	// Go's own errors come once the proofs are fine.
	e.change(b, "package m\n\nimport \"strings\"\n\nfunc f() int {\n\treturn strings.ToUpper(\"é\")\n}\n")
	e.expect(b)
	e.expect(b, "5:1-28 cannot use strings.ToUpper")
	e.change(b, "package m\n\nfunc f() Nat { return Double(Zero()) }\n")
	e.expect(b)

	at := func(line, char int) map[string]any {
		return map[string]any{"textDocument": map[string]any{"uri": "file://" + b}, "position": map[string]any{"line": line, "character": char}}
	}
	if got := e.ask("textDocument/hover", at(2, 24)); !strings.Contains(got, "pure func Double(n Nat) Nat\\n") {
		t.Error("hover on Double:", got)
	}
	if got := e.ask("textDocument/definition", at(2, 31)); !strings.Contains(got, "z.cube") || !strings.Contains(got, `"start":{"character":11,"line":2}`) {
		t.Error("definition of Zero:", got)
	}
	if got := e.ask("textDocument/documentSymbol", map[string]any{"textDocument": map[string]any{"uri": "file://" + z}}); strings.Count(got, `"name"`) != 3 {
		t.Error("symbols:", got)
	}
	if got := e.ask("textDocument/rename", at(0, 0)); !strings.Contains(got, "-32601") {
		t.Error("rename:", got)
	}

	// A syntax error, in a file that isn't open: saving shows it there.
	write(t, dir, "z.cube", natCube+"func g() {\n")
	e.tell("textDocument/didSave", b, nil)
	e.expect(z, "3:9-10 this { is never closed")
	write(t, dir, "z.cube", natCube)
	write(t, dir, "b.cube", "package m\n\nfunc f() Nat { return Double(Zero()) }\n")
	e.tell("textDocument/didSave", b, nil)
	e.expect(z)
	if _, err := os.Stat(filepath.Join(dir, "a.go")); err != nil {
		t.Error("saving didn't write the Go:", err)
	}

	// Two files that stand alone may declare the same things.
	alone := "//go:build ignore\n\npackage main\n\npure func Same(n int) int { return n }\n"
	x, y := filepath.Join(dir, "x.cube"), filepath.Join(dir, "y.cube")
	write(t, dir, "x.cube", alone)
	write(t, dir, "y.cube", alone)
	e.openFile(x, alone)
	e.openFile(y, alone+"proof P(n int) Path(int, Same(n), 0) { return func(i Interval) int { return n } }\n")
	e.expect(y, "5:")
	if got := e.ask("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": "file://" + y},
		"position": map[string]any{"line": 5, "character": 27}}); !strings.Contains(got, "y.cube") {
		t.Error("definition of Same:", got)
	}

	e.ask("shutdown", nil)
	e.send(map[string]any{"method": "exit"})
	if err := <-e.done; err != nil {
		t.Error(err)
	}
}

// Methods, contracts, and several errors in one file.
func TestServerRealGo(t *testing.T) {
	dir := module(t, map[string]string{})
	e := newEditor(t)
	a := filepath.Join(dir, "a.cube")
	write(t, dir, "a.cube", "package m\n")
	src := `package m

import "errors"

// New is from Go.
trusted func errors.New(text string) error
	ensures err != nil

checked func (p *Point) Move(n int)
	preserves owns(p)
	ensures p.X == n
{
	p.X = n
}

checked func Two(p *Point) error {
	p.Move(2)
	return errors.New("two")
}

checked func Three(p *Point) requires reads(p) { p.Move(3) }

pure type Point struct{ X int }
`
	e.openFile(a, src)
	e.expect(a, "16:3-7 can't prove what Point.Move requires: owns(p)", "20:51-55 can't prove what Point.Move requires: owns(p)")
	e.change(a, strings.NewReplacer("error {", "error preserves owns(p) {", "requires reads(p)", "preserves owns(p)").Replace(src))
	e.expect(a)
	at := func(line, char int) map[string]any {
		return map[string]any{"textDocument": map[string]any{"uri": "file://" + a}, "position": map[string]any{"line": line, "character": char}}
	}
	if got := e.ask("textDocument/hover", at(16, 5)); !strings.Contains(got, "ensures p.X == n") {
		t.Error("hover on Move:", got)
	}
	if got := e.ask("textDocument/hover", at(17, 17)); !strings.Contains(got, "trusted func errors.New") || !strings.Contains(got, "New is from Go") {
		t.Error("hover on errors.New:", got)
	}
	if got := e.ask("textDocument/definition", at(16, 5)); !strings.Contains(got, `"start":{"character":24,"line":8}`) {
		t.Error("definition of Move:", got)
	}
	e.ask("shutdown", nil)
	e.send(map[string]any{"method": "exit"})
	if err := <-e.done; err != nil {
		t.Error(err)
	}
}

func TestURIs(t *testing.T) {
	if got := uriPath("file:///home/a%20b/x.cube"); got != filepath.FromSlash("/home/a b/x.cube") {
		t.Error(got)
	}
	if got := filepath.ToSlash(uriPath("file:///c%3A/Users/x.cube")); got != "c:/Users/x.cube" {
		t.Error(got)
	}
	if got := newServer(nil, nil).uri("c:/Users/a b/x.cube"); got != "file:///c:/Users/a%20b/x.cube" {
		t.Error(got)
	}
}
