package main

// lsp.go: a language server, so that any editor that speaks the Language Server
// Protocol can show the checker's errors in .cube files.

import (
	"bufio"
	"encoding/json"
	"fmt"
	"go/token"
	"io"
	"net/textproto"
	"net/url"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"
)

type message struct {
	ID     json.RawMessage `json:"id"`
	Method string          `json:"method"`
	Params json.RawMessage `json:"params"`
}

type server struct {
	in   *bufio.Reader
	out  io.Writer
	open map[string][]byte // unsaved text by path
	uris map[string]string // as the editor writes them, by path
	dirs map[string]*view

	buildOnSave bool
	down        bool // shutdown was requested
	goCheck     goChecker
	wait        time.Duration // how long typing must pause before a check
}

// view is what the server last found in a directory.
type view struct {
	places  []place
	texts   map[string][]byte // the .cube files
	flagged map[string]bool   // files that the editor shows problems for
}

func newServer(in io.Reader, out io.Writer) *server {
	return &server{in: bufio.NewReader(in), out: out, open: map[string][]byte{}, uris: map[string]string{},
		dirs: map[string]*view{}, buildOnSave: true, wait: 150 * time.Millisecond}
}

func readMessage(in *bufio.Reader) (m message, err error) {
	head, err := textproto.NewReader(in).ReadMIMEHeader()
	if err != nil {
		return m, err
	}
	n, err := strconv.Atoi(head.Get("Content-Length"))
	if err != nil || n < 0 {
		return m, fmt.Errorf("bad Content-Length %q", head.Get("Content-Length"))
	}
	body := make([]byte, n)
	if _, err := io.ReadFull(in, body); err != nil {
		return m, err
	}
	return m, json.Unmarshal(body, &m)
}

func (s *server) send(v map[string]any) {
	v["jsonrpc"] = "2.0"
	b, err := json.Marshal(v)
	if err != nil {
		panic(err)
	}
	fmt.Fprintf(s.out, "Content-Length: %d\r\n\r\n%s", len(b), b)
}

func (s *server) notify(method string, params any) {
	s.send(map[string]any{"method": method, "params": params})
}

func (s *server) log(format string, args ...any) {
	s.notify("window/logMessage", map[string]any{"type": 2, "message": fmt.Sprintf(format, args...)})
}

func (s *server) run() error {
	msgs := make(chan message)
	ended := make(chan error, 1)
	go func() {
		for {
			m, err := readMessage(s.in)
			if err != nil {
				ended <- err
				return
			}
			msgs <- m
		}
	}()
	changed := map[string]bool{} // directories to check
	var pause <-chan time.Time
	for {
		select {
		case m := <-msgs:
			if m.Method == "exit" {
				if !s.down {
					return fmt.Errorf("exit without shutdown")
				}
				return nil
			}
			dir, now := s.handle(m)
			if dir == "" {
				break
			}
			changed[dir] = true
			if pause = time.After(s.wait); now {
				pause = time.After(0)
			}
		case <-pause:
			pause = nil
			for dir := range changed {
				s.check(dir)
			}
			clear(changed)
		case err := <-ended:
			if err == io.EOF {
				return nil
			}
			return err
		}
	}
}

type position struct {
	Line      int `json:"line"`
	Character int `json:"character"` // in UTF-16 units
}

type span16 struct {
	Start position `json:"start"`
	End   position `json:"end"`
}

type docParams struct {
	TextDocument struct {
		URI  string `json:"uri"`
		Text string `json:"text"`
	} `json:"textDocument"`
	ContentChanges []struct {
		Text string `json:"text"`
	} `json:"contentChanges"`
	Position position `json:"position"`
}

// handle answers a message. It returns a directory if that needs to be checked
// again, and whether to do so at once.
func (s *server) handle(m message) (dir string, now bool) {
	var p docParams
	json.Unmarshal(m.Params, &p)
	path := uriPath(p.TextDocument.URI)
	var result any
	switch m.Method {
	case "initialize":
		var init struct {
			Options struct {
				BuildOnSave *bool `json:"buildOnSave"`
			} `json:"initializationOptions"`
		}
		json.Unmarshal(m.Params, &init)
		if b := init.Options.BuildOnSave; b != nil {
			s.buildOnSave = *b
		}
		result = map[string]any{
			"serverInfo": map[string]any{"name": "gocube"},
			"capabilities": map[string]any{
				"textDocumentSync":       map[string]any{"openClose": true, "change": 1, "save": true},
				"hoverProvider":          true,
				"definitionProvider":     true,
				"documentSymbolProvider": true,
			},
		}
	case "shutdown":
		s.down = true
	case "textDocument/didOpen":
		s.uris[path] = p.TextDocument.URI
		s.open[path] = unixLines([]byte(p.TextDocument.Text))
		return filepath.Dir(path), true
	case "textDocument/didChange":
		if n := len(p.ContentChanges); n > 0 {
			s.open[path] = unixLines([]byte(p.ContentChanges[n-1].Text))
		}
		return filepath.Dir(path), false
	case "textDocument/didClose":
		delete(s.open, path)
		return filepath.Dir(path), true
	case "textDocument/didSave":
		s.goCheck.forget() // a package it imports may have changed as well
		if s.buildOnSave {
			s.build(filepath.Dir(path))
		}
		return filepath.Dir(path), true
	case "textDocument/hover":
		result = s.hover(path, p.Position)
	case "textDocument/definition":
		result = s.definition(path, p.Position)
	case "textDocument/documentSymbol":
		result = s.symbols(path)
	default:
		if m.ID != nil {
			s.send(map[string]any{"id": m.ID, "error": map[string]any{"code": -32601, "message": "gocube doesn't support " + m.Method}})
		}
		return "", false
	}
	if m.ID != nil {
		s.send(map[string]any{"id": m.ID, "result": result})
	}
	return "", false
}

// build writes the Go. Errors in the package already show in the editor, so only
// others are worth a message.
func (s *server) build(dir string) {
	defer s.survive("building " + dir)
	if _, err := buildDir(dir, true); err != nil {
		s.log("%v", err)
	}
}

// survive keeps the server running if there is a bug in the checker.
func (s *server) survive(what string) {
	if r := recover(); r != nil {
		s.log("a bug in gocube, while %s: %v\n%s", what, r, debug.Stack())
	}
}

func (s *server) check(dir string) {
	defer s.survive("checking " + dir)
	v := s.dirs[dir]
	if v == nil {
		v = &view{}
		s.dirs[dir] = v
	}
	f, err := readDir(dir, s.open)
	if err != nil {
		at := asProblem(err, dir)
		if !strings.HasSuffix(at.pos.Filename, ".cube") {
			// About a Go file, or the directory. Show it on the open files.
			var ps []problem
			for path := range s.open {
				if filepath.Dir(path) == dir {
					at.pos.Filename, at.pos.Line, at.pos.Column = path, 1, 0
					ps = append(ps, at)
				}
			}
			s.show(v, ps)
			return
		}
		text, ok := s.open[at.pos.Filename]
		if !ok {
			text, _ = os.ReadFile(at.pos.Filename)
		}
		if v.texts == nil {
			v.texts = map[string][]byte{}
		}
		v.texts[at.pos.Filename] = unixLines(text)
		s.show(v, []problem{at})
		return
	}
	v.texts = map[string][]byte{}
	var problems []problem
	var places []place
	type checked struct {
		pkg     string
		files   []*source
		goFiles []string
	}
	var groups, good []checked
	for pkg, files := range f.packages {
		groups = append(groups, checked{pkg, files, f.goFiles})
	}
	for _, file := range f.alone {
		if _, ok := s.open[file.path]; ok {
			groups = append(groups, checked{file.pkg, []*source{file}, nil})
		}
	}
	for _, g := range groups {
		var taken map[string]bool
		if !g.files[0].alone {
			taken = f.taken[g.pkg]
		}
		for _, file := range g.files {
			v.texts[file.path] = file.src
		}
		a := analyse(dir, g.files, taken)
		problems = append(problems, a.problems...)
		places = append(places, a.places...)
		if len(a.problems) == 0 {
			good = append(good, checked{g.pkg, a.files, g.goFiles})
		}
	}
	if len(places) > 0 || len(problems) == 0 { // otherwise keep the old ones for hovering
		v.places = places
	}
	s.show(v, problems)
	before := len(problems)
	for _, c := range good {
		more, err := s.goCheck.check(dir, c.pkg, c.files, c.goFiles)
		if err != nil {
			s.log("can't check the plain Go: %v", err)
		}
		problems = append(problems, more...)
	}
	if len(problems) > before {
		s.show(v, problems)
	}
}

// show sends the problems to the editor, and clears the files that have none now.
func (s *server) show(v *view, problems []problem) {
	byFile := map[string][]any{}
	for old := range v.flagged {
		byFile[old] = []any{}
	}
	v.flagged = map[string]bool{}
	for _, p := range problems {
		severity := 1
		if p.soft {
			severity = 3
		}
		file := p.pos.Filename
		v.flagged[file] = true
		byFile[file] = append(byFile[file], map[string]any{
			"range": s.span(v, p.pos), "severity": severity, "source": "gocube", "message": p.msg,
		})
	}
	for file, list := range byFile {
		s.notify("textDocument/publishDiagnostics", map[string]any{"uri": s.uri(file), "diagnostics": list})
	}
}

// span is the word at a place, or without a column, the whole line.
func (s *server) span(v *view, pos token.Position) span16 {
	line := lineOf(v.texts[pos.Filename], pos.Line-1)
	from := pos.Column - 1
	to := len(line)
	if pos.Column == 0 {
		from = len(line) - len(strings.TrimLeft(line, " \t"))
	} else {
		from = min(from, len(line))
		n := 0
		for i, r := range line[from:] {
			if !isWord(r) {
				break
			}
			n = i + utf8.RuneLen(r)
		}
		if n == 0 && from < len(line) {
			_, n = utf8.DecodeRuneInString(line[from:])
		}
		to = from + n
	}
	at := max(pos.Line-1, 0)
	return span16{position{at, utf16Len(line[:from])}, position{at, utf16Len(line[:to])}}
}

func isWord(r rune) bool { return r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r) }

func utf16Len(s string) int { return len(utf16.Encode([]rune(s))) }

func lineOf(text []byte, n int) string {
	lines := strings.Split(string(text), "\n")
	if n < 0 || n >= len(lines) {
		return ""
	}
	return lines[n]
}

// wordAt finds the name under the cursor.
func (s *server) wordAt(path string, at position) (string, *view) {
	v := s.dirs[filepath.Dir(path)]
	if v == nil {
		return "", nil
	}
	text, ok := s.open[path]
	if !ok {
		text = v.texts[path]
	}
	line := []rune(lineOf(text, at.Line))
	i, units := 0, 0
	for i < len(line) && units < at.Character {
		units += utf16.RuneLen(line[i])
		i++
	}
	from, to := i, i
	for from > 0 && isWord(line[from-1]) {
		from--
	}
	for to < len(line) && isWord(line[to]) {
		to++
	}
	return string(line[from:to]), v
}

// find looks up a name that is used in the file at path.
func (v *view) find(name, path string) *place {
	i := slices.IndexFunc(v.places, func(p place) bool {
		return p.name == name && p.pos.Filename == path
	})
	if i < 0 {
		i = slices.IndexFunc(v.places, func(p place) bool { return p.name == name && !p.alone })
	}
	if i < 0 {
		return nil
	}
	return &v.places[i]
}

func (s *server) hover(path string, at position) any {
	word, v := s.wordAt(path, at)
	if v == nil || word == "" {
		return nil
	}
	text := builtinDoc[word]
	if p := v.find(word, path); p != nil {
		text = "```gocube\n" + p.text + "\n```"
		if p.doc != "" {
			text += "\n\n" + p.doc
		}
	}
	if text == "" {
		return nil
	}
	return map[string]any{"contents": map[string]any{"kind": "markdown", "value": text}}
}

func (s *server) definition(path string, at position) any {
	word, v := s.wordAt(path, at)
	if v == nil {
		return nil
	}
	p := v.find(word, path)
	if p == nil {
		return nil
	}
	return map[string]any{"uri": s.uri(p.pos.Filename), "range": s.span(v, p.pos)}
}

func (s *server) symbols(path string) any {
	out := []any{}
	if v := s.dirs[filepath.Dir(path)]; v != nil {
		for _, p := range v.places {
			if p.pos.Filename != path {
				continue
			}
			kind := 12 // a function
			switch p.kind {
			case "data", "bundle", "struct", "type":
				kind = 23 // a struct
			case "constructor":
				kind = 22 // an enum member
			case "value":
				kind = 14 // a constant
			}
			out = append(out, map[string]any{"name": p.name, "kind": kind,
				"location": map[string]any{"uri": s.uri(path), "range": s.span(v, p.pos)}})
		}
	}
	return out
}

// builtinDoc says what the checker's own names mean.
var builtinDoc = map[string]string{
	"Interval":           "**Interval**: the points from 0 to 1. A path is a function from it.\n\nIn papers: `I` or `𝕀`.",
	"Path":               "**Path(x, y)**, also written `x == y` or `Path(A, x, y)`: a proof that `x` equals `y` in `A`. Write it as a function of an `Interval` that is `x` at 0 and `y` at 1.\n\nIn Lean: `x = y`.",
	"Transport":          "**Transport(line, from, to, x)**: moves `x` along a line of types.\n\nIn papers: `coe`. In Lean: `▸` or `cast`.",
	"CloseBox":           "**CloseBox(A, from, to, cap, When(...), ...)**: the missing side of a box, given the cap and the walls standing on it.\n\nIn papers: `hcom` or `hcomp`.",
	"When":               "**When(along == 0, func(up Interval) A { ... })**: a wall of a `CloseBox`, there where the condition holds.",
	"PathFromConversion": "**PathFromConversion(A, B, there, back, thereAndBack, backAndThere)**: a path between two types that convert without loss. `Transport` along it runs the conversion.\n\nIn papers: `ua`, univalence.",
	"whenIs":             "**whenIs(x, func(p *T) bool { return P })**: if there's a `*T` in the interface `x`, then `P` is true of it.",
	"SameByLogic":        "**SameByLogic(x, y)**: a path between two values, if the prover can show that they're equal. For numbers, bools, strings, and structs and maps of those.\n\nIn Lean: `by grind`.",
	"ByLogic":            "**ByLogic(goal, h1, h2)**: a path from the bool `goal` to `true`, if it follows from the others. Each of those is a path to `true` or `false`.\n\nIn Lean: `grind [h1, h2]`.",
	"ByArithmetic":       "**ByArithmetic(a, b)**: a path between two ints that `+` and `-` make equal.\n\nIn Lean: `ring`.",
	"Build":              "**Build[A](n, f)**: the slice of `f(0)` up to `f(n-1)`.",
	"proof":              "**proof**: checked, then erased. Go never sees it.",
	"pure":               "**pure**: checked as mathematics, and kept in the Go.",
	"checked":            "**checked**: a func that may change memory it owns, and is kept in the Go.",
	"owns":               "**owns(p)**: only whoever has this may write to `*p`, so nobody else is using it. It implies `p != nil`.\n\nIn separation logic: `p ↦ _`.",
	"reads":              "**reads(p)**: `*p` may be read, and doesn't change. It comes back by itself after the call.",
	"volatile":           "**volatile(p)**: other calls may change `*p` without saying so, as `flag.Parse` does. Every read can give something else, and nobody else gets to use p.",
	"frozen":             "**frozen(p)**: nobody ever writes to `*p` again, nor to what belongs to it. So everybody may read it, also at the same time.",
	"sends":              "**sends(ch)**: `ch` is open, and stays open until this func returns. It may send, but not close. For that it needs `owns(ch)`.",
	"receives":           "**receives(ch)**: may receive from `ch`, and so may others. Only needed for a channel with a promise.",
	"promise":            "**promise owed(ch) == n**: right after `ch` is made. Exactly `n` values will be sent before it's closed. Erased, so nothing counts when it runs.",
	"owed":               "**owed(ch)**: how many values still have to be sent on `ch`. It must be 0 at `close(ch)`.",
	"coming":             "**coming(ch)**: how many values are still to be received from `ch`, for whoever has `owns(<-ch)`. It's 0 once `ch` turns out to be closed.",
	"drained":            "**drained(ch)**: `ch` is closed, and nothing is left in it.",
	"arrives":            "**arrives(ch)**: for a trusted func only. A receive from `ch` doesn't wait for ever.",
	"until":              "**until ended(x)**: what ends this loop. `x` surely ends, and once it has, there is no next round.",
	"ends":               "**ends(ctx)**: `ctx` surely ends some time, for example because it has a timeout. If it ends because somebody calls `cancel()`, leave this out: the checker looks for who does.",
	"ended":              "**!ended(x)**: `x` hadn't ended yet when this was called. A channel has ended once it's closed and empty.",
	"shared":             "**shared(p)**: `*p` has a mutex, and may be used by whoever locks it. The caller mustn't have it locked.\n\nIn separation logic: `is_lock`.",
	"every":              "**every(m, func(k K, v V) bool { return P })**: `P` is true for all keys of a map, or all indexes of a slice.",
	"put":                "**put(m, k, v)**: in a contract, the map `m` after `m[k] = v`.",
	"old":                "**old(x)**: `x`, with the memory as it was when the function was called.",
	"preserves":          "**preserves**: a requires and an ensures in one.",
	"trusted":            "**trusted**: believed without a proof. Only the signature is compared with the real one, by the Go compiler.\n\nIn Lean: `axiom`.",
	"assert":             "**assert**: checked here, then erased.\n\nIn Lean: `have : P := by omega`.",
	"data":               "**data**: a type given by its constructors. It becomes a Go struct. Constructors that are paths are erased.",
	"requires":           "**requires**: must be true before the call. Checked code has to show it, plain Go doesn't.",
	"ensures":            "**ensures**: true after the call. `result` is what it returned.",
	"invariant":          "**invariant**: true before the loop and after every round.",
	"decreases":          "**decreases**: gets smaller every round and never goes below 0, so the loop ends. Next to `settles`, it's how far the cluster is from a match.",
	"settles":            "**settles upToDate**: once nobody changes what is asked for, and requests stop failing, `upToDate(site, cluster)` becomes true and stays true.\n\nIn Lean: `∃ t₀, ∀ t ≥ t₀, upToDate (site t) (cluster t)`.",
	"finalizes":          "**finalizes cleanedUp**: the finalizer only comes off once `cleanedUp(site, cluster)` is true, whatever fails, and it does come off after somebody deletes the object.\n\nIn Lean: `∀ t, ¬ hasFinalizer (site t) → cleanedUp (site t) (cluster t)`, and `deleted (site t) → ∃ t₁ ≥ t, ¬ hasFinalizer (site t₁)`.",
}

// ---- Paths and URIs

func uriPath(uri string) string {
	u, err := url.Parse(uri)
	if err != nil || u.Scheme != "file" {
		return uri
	}
	path := u.Path
	if len(path) > 2 && path[0] == '/' && path[2] == ':' { // /c:/Users
		path = path[1:]
	}
	return filepath.Clean(filepath.FromSlash(path))
}

func (s *server) uri(path string) string {
	if uri := s.uris[path]; uri != "" {
		return uri
	}
	path = filepath.ToSlash(path)
	if !strings.HasPrefix(path, "/") {
		path = "/" + path
	}
	return (&url.URL{Scheme: "file", Path: path}).String()
}
