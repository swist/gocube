package main

// analyse.go: what the language server knows about a package. Unlike gocube
// check, it doesn't stop at the first error.

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"
)

type problem struct {
	pos  token.Position // Column 0: the whole line
	msg  string
	soft bool // follows from another problem
}

// place is a name in a .cube file, and what to show for it.
type place struct {
	pos  token.Position
	name string
	kind string // of declaration, or "constructor"
	text string // Go or proof source, without a body
	doc  string // the comment above

	alone bool // only its own file can use it
}

type analysis struct {
	problems []problem
	places   []place
	files    []*source // with out, if there are no problems
}

// analyse checks one package. If that goes well, the files get their Go.
func analyse(dir string, files []*source, taken map[string]bool) (a analysis) {
	files, circle := inOrder(files)
	a.files = files
	src := join(files)
	fset := token.NewFileSet()
	file := fset.AddFile(filepath.Join(dir, "package"), -1, len(src))
	report := func(e *Error, soft bool) {
		msg := withLines(fset, e.Msg)
		if circle != nil && strings.HasPrefix(msg, "undefined") {
			msg += fmt.Sprintf("\n%s and %s use each other's declarations, so that may be why", filepath.Base(circle[0].path), filepath.Base(circle[1].path))
		}
		a.problems = append(a.problems, problem{fset.Position(e.Pos), msg, soft})
	}

	defer func() {
		for i := range a.places {
			a.places[i].alone = files[0].alone
		}
	}()
	var decls []*Decl
	var p *parser
	var sh *shared
	if e := try(func() {
		sh = readShared(fset, file, src)
		decls, p = parseWith(file, src, sh.cons, sh.merge)
	}); e != nil {
		report(e, false)
		return a
	}
	ck, ordered := prepare(fset, file, decls, p, sh, taken)
	for _, d := range decls {
		a.places = append(a.places, p.places(d, fset)...)
	}
	failed := map[string]bool{}
	for _, d := range ordered {
		names := []string{d.Name, shortName(d.Name)}
		for _, c := range d.Cons {
			names = append(names, c.Name)
		}
		// Something that uses a failed declaration would only fail again.
		uses := ""
		for _, t := range d.toks[d.NameTok+1 : d.Last] {
			if t.kind == token.IDENT && failed[t.lit] {
				uses = t.lit
				break
			}
		}
		if uses != "" {
			report(&Error{d.At, fmt.Sprintf("not checked, because it uses %s, which has an error", uses)}, true)
		} else if known := ck.Globals[d.Name] != nil; known {
			report(&Error{d.At, d.Name + " is already declared"}, false)
			continue // the first one is fine
		} else if e := try(func() { ck.decl(d) }); e != nil {
			report(e, false)
		} else {
			continue
		}
		for _, n := range names {
			failed[n] = true
			delete(ck.Globals, n)
		}
	}
	// Funcs only rely on each other's contracts, so each body can have its own error.
	for i := 0; i < len(ck.Bodies); i++ {
		if e := try(func() { ck.check(i) }); e != nil {
			report(e, false)
		}
	}
	if e := try(ck.mixed); e != nil {
		report(e, false)
	}
	if len(a.problems) == 0 {
		for _, e := range ck.noHangs() {
			report(e, false)
		}
	}
	if len(a.problems) > 0 {
		return a
	}
	if _, err := processPackage(dir, files, taken); err != nil {
		a.problems = append(a.problems, asProblem(err, files[0].path))
	}
	return a
}

func asProblem(err error, path string) problem {
	var at *posError
	if errors.As(err, &at) {
		return problem{at.Pos, strings.TrimPrefix(err.Error(), at.Pos.String()+": "), false}
	}
	return problem{token.Position{Filename: path, Line: 1}, err.Error(), false}
}

// places lists what d declares.
func (p *parser) places(d *Decl, fset *token.FileSet) []place {
	text := func(from, to token.Pos) string {
		return strings.TrimSpace(string(p.src[p.file.Offset(from):p.file.Offset(to)]))
	}
	end := p.toks[d.Last].pos
	if d.Body != nil {
		// The body is the last { } of the declaration.
		depth := 0
		for i := d.Last - 1; i > d.NameTok; i-- {
			if k := p.toks[i].kind; k == token.RBRACE {
				depth++
			} else if k == token.LBRACE {
				if depth--; depth == 0 {
					end = p.toks[i].pos
					break
				}
			}
		}
	}
	doc := p.docAbove(d.At)
	out := []place{{fset.Position(p.toks[d.NameTok].pos), shortName(d.Name), d.Kind, text(d.At, end), doc, false}}
	for _, c := range d.Cons {
		s := text(c.At, p.toks[d.Last].pos)
		for i := d.NameTok; i < d.Last; i++ { // up to the end of its line
			if t := p.toks[i]; t.pos > c.At && (t.kind == token.SEMICOLON || t.kind == token.RBRACE) {
				s = text(c.At, t.pos)
				break
			}
		}
		out = append(out, place{fset.Position(c.At), c.Name, "constructor", s, "A constructor of " + d.Name + ".", false})
	}
	return out
}

// shortName leaves out what is in front of a dot: the type of a method, or a package.
func shortName(name string) string { return name[strings.LastIndex(name, ".")+1:] }

// docAbove reads the // lines directly above pos.
func (p *parser) docAbove(pos token.Pos) string {
	lines := strings.Split(string(p.src[:p.file.Offset(pos)]), "\n")
	var doc []string
	for i := len(lines) - 2; i >= 0 && strings.HasPrefix(lines[i], "//") && !strings.HasPrefix(lines[i], "//line ") && !strings.HasPrefix(lines[i], "// ----"); i-- {
		doc = append(doc, strings.TrimPrefix(strings.TrimPrefix(lines[i], "//"), " "))
	}
	slices.Reverse(doc)
	return strings.Join(doc, "\n")
}

// ---- Errors in plain Go

// goChecker type-checks generated Go. It asks the go command where to find what
// the package imports, and remembers the answer.
type goChecker struct {
	exports map[string]map[string]string // by directory and imports
}

// check reports the Go errors that are in .cube files. goFiles are the other
// files in the directory.
func (g *goChecker) check(dir, pkg string, files []*source, goFiles []string) (out []problem, err error) {
	fset := token.NewFileSet()
	var parsed []*ast.File
	imports := map[string]bool{}
	add := func(f *ast.File) {
		parsed = append(parsed, f)
		for _, i := range f.Imports {
			if path := strings.Trim(i.Path.Value, "\"`"); path != "unsafe" && path != "C" {
				imports[path] = true
			}
		}
	}
	for _, s := range files {
		f, err := goparser.ParseFile(fset, goFile(s.path), s.out, 0)
		if err != nil {
			return nil, err
		}
		add(f)
	}
	for _, path := range goFiles {
		if ok, err := build.Default.MatchFile(dir, filepath.Base(path)); !ok || err != nil || strings.HasSuffix(path, "_test.go") {
			continue
		}
		if f, err := goparser.ParseFile(fset, path, nil, 0); err == nil && f.Name.Name == pkg {
			add(f)
		}
	}
	exports := map[string]string{}
	if len(imports) > 0 {
		if exports, err = g.find(dir, slices.Sorted(maps.Keys(imports))); err != nil {
			return nil, err
		}
	}
	conf := types.Config{
		FakeImportC: true,
		Importer: importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
			if exports[path] == "" {
				return nil, fmt.Errorf("can't find or build package %s", path)
			}
			return os.Open(exports[path])
		}),
		Error: func(err error) {
			var e types.Error
			if errors.As(err, &e) && strings.HasSuffix(fset.Position(e.Pos).Filename, ".cube") {
				at := fset.Position(e.Pos)
				at.Column = 0 // erasing moves things about within a line
				out = append(out, problem{at, strings.TrimSpace(e.Msg), false})
			}
		},
	}
	conf.Check(pkg, fset, parsed, nil) // errors go to conf.Error
	return out, nil
}

func (g *goChecker) find(dir string, imports []string) (map[string]string, error) {
	key := dir + "\n" + strings.Join(imports, "\n")
	if found := g.exports[key]; found != nil {
		return found, nil
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	args := append([]string{"list", "-e", "-export", "-deps", "-f", "{{if .Export}}{{.ImportPath}}={{.Export}}{{end}}", "--"}, imports...)
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir = dir
	var stderr strings.Builder
	cmd.Stderr = &stderr
	b, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list: %w\n%s", err, stderr.String())
	}
	found := map[string]string{}
	for line := range strings.Lines(string(b)) {
		if path, file, ok := strings.Cut(strings.TrimSpace(line), "="); ok {
			found[path] = file
		}
	}
	if g.exports == nil {
		g.exports = map[string]map[string]string{}
	}
	g.exports[key] = found
	return found, nil
}

// forget makes the next check look for the imports again.
func (g *goChecker) forget() { g.exports = nil }
