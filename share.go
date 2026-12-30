package main

// share.go: what a package can use of another package's .cube files.
//
//	import "example.com/shop/kube"
//
//	proof Mine(...) kube.Settled[ok] { ... }
//
// A package of the same module can use everything there that has a capital letter: pure
// funcs, types, data and proofs, and also what is trusted there. The declarations that it needs are
// read and checked again, together with its own. So it doesn't matter whether anybody has
// checked the other package, or whether its Go is up to date.
//
// Go only sees what isn't erased. So for that, the other package is an ordinary import.

import (
	"bytes"
	"go/ast"
	goparser "go/parser"
	"go/scanner"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// shared is what a file gets from the .cube files of other packages.
type shared struct {
	files      *token.FileSet
	at         token.Pos // where to report what's wrong
	root, path string    // of the module

	names   map[string]string // of packages, to their paths: the user's imports, and what those import
	cubes   map[string]bool   // which of these names are for a package with .cube files
	cons    map[string]*Con
	decls   []*Decl
	parsers []*parser
	busy    []string // paths that are being read
	done    map[string]bool
}

// readShared reads the .cube files of the packages that a file imports, if they are in the same module.
func readShared(files *token.FileSet, file *token.File, src []byte) *shared {
	s := &shared{files: files, at: file.Pos(0), names: map[string]string{}, cubes: map[string]bool{}, cons: map[string]*Con{}, done: map[string]bool{}}
	if s.root, s.path = moduleOf(dirOf(file)); s.root == "" {
		return s
	}
	all := imports(scanIn(file, src))
	for _, im := range all {
		if s.names[im.name] == "" {
			s.names[im.name] = im.path
		}
	}
	for _, im := range all {
		if s.names[im.name] == im.path { // if not, then two files mean different packages by it
			s.at = file.Pos(max(bytes.Index(src, []byte(strconv.Quote(im.path))), 0))
			s.read(im)
		}
	}
	return s
}

// scanAll gives the tokens of a file. Whoever parses it reports what is wrong with it.
func scanAll(src []byte) []tok {
	return scanIn(token.NewFileSet().AddFile("", -1, len(src)), src)
}

// scanIn also tells file where its lines start.
func scanIn(file *token.File, src []byte) (toks []tok) {
	var sc scanner.Scanner
	sc.Init(file, src, func(token.Position, string) {}, 0)
	for {
		pos, kind, lit := sc.Scan()
		if toks = append(toks, tok{pos, kind, lit}); kind == token.EOF {
			return toks
		}
	}
}

var moduleLine = regexp.MustCompile(`(?m)^module\s+"?([^\s"]+)`)

// moduleOf finds the module that a directory is in.
func moduleOf(dir string) (root, path string) {
	for {
		if text, err := os.ReadFile(filepath.Join(dir, "go.mod")); err == nil {
			if m := moduleLine.FindSubmatch(text); m != nil {
				return dir, string(m[1])
			}
			return "", ""
		}
		up := filepath.Dir(dir)
		if up == dir {
			return "", ""
		}
		dir = up
	}
}

// read reads one package, after the ones that it imports.
func (s *shared) read(im imported) {
	below, ok := strings.CutPrefix(im.path, s.path+"/")
	if !ok || s.done[im.path] {
		return
	}
	dir := filepath.Join(s.root, filepath.FromSlash(below))
	files := s.sources(dir)
	if len(files) == 0 {
		return
	}
	if slices.Contains(s.busy, im.path) {
		fail(s.at, "these packages import each other: %s", strings.Join(append(s.busy, im.path), ", "))
	}
	s.busy = append(s.busy, im.path)
	src := join(files)
	as := map[string]string{} // what the file calls a package, and what it's called here
	for _, x := range imports(scanAll(src)) {
		as[x.name] = s.nameOf(x)
		s.read(imported{as[x.name], x.path})
	}
	own := map[string]bool{}
	for _, f := range files {
		maps.Copy(own, f.plain)
	}
	decls, p := parseWith(s.files.AddFile(filepath.Join(dir, "package"), -1, len(src)), src, s.cons, func(toks []tok) []tok {
		for i, t := range toks {
			if to, ok := as[t.lit]; ok && t.kind == token.IDENT && toks[i+1].kind == token.PERIOD && toks[i-1].kind != token.PERIOD {
				toks[i].lit = to
			}
		}
		return s.merge(withPackage(toks, im.name, own))
	})
	for _, d := range decls {
		d.Std = true
	}
	s.decls, s.parsers = append(s.decls, decls...), append(s.parsers, p)
	s.cubes[im.name], s.done[im.path] = true, true
	s.busy = s.busy[:len(s.busy)-1]
}

func (s *shared) sources(dir string) []*source {
	paths, _ := filepath.Glob(filepath.Join(dir, "*.cube"))
	var files []*source
	for _, path := range paths {
		if isTest(path) {
			continue
		}
		f := &source{path: path}
		var err error
		if f.src, err = os.ReadFile(path); err == nil {
			f.src = unixLines(f.src)
			err = f.scan()
		}
		if err != nil {
			fail(s.at, "a package that this one imports can't be read: %v", err)
		}
		if !f.alone {
			files = append(files, f)
		}
	}
	files, _ = inOrder(files)
	return files
}

// nameOf is what a package is called here. The user may have a name for it.
func (s *shared) nameOf(im imported) string {
	found := ""
	for name, path := range s.names {
		if path == im.path && (found == "" || name < found) {
			found = name
		}
	}
	if found != "" {
		return found
	}
	name := im.name
	if s.names[name] != "" {
		name += "ᕀ" + strconv.Itoa(len(s.names))
	}
	s.names[name] = im.path
	return name
}

// withPackage puts the name of the package in front of what it declares, so that Moment is kube.Moment
// everywhere. Fields, methods and the names in Name: value stay as they are. A parameter may have the name of
// something that is declared, and then it's renamed in all places, which changes nothing.
func withPackage(toks []tok, pkg string, own map[string]bool) []tok {
	type block struct {
		kind   token.Token     // { ( [, or what it belongs to
		fields map[string]bool // of a struct. A later one can mention them in its type
		next   []string        // the ones that this line declares
	}
	var open []block
	var after map[string]bool // the fields, in what a struct requires
	field := false            // the last one was a field, as X in X, Y int
	method := -1              // where the name of a method comes
	declare := func() {
		if len(open) > 0 {
			b := &open[len(open)-1]
			for _, name := range b.next {
				b.fields[name] = true
			}
			b.next = nil
		}
	}
	for i, t := range toks {
		switch t.kind {
		case token.FUNC:
			if len(open) == 0 && toks[i+1].kind == token.LPAREN && (i < 2 || toks[i-1].kind == token.SEMICOLON || toks[i-2].kind == token.SEMICOLON) { // func or pure func
				method = 0
			}
		case token.LBRACE, token.LPAREN, token.LBRACK:
			b := block{kind: t.kind}
			if before := toks[max(i-1, 0)].kind; t.kind == token.LBRACE && (before == token.STRUCT || before == token.INTERFACE) {
				b = block{kind: before, fields: map[string]bool{}}
			}
			open = append(open, b)
		case token.RBRACE, token.RPAREN, token.RBRACK:
			declare()
			if len(open) == 1 {
				after = open[0].fields
				if method == 0 {
					method = i + 1
				}
			}
			open = open[:max(len(open)-1, 0)]
		case token.SEMICOLON:
			declare()
			if len(open) == 0 {
				after, method = nil, -1
			}
		case token.IDENT:
			in, before, next := block{}, toks[max(i-1, 0)].kind, toks[i+1].kind
			if len(open) > 0 {
				in = open[len(open)-1]
			}
			starts := before == token.SEMICOLON || before == token.LBRACE || field && before == token.COMMA
			field = in.fields != nil && starts && next != token.SEMICOLON && next != token.RBRACE
			if field && in.kind == token.STRUCT {
				open[len(open)-1].next = append(in.next, t.lit)
			}
			isField := after[t.lit] || slices.ContainsFunc(open, func(b block) bool { return b.fields[t.lit] })
			if own[t.lit] && !field && !isField && i != method && before != token.PERIOD && !(in.kind == token.LBRACE && next == token.COLON) {
				toks[i].lit = pkg + "." + t.lit
			}
		}
	}
	return toks
}

// merge makes one name of kube.Moment.
func (s *shared) merge(toks []tok) []tok {
	if len(s.cubes) == 0 {
		return toks
	}
	out := toks[:0:0]
	for i := 0; i < len(toks); i++ {
		t := toks[i]
		if t.kind == token.IDENT && s.cubes[t.lit] && i > 0 && toks[i-1].kind != token.PERIOD && toks[i+1].kind == token.PERIOD && toks[i+2].kind == token.IDENT {
			i += 2
			if t.lit += "." + toks[i].lit; !token.IsExported(toks[i].lit) {
				fail(toks[i].pos, "%s starts with a small letter, so only its own package can use it", t.lit)
			}
		}
		out = append(out, t)
	}
	return out
}

// withoutImports takes out the imports that only proofs and contracts use, because Go wants every import to be
// used. One that nothing uses stays, and then Go reports it.
func withoutImports(cube, out string) string {
	files := token.NewFileSet()
	f, err := goparser.ParseFile(files, "", out, goparser.SkipObjectResolution)
	if err != nil {
		return out // checkErased reports it
	}
	used := map[string]bool{}
	ast.Inspect(f, func(n ast.Node) bool {
		if s, ok := n.(*ast.SelectorExpr); ok {
			if x, ok := s.X.(*ast.Ident); ok {
				used[x.Name] = true
			}
		}
		return true
	})
	erased := map[string]bool{}
	toks := scanAll([]byte(cube))
	for i, t := range toks {
		if t.kind == token.IDENT && toks[i+1].kind == token.PERIOD {
			erased[t.lit] = !used[t.lit]
		}
	}
	text := []byte(out)
	clear := func(n ast.Node) {
		for i := files.Position(n.Pos()).Offset; i < files.Position(n.End()).Offset; i++ {
			if text[i] != '\n' {
				text[i] = ' '
			}
		}
	}
	for _, d := range f.Decls {
		d, ok := d.(*ast.GenDecl)
		if !ok || d.Tok != token.IMPORT {
			continue
		}
		left := 0
		for _, s := range d.Specs {
			im := s.(*ast.ImportSpec)
			path, _ := strconv.Unquote(im.Path.Value)
			name := packageName(path)
			if im.Name != nil {
				name = im.Name.Name
			}
			if erased[name] {
				clear(im)
			} else {
				left++
			}
		}
		if left == 0 {
			clear(d)
		}
	}
	return string(text)
}
