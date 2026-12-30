package main

// pkg.go: .cube files inside an ordinary Go package.
//
// index.cube generates index.go beside it. All .cube files of a package are
// checked together, so they can use each other's declarations. The checker
// itself reads one file, so they are joined, with a line in front of each that
// says where it came from.

import (
	"bytes"
	"fmt"
	"go/ast"
	goparser "go/parser"
	"go/scanner"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

// source is one .cube file.
type source struct {
	path     string
	src, out []byte

	pkg     string
	alone   bool            // marked //go:build ignore: not part of the package
	defines map[string]bool // names of checked declarations and constructors
	plain   map[string]bool // of these, the ones that aren't only methods
	uses    map[string]bool // every name in the file
}

const fileMark = "//gocube:file "

// scan reads a file's names, enough to group the files and put them in order.
func (s *source) scan() error {
	fset := token.NewFileSet()
	var failed error
	report := func(pos token.Position, msg string) {
		if failed == nil {
			failed = &posError{pos, msg}
		}
	}
	var sc scanner.Scanner
	sc.Init(fset.AddFile(s.path, -1, len(s.src)), s.src, report, 0)
	var toks []tok
	for {
		pos, kind, lit := sc.Scan()
		toks = append(toks, tok{pos, kind, lit})
		if kind == token.EOF {
			break
		}
	}
	if failed != nil {
		return failed
	}
	if toks[0].kind != token.PACKAGE || toks[1].kind != token.IDENT {
		return &posError{fset.Position(toks[0].pos), "the file must start with a package clause"}
	}
	s.pkg = toks[1].lit
	above := s.src[:fset.Position(toks[0].pos).Offset]
	s.alone = regexp.MustCompile(`(?m)^//go:build ignore$`).Match(above)
	if tag := regexp.MustCompile(`(?m)^//go:build .*`).Find(above); tag != nil && !s.alone {
		return fmt.Errorf("%s: build tags don't work in a .cube file, because all of a package's .cube files are checked together", s.path)
	}
	if bytes.Contains(s.src, []byte(fileMark)) {
		return fmt.Errorf("%s: a file can't contain %q", s.path, fileMark)
	}

	s.defines, s.plain, s.uses = map[string]bool{}, map[string]bool{}, map[string]bool{}
	var open []tok
	start, data := true, false
	for i, t := range toks {
		switch t.kind {
		case token.IDENT:
			s.uses[t.lit] = true
			switch next := toks[i+1]; {
			case start && len(open) == 0 && (t.lit == "pure" || t.lit == "checked" || t.lit == "trusted"):
				if name := declared(toks[i+1:]); name != "" {
					s.defines[name] = true
					k := i + 1
					if toks[k].lit == "pure" {
						k++
					}
					if toks[k].kind != token.FUNC || toks[k+1].kind != token.LPAREN {
						s.plain[name] = true
					}
				}
			case start && len(open) == 0 && (t.lit == "proof" || t.lit == "data") && next.kind == token.IDENT:
				s.defines[next.lit], s.plain[next.lit] = true, true
				data = t.lit == "data"
			case start && len(open) == 1 && data && next.kind == token.LPAREN:
				s.defines[t.lit], s.plain[t.lit] = true, true
			}
		case token.LPAREN, token.LBRACK, token.LBRACE:
			open = append(open, t)
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if len(open) == 0 {
				return &posError{fset.Position(t.pos), fmt.Sprintf("this %s closes nothing", t.kind)}
			}
			if open = open[:len(open)-1]; len(open) == 0 && t.kind != token.RBRACK { // not after the [A] of a data type
				data = false
			}
		}
		start = t.kind == token.SEMICOLON || data && t.kind == token.LBRACE && len(open) == 1
	}
	if len(open) > 0 {
		last := open[len(open)-1]
		return &posError{fset.Position(last.pos), fmt.Sprintf("this %s is never closed", last.kind)}
	}
	return nil
}

// declared finds the name in func F, func (x T) F, type T or func pkg.F.
func declared(toks []tok) string {
	i := 0
	if toks[i].kind == token.IDENT && toks[i].lit == "pure" {
		i++
	}
	if k := toks[i].kind; k != token.FUNC && k != token.TYPE && k != token.VAR && k != token.CONST {
		return ""
	}
	if i++; toks[i].kind == token.LPAREN {
		for toks[i].kind != token.RPAREN {
			if toks[i].kind == token.EOF {
				return ""
			}
			i++
		}
		i++
	}
	if toks[i].kind != token.IDENT {
		return ""
	}
	if toks[i+1].kind == token.PERIOD && toks[i+2].kind == token.IDENT {
		i += 2
	}
	return toks[i].lit
}

func isTest(path string) bool { return strings.HasSuffix(path, "_test.cube") }

// inOrder puts files after the ones they use, because a checked declaration can
// only use earlier ones. Where there is a choice, tests go last. If two files use
// each other, it returns them.
func inOrder(files []*source) (out, circle []*source) {
	slices.SortFunc(files, func(a, b *source) int {
		if isTest(a.path) != isTest(b.path) {
			if isTest(b.path) {
				return -1
			}
			return 1
		}
		return strings.Compare(a.path, b.path)
	})
	state := map[*source]int{} // 1: busy, 2: done
	var visit func(f, from *source)
	visit = func(f, from *source) {
		if state[f] == 1 && circle == nil {
			circle = []*source{from, f}
		}
		if state[f] != 0 {
			return
		}
		state[f] = 1
		for _, g := range files {
			if g == f {
				continue
			}
			for name := range g.defines {
				if f.uses[name] && !f.defines[name] {
					visit(g, f)
					break
				}
			}
		}
		state[f] = 2
		out = append(out, f)
	}
	for _, f := range files {
		visit(f, nil)
	}
	return out, circle
}

func join(files []*source) []byte {
	var all bytes.Buffer
	for _, f := range files {
		name := filepath.Base(f.path)
		fmt.Fprintf(&all, "%s%s\n//line %s:1:1\n%s\n", fileMark, name, name, f.src)
	}
	return all.Bytes()
}

// processPackage checks the .cube files of one package, and fills in their out.
// taken holds the names that the package's other Go files declare.
func processPackage(dir string, files []*source, taken map[string]bool) ([]*Decl, error) {
	files, circle := inOrder(files)
	decls, out, err := processWith(filepath.Join(dir, "package"), join(files), taken)
	if err != nil {
		if circle != nil && strings.Contains(err.Error(), "undefined") {
			err = fmt.Errorf("%w\n%s and %s use each other's declarations. Those can only go one way, except in checked funcs, so that may be why",
				err, filepath.Base(circle[0].path), filepath.Base(circle[1].path))
		}
		return nil, err
	}
	pieces := splitFiles(string(out))
	if err := sameImports(dir, decls, pieces); err != nil {
		return nil, err
	}
	for i, f := range files {
		f.out = []byte(header(f.path) + "\n" + strings.TrimRight(pieces[i].text, "\n") + "\n")
	}
	return decls, nil
}

// sameImports makes sure that every file means the same package by the names in
// trusted declarations: errors.New in one could be another one elsewhere.
func sameImports(dir string, decls []*Decl, pieces []piece) error {
	trusted := map[string]bool{} // errors.New, and time.Time for its methods
	for _, d := range decls {
		if parts := strings.Split(d.Name, "."); d.Kind == "trusted" && len(parts) > 1 && !(d.Method && len(parts) == 2) {
			trusted[parts[0]+"."+parts[1]] = true
		}
	}
	type from struct{ path, file string }
	found := map[string]from{}
	for _, p := range pieces {
		f, err := goparser.ParseFile(token.NewFileSet(), p.name, p.text, goparser.SkipObjectResolution)
		if err != nil {
			return err
		}
		imports := map[string]string{}
		for _, imp := range f.Imports {
			path := strings.Trim(imp.Path.Value, "`\"")
			name := packageName(path)
			if imp.Name != nil {
				name = imp.Name.Name
			}
			imports[name] = path
		}
		ast.Inspect(f, func(n ast.Node) bool {
			s, ok := n.(*ast.SelectorExpr)
			if !ok || err != nil {
				return err == nil
			}
			id, ok := s.X.(*ast.Ident)
			if !ok || !trusted[id.Name+"."+s.Sel.Name] {
				return true
			}
			path, ok := imports[id.Name]
			old, seen := found[id.Name]
			switch {
			case !ok:
				err = fmt.Errorf("%s: it isn't clear which import %s is, so give it that name: import %s \"...\"", filepath.Join(dir, p.name), id.Name, id.Name)
			case !seen:
				found[id.Name] = from{path, p.name}
			case old.path != path:
				err = fmt.Errorf("%s: %s is %s here and %s in %s, so what is trusted about one could be wrong for the other", filepath.Join(dir, p.name), id.Name, path, old.path, old.file)
			}
			return err == nil
		})
		if err != nil {
			return err
		}
	}
	return nil
}

type piece struct{ name, text string }

// splitFiles undoes the joining. Text without marks is one piece.
func splitFiles(text string) []piece {
	if !strings.HasPrefix(text, fileMark) {
		return []piece{{"", text}}
	}
	var out []piece
	for _, part := range strings.Split(text, fileMark)[1:] {
		name, rest, _ := strings.Cut(part, "\n")
		out = append(out, piece{name, rest})
	}
	return out
}

func joinFiles(pieces []piece) []byte {
	var out strings.Builder
	for _, p := range pieces {
		if p.name != "" {
			out.WriteString(fileMark + p.name + "\n")
		}
		out.WriteString(p.text)
	}
	return []byte(out.String())
}

func header(cube string) string {
	return "// Code generated by gocube from " + filepath.Base(cube) + ". DO NOT EDIT.\n"
}

var generated = regexp.MustCompile(`^// Code generated by gocube from (.+\.cube)\. DO NOT EDIT\.\r?\n`)

func goFile(cube string) string { return strings.TrimSuffix(cube, ".cube") + ".go" }

// folder is what a directory holds.
type folder struct {
	packages map[string][]*source       // the .cube files, by package
	taken    map[string]map[string]bool // what the other Go files declare, by package
	goFiles  []string                   // the other Go files
	alone    []*source                  // .cube files that each stand on their own
}

// readDir reads a directory. open holds the text of files that are open in an
// editor, which counts more than what is on disk.
func readDir(dir string, open map[string][]byte) (*folder, error) {
	read := func(path string) ([]byte, error) {
		if text, ok := open[path]; ok {
			return text, nil
		}
		return os.ReadFile(path)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	packages := map[string][]*source{}
	taken := map[string]map[string]bool{}
	var goFiles []string
	var alone []*source
	isCube := map[string]bool{}
	entries = slices.DeleteFunc(entries, func(e os.DirEntry) bool { // as the go command does
		return e.IsDir() || strings.HasPrefix(e.Name(), ".") || strings.HasPrefix(e.Name(), "_")
	})
	for _, e := range entries {
		if strings.HasSuffix(e.Name(), ".cube") {
			s := &source{path: filepath.Join(dir, e.Name())}
			if s.src, err = read(s.path); err != nil {
				return nil, err
			}
			s.src = unixLines(s.src)
			if err := s.scan(); err != nil {
				return nil, err
			}
			if s.alone {
				alone = append(alone, s)
				continue
			}
			packages[s.pkg] = append(packages[s.pkg], s)
			isCube[e.Name()] = true
		}
	}
	for _, e := range entries {
		if !strings.HasSuffix(e.Name(), ".go") {
			continue
		}
		path := filepath.Join(dir, e.Name())
		src, err := read(path)
		if err != nil {
			return nil, err
		}
		cube := strings.TrimSuffix(e.Name(), ".go") + ".cube"
		if m := generated.FindSubmatch(src); m != nil {
			if string(m[1]) != cube || !isCube[cube] {
				return nil, fmt.Errorf("%s was generated from %s, which isn't there any more. Delete it", path, m[1])
			}
			continue
		}
		if isCube[cube] {
			return nil, fmt.Errorf("%s isn't generated by gocube, so I won't replace it. Rename it or %s", path, cube)
		}
		if len(isCube) == 0 {
			continue
		}
		f, err := goparser.ParseFile(token.NewFileSet(), path, src, goparser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		goFiles = append(goFiles, path)
		names := taken[f.Name.Name]
		if names == nil {
			names = map[string]bool{}
			taken[f.Name.Name] = names
		}
		for _, n := range packageNames(f) {
			if packages[f.Name.Name] != nil && builtin[n] && n != "Build" {
				return nil, fmt.Errorf("%s: %s is redefined, but the checker relies on its usual meaning", path, n)
			}
			names[n] = true
		}
	}
	return &folder{packages, taken, goFiles, alone}, nil
}

// buildDir checks the .cube files in a directory. It writes the Go for them, or
// if write is false, it reports Go that is out of date.
func buildDir(dir string, write bool) (summary string, err error) {
	f, err := readDir(dir, nil)
	if err != nil {
		return "", err
	}
	var files []*source
	proofs, funcs, rest := 0, 0, 0
	for _, name := range slices.Sorted(maps.Keys(f.packages)) {
		decls, err := processPackage(dir, f.packages[name], f.taken[name])
		if err != nil {
			return "", err
		}
		vars := map[string]bool{}
		for _, d := range decls {
			vars[d.Name] = d.Kind == "var"
		}
		for _, path := range f.goFiles {
			src, err := os.ReadFile(path)
			if err == nil {
				err = unchanged(path, src, vars)
			}
			if err != nil {
				return "", err
			}
		}
		for _, d := range decls {
			switch {
			case d.Std:
			case d.Proof:
				proofs++
			case d.Kind == "checked":
				funcs++
			default:
				rest++
			}
		}
		files = append(files, f.packages[name]...)
	}
	for _, f := range files {
		old, err := os.ReadFile(goFile(f.path))
		if err == nil && bytes.Equal(unixLines(old), f.out) {
			continue
		}
		if !write {
			return "", fmt.Errorf("%s is out of date. Run gocube build", goFile(f.path))
		}
		if err := replaceFile(goFile(f.path), f.out); err != nil {
			return "", err
		}
	}
	if len(files) == 0 {
		return "", nil
	}
	return fmt.Sprintf("ok  %s  (%s, %s, %s)", dir, plural(proofs, "proof"), plural(funcs, "checked func"), plural(rest, "other declaration")), nil
}

// unixLines undoes what git may do to line ends on Windows.
func unixLines(b []byte) []byte { return bytes.ReplaceAll(b, []byte("\r\n"), []byte("\n")) }

func plural(n int, what string) string {
	if n != 1 {
		what += "s"
	}
	return fmt.Sprintf("%d %s", n, what)
}

// replaceFile writes a whole file or nothing.
func replaceFile(path string, data []byte) error {
	tmp, err := os.CreateTemp(filepath.Dir(path), ".gocube-*")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	_, err = tmp.Write(data)
	if e := tmp.Close(); err == nil {
		err = e
	}
	if err == nil {
		err = os.Chmod(tmp.Name(), 0o644)
	}
	if err != nil {
		return err
	}
	return os.Rename(tmp.Name(), path)
}

// packageNames lists what a Go file declares at the top level.
func packageNames(f *ast.File) (names []string) {
	for _, d := range f.Decls {
		switch d := d.(type) {
		case *ast.FuncDecl:
			if d.Recv == nil {
				names = append(names, d.Name.Name)
			}
		case *ast.GenDecl:
			for _, s := range d.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					names = append(names, s.Name.Name)
				case *ast.ValueSpec:
					for _, id := range s.Names {
						names = append(names, id.Name)
					}
				}
			}
		}
	}
	return names
}

// buildAll handles a list of directories. As with the go command, dir/... means
// everything below dir too.
func buildAll(patterns []string, write bool) error {
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	var dirs []string
	for _, p := range patterns {
		root, all := strings.CutSuffix(filepath.ToSlash(p), "/...")
		if p == "..." {
			root, all = ".", true
		}
		if !all {
			dirs = append(dirs, filepath.Clean(p))
			continue
		}
		err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
			if err != nil || !d.IsDir() {
				return err
			}
			n := d.Name()
			if path != root && (n == "testdata" || n == "vendor" || strings.HasPrefix(n, ".") || strings.HasPrefix(n, "_")) {
				return filepath.SkipDir
			}
			dirs = append(dirs, filepath.Clean(path))
			return nil
		})
		if err != nil {
			return err
		}
	}
	failed, found := 0, 0
	for _, dir := range dirs {
		summary, err := buildDir(dir, write)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			failed++
		} else if summary != "" {
			fmt.Println(summary)
			found++
		}
	}
	if failed > 0 {
		return fmt.Errorf("%s failed", plural(failed, "package"))
	}
	if found == 0 {
		return fmt.Errorf("no .cube files in %s", strings.Join(patterns, " "))
	}
	return nil
}
