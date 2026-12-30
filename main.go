// Command gocube checks cubical proofs written beside Go code, and erases them.
//
//	gocube check file.cube    check every pure func and proof
//	gocube erase file.cube    check, then print plain Go
//	gocube build ./...        check packages, and write x.go beside each x.cube
//	gocube verify ./...       the same, but only report Go that is out of date
//	gocube lsp                be a language server on stdin and stdout
package main

import (
	"cmp"
	"fmt"
	"go/ast"
	goparser "go/parser"
	"go/token"
	"maps"
	"os"
	"runtime/debug"
	"strings"
)

// posError is an error at a place in a file.
type posError struct {
	Pos token.Position
	Msg string
}

func (e *posError) Error() string { return e.Pos.String() + ": " + e.Msg }

// process checks a file and returns its declarations and the erased Go. If type
// arguments were left out, it adds them and checks the result too.
func process(name string, src []byte) (decls []*Decl, out []byte, err error) {
	return processWith(name, src, nil)
}

// processWith also takes names that the generated Go mustn't declare, because
// other files of the package do.
func processWith(name string, src []byte, taken map[string]bool) (decls []*Decl, out []byte, err error) {
	decls, out, full, err := pass(name, src, taken, false)
	if err != nil || full == nil {
		return decls, out, err
	}
	decls, out, more, err := pass(name, full, taken, true)
	if err == nil && more != nil {
		err = fmt.Errorf("%s: type arguments are still missing after adding them, which is a bug in gocube", name)
	}
	return decls, out, err
}

// pass checks a file once. If there were type arguments missing, it returns the
// source with them instead of the erased Go.
func pass(name string, src []byte, taken map[string]bool, again bool) (decls []*Decl, out, full []byte, err error) {
	fset := token.NewFileSet()
	file := fset.AddFile(name, -1, len(src))
	note := ""
	defer func() {
		if r := recover(); r != nil {
			if e, ok := r.(*noZ3); ok {
				err = e
				return
			}
			e, ok := r.(*Error)
			if !ok {
				panic(r)
			}
			err = &posError{fset.Position(e.Pos), note + withLines(fset, fromInstance.Replace(e.Msg))}
		}
	}()
	sh := readShared(fset, file, src)
	decls, p := parseWith(file, src, sh.cons, sh.merge)
	ck, ordered := prepare(fset, file, decls, p, sh, taken)
	if again { // it passed once already
		note = "with its type arguments written out, this fails, which is a bug in gocube: "
	}
	for _, d := range ordered {
		if d.Std {
			decls = append(decls, d)
		}
		ck.decl(d)
	}
	for i := 0; i < len(ck.Bodies); i++ {
		ck.check(i)
	}
	ck.mixed()
	for _, e := range ck.noHangs() {
		panic(e)
	}
	note = ""
	maps.DeleteFunc(ck.Missing, func(at token.Pos, _ string) bool { // in another package
		return int(at) < file.Base() || int(at) > file.Base()+file.Size()
	})
	if len(ck.Missing) > 0 {
		return decls, nil, fillIn(file, src, ck.Missing), nil
	}
	ck.convertSpans(p)
	out = p.emit(name, decls, ck)
	if ck.Build && taken["Build"] {
		return decls, nil, nil, fmt.Errorf("%s: Build is redefined in another file, but the checker relies on its usual meaning", name)
	}
	pieces, cubes := splitFiles(string(out)), splitFiles(string(src))
	for i, f := range pieces {
		pieces[i].text = withoutImports(cubes[i].text, f.text)
		if err := checkErased(cmp.Or(f.name, name), []byte(f.text), ck.Build, ck.Sync); err != nil {
			return decls, nil, nil, err
		}
		if err := unchanged(cmp.Or(f.name, name), []byte(f.text), ck.Vars); err != nil {
			return decls, nil, nil, err
		}
	}
	if ck.Build {
		pieces[0].text += buildFunc
	}
	if wide {
		pieces[0].text += onlyWide
	}
	return decls, joinFiles(pieces), nil, nil
}

// check checks one of the bodies. That can add more of them.
func (ck *Checker) check(i int) {
	ck.Bodies[i]()
	if i == len(ck.Bodies)-1 {
		ck.crossChecks()
	}
}

// usedFirst puts declarations after the ones that they use, as Go doesn't mind the
// order. Those that use each other stay as they are, and then only the bodies of
// checked funcs can do that.
func usedFirst(decls []*Decl, consts map[string]*constDecl) (out []*Decl) {
	names := map[string][]*Decl{}
	full := map[string]bool{}
	for _, d := range decls {
		short := shortName(d.Name)
		names[short] = append(names[short], d)
		full[d.Name] = true
		for _, con := range d.Cons {
			if strings.Contains(con.Name, ".") { // see share.go
				names[con.Name] = append(names[con.Name], d)
			}
		}
	}
	seen := map[*Decl]bool{}
	known := map[*constDecl]bool{}
	var add func(d *Decl)
	variable := false // it's for a variable, which may be what a checked func gives
	std := false      // it's for something from another package, which knows nothing of this one
	var look func(toks []tok, from, to int)
	look = func(toks []tok, from, to int) {
		for i := from; i < to; i++ {
			if toks[i].kind != token.IDENT {
				continue
			}
			name := toks[i].lit
			if i > 1 && toks[i-1].kind == token.PERIOD {
				name = toks[i-2].lit + "." + name
			}
			if k := consts[name]; k != nil && !known[k] { // its type has to be there
				known[k] = true
				look(k.toks, k.first, k.last)
			}
			exact := ""
			if i > 1 && toks[i-1].kind == token.PERIOD && full[toks[i-2].lit+"."+toks[i].lit] {
				exact = toks[i-2].lit + "." + toks[i].lit // pkg.Name, and not a method that is also called Name
			}
			if strings.Contains(toks[i].lit, ".") { // see share.go
				exact = toks[i].lit
				for _, u := range names[exact] { // it's a constructor of that
					add(u)
				}
			}
			for _, u := range names[shortName(toks[i].lit)] {
				if exact != "" && u.Name != exact || std && !u.Std && !strings.Contains(u.Name, ".") {
					continue
				}
				if after := toks[max(i-1, 0)].kind == token.PERIOD; after && !u.Method && u.Kind != "trusted" {
					continue // a field
				} else if !after && exact == "" && strings.Contains(u.Name, ".") {
					continue // a field in its declaration, or a parameter, that has the name of something else
				}
				if u.Kind == "checked" && !variable {
					continue // only bodies can use it, and those come last
				}
				add(u)
			}
		}
	}
	add = func(d *Decl) {
		if !seen[d] {
			seen[d] = true
			old, oldStd := variable, std
			variable, std = d.Kind == "var" || d.Kind == "value", d.Std
			look(d.toks, d.First, d.Last)
			for _, name := range d.Iface.embeds() {
				for _, u := range names[shortName(name)] {
					if u.Name == name {
						add(u)
					}
				}
			}
			variable, std = old, oldStd
			out = append(out, d)
		}
	}
	for _, d := range decls {
		add(d)
	}
	return out
}

// checkErased makes sure the output is Go, and that the unchecked part of the
// file doesn't redefine a name the checker gave a meaning to.
func checkErased(name string, out []byte, build, sync bool) error {
	f, err := goparser.ParseFile(token.NewFileSet(), name, out, 0)
	if err != nil {
		return fmt.Errorf("after erasing proofs, this isn't valid Go: %w", err)
	}
	for _, imp := range f.Imports {
		if imp.Name != nil && imp.Name.Name == "." {
			return fmt.Errorf("%s: dot imports could hide a name the checker relies on", name)
		}
	}
	if sync {
		if err := checkSync(name, f); err != nil {
			return err
		}
	}
	for n := range builtin {
		if f.Scope.Lookup(n) != nil && (n != "Build" || build) {
			return fmt.Errorf("%s: %s is redefined, but the checker relies on its usual meaning", name, n)
		}
	}
	return nil
}

// checkSync makes sure that sync is the one from Go's own library.
func checkSync(name string, f *ast.File) error {
	used, imported := false, false
	ast.Inspect(f, func(n ast.Node) bool {
		if s, ok := n.(*ast.SelectorExpr); ok && (s.Sel.Name == "WaitGroup" || s.Sel.Name == "Mutex" || s.Sel.Name == "RWMutex") {
			id, ok := s.X.(*ast.Ident)
			used = used || ok && id.Name == "sync"
		}
		return true
	})
	for _, imp := range f.Imports {
		imported = imported || imp.Path.Value == `"sync"` && imp.Name == nil
	}
	if used && !imported {
		return fmt.Errorf("%s: sync needs a plain import \"sync\"", name)
	}
	return nil
}

func main() {
	if os.Getenv("GOGC") == "" {
		debug.SetGCPercent(400) // proofs make a lot of garbage
	}
	err := run(os.Args[1:])
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(args []string) error {
	if len(args) > 0 && (args[0] == "build" || args[0] == "verify") {
		return buildAll(args[1:], args[0] == "build")
	}
	if len(args) == 1 && args[0] == "lsp" {
		return newServer(os.Stdin, os.Stdout).run()
	}
	if len(args) != 2 || (args[0] != "check" && args[0] != "erase") {
		fmt.Fprintln(os.Stderr, "usage: gocube check|erase file.cube\n       gocube build|verify [dir | dir/...]\n       gocube lsp")
		os.Exit(2)
	}
	src, err := os.ReadFile(args[1])
	if err != nil {
		return err
	}
	decls, out, err := process(args[1], src)
	if err != nil {
		return err
	}
	if args[0] == "erase" {
		_, err = os.Stdout.Write(out)
		return err
	}
	for _, d := range decls {
		if d.Std {
			continue
		}
		fmt.Printf("ok  %-5s %s\n", d.Kind, d.Name)
	}
	return nil
}
