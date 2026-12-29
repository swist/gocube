package main

// std.go: what is known of Go's own library.
//
// If a file imports time, the checker reads std/time.cube, which is part of gocube. It has
// trusted declarations, the same as you would write yourself. Only those that are used
// count. One of your own takes the place of the one that is there.
//
// Nobody proves that these are right. TestLibrary makes the Go compiler compare all of them
// with the real thing, but that only goes for the types.

import (
	"embed"
	"go/token"
	"maps"
	"slices"
	"strconv"
	"strings"
)

//go:embed all:std
var library embed.FS

// imported is one import. In other is the name that a package has in another file.
type imported struct{ name, path string }

// imports reads the imports from the tokens of a file, or of several that are joined.
func imports(toks []tok) (out []imported) {
	one := func(i int) int {
		name := ""
		if k := toks[i].kind; k == token.IDENT || k == token.PERIOD {
			name = toks[i].lit
			i++
		}
		if toks[i].kind == token.STRING {
			if path, err := strconv.Unquote(toks[i].lit); err == nil {
				if name == "" {
					name = packageName(path)
				}
				if im := (imported{name, path}); name != "_" && name != "." && !slices.Contains(out, im) {
					out = append(out, im)
				}
			}
			i++
		}
		return i
	}
	depth := 0
	for i := 0; toks[i].kind != token.EOF; i++ {
		switch toks[i].kind {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
		case token.IMPORT:
			if depth > 0 {
				continue
			}
			if toks[i+1].kind != token.LPAREN {
				i = one(i+1) - 1
				continue
			}
			for i += 2; toks[i].kind != token.RPAREN && toks[i].kind != token.EOF; i++ {
				i = one(i)
				if toks[i].kind != token.SEMICOLON {
					break
				}
			}
		}
	}
	return out
}

// packageName guesses the name of a package. For those in std it's certain.
func packageName(path string) string {
	parts := strings.Split(path, "/")
	n := len(parts)
	if src, err := library.ReadFile("std/" + path + ".cube"); err == nil {
		first, _, _ := strings.Cut(string(src), "\n")
		return strings.TrimPrefix(first, "package ")
	}
	if last := parts[n-1]; n > 1 && len(last) > 1 && last[0] == 'v' && last != "v1" {
		if _, err := strconv.Atoi(last[1:]); err == nil {
			return parts[n-2]
		}
	}
	return parts[n-1]
}

// prepare makes a checker for a file. It returns the file's declarations, together with
// those from std that they use, in the order in which they have to be checked.
func prepare(files *token.FileSet, file *token.File, decls []*Decl, p *parser, taken map[string]bool) (*Checker, []*Decl) {
	ck := newChecker()
	ck.File, ck.Taken = file, taken
	names := map[string]string{} // of a package that was read, to its path
	var todo []imported
	add := func(path, name string) string {
		if old, ok := names[name]; ok && old != path {
			name += "·" + strconv.Itoa(len(names))
		}
		if names[name] == "" {
			names[name] = path
			todo = append(todo, imported{name, path})
		}
		return name
	}
	for _, im := range p.imports {
		add(im.path, im.name)
	}
	mine := map[string]bool{}
	for _, d := range decls {
		mine[d.Name] = true
	}
	consts := map[string]*constDecl{}
	var lib []*Decl
	for len(todo) > 0 {
		im := todo[0]
		todo = todo[1:]
		src, err := library.ReadFile("std/" + im.path + ".cube")
		if err != nil {
			continue
		}
		f := files.AddFile("std/"+im.path+".cube", -1, len(src))
		more, q := parseWith(f, src, map[string]*Con{}, func(own string, imports []imported) map[string]string {
			as := map[string]string{own: im.name}
			for _, x := range imports {
				if x.path == im.path {
					continue
				}
				to := ""
				for name, path := range names { // the name that the user has for it
					if path == x.path && (to == "" || name < to) {
						to = name
					}
				}
				if to == "" {
					to = add(x.path, x.name)
				}
				as[x.name] = to
			}
			return as
		})
		for _, d := range more {
			if !mine[d.Name] {
				d.Std = true
				lib = append(lib, d)
			}
		}
		maps.Copy(consts, q.consts)
	}
	maps.Copy(consts, p.consts)
	ck.Consts = consts
	ck.PointerMethods = map[string]bool{}
	for _, d := range slices.Concat(lib, decls) {
		if d.Method && len(d.Params) > 0 {
			if _, ok := d.Params[0].Type.(*Deref); ok {
				ck.PointerMethods[d.Name[strings.LastIndex(d.Name, ".")+1:]] = true
			}
		}
	}

	// Which are used?
	used := map[string]bool{".Error": true} // time.Duration, and .Seconds
	methods := func(d *Decl) { // whatever goes in an interface has to have these
		if d.Iface != nil {
			for _, m := range d.Iface.Methods {
				used["."+m] = true
			}
		}
	}
	seen := map[*constDecl]bool{}
	var look func(toks []tok, from, to int)
	look = func(toks []tok, from, to int) {
		for i := from; i < to; i++ {
			t := toks[i]
			if t.kind != token.IDENT {
				continue
			}
			if t.lit == "int64" || t.lit == "uint64" {
				wide = true
			}
			name := t.lit
			if i > 1 && toks[i-1].kind == token.PERIOD {
				used["."+t.lit] = true
				name = toks[i-2].lit + "." + t.lit
				used[name] = true
			}
			if k := consts[name]; k != nil && !seen[k] {
				seen[k] = true
				look(k.toks, k.first, k.last)
			}
		}
	}
	for _, d := range decls {
		look(d.toks, d.First, d.Last)
		methods(d)
	}
	var out []*Decl
	for more := true; more; {
		more = false
		lib = slices.DeleteFunc(lib, func(d *Decl) bool {
			need := used[d.Name]
			if d.Method {
				i := strings.LastIndex(d.Name, ".")
				need = used[d.Name[i:]] && (used[d.Name[:i]] || mine[d.Name[:i]])
			}
			if need {
				out = append(out, d)
				look(d.toks, d.First, d.Last)
				methods(d)
				used[d.Name] = true
				more = true
			}
			return need
		})
	}
	all := append(out, decls...)
	ck.throughPointers(all)
	ck.growing(all)
	ck.replacing(all)
	ck.ending(all)
	return ck, usedFirst(all, consts)
}

// onlyWide is added to what comes out, if int64 or uint64 is used. The checker took an int
// to have 64 bits, and this doesn't compile if it hasn't.
const onlyWide = "\nconst _ = ^uint(0)>>63 - 1 // gocube: this package is only checked for machines where an int has 64 bits\n"
