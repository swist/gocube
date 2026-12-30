package main

// gotypes.go: types that are read from Go itself.
//
// If a file uses corev1.Pod, and neither the file nor std says what that is, the checker asks
// the go command for the compiled package. The types, constants and variables in there are
// facts, not beliefs, so nobody has to write them down. What a func does isn't in there. So
// funcs still need a contract, and the error for one without says what Go knows about it.
//
// It becomes the text that you would write yourself:
//
//	trusted type appsv1.DeploymentSpec struct { Replicas *int32; Paused bool }
//		requires Replicas == nil || frozen(Replicas)
//
// A field whose type the checker has no word for is left out.

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"go/constant"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
)

// compiled has the packages that were asked for from one directory.
type compiled struct {
	dir     string
	exports map[string]string // package path to the file with its types
	asked   map[string]bool
	dirs    map[string]string // package path to where its source is
	imp     types.Importer
}

var (
	compiledIn   = map[string]*compiled{}
	compiledLock sync.Mutex
)

// goPackage finds the types of a package as the Go code in dir would see it. It returns nil if
// it isn't there or doesn't compile.
func goPackage(dir, path string) *types.Package {
	compiledLock.Lock()
	defer compiledLock.Unlock()
	c := compiledIn[dir]
	if c == nil {
		c = &compiled{dir: dir, exports: map[string]string{}, asked: map[string]bool{}, dirs: map[string]string{}}
		c.imp = importer.ForCompiler(token.NewFileSet(), "gc", func(path string) (io.ReadCloser, error) {
			if c.exports[path] == "" {
				return nil, fmt.Errorf("no types for %s", path)
			}
			return os.Open(c.exports[path])
		})
		compiledIn[dir] = c
	}
	if c.exports[path] == "" {
		if c.asked[path] {
			return nil
		}
		c.asked[path] = true
		cmd := exec.Command("go", "list", "-e", "-export", "-deps", "-json=ImportPath,Export,Dir", "--", path)
		cmd.Dir = dir
		out, err := cmd.Output()
		if err != nil {
			return nil
		}
		for d := json.NewDecoder(bytes.NewReader(out)); ; {
			var p struct{ ImportPath, Export, Dir string }
			if d.Decode(&p) != nil {
				break
			}
			c.exports[p.ImportPath], c.dirs[p.ImportPath] = p.Export, p.Dir
		}
	}
	pkg, err := c.imp.Import(path)
	if err != nil {
		return nil
	}
	return pkg
}

// markedAbove reports whether the comments right above a type have one of these markers. They aren't in
// the compiled package, so this looks at the source.
func (ck *Checker) markedAbove(name string, markers ...string) bool {
	dir := ck.Dir
	if path, _ := ck.origin(name); path != "" {
		if goPackage(ck.Dir, path) == nil {
			return false
		}
		compiledLock.Lock()
		dir = compiledIn[ck.Dir].dirs[path]
		compiledLock.Unlock()
	}
	files, _ := os.ReadDir(cmp.Or(dir, "."))
	start := regexp.MustCompile(`^\s*(pure |checked )?(type )?` + regexp.QuoteMeta(shortName(name)) + ` struct\b`)
	for _, f := range files {
		if ext := filepath.Ext(f.Name()); ext != ".go" && ext != ".cube" || strings.HasSuffix(f.Name(), "_test.go") {
			continue
		}
		src, err := os.ReadFile(filepath.Join(dir, f.Name()))
		if err != nil || !bytes.Contains(src, []byte(shortName(name)+" struct")) {
			continue
		}
		lines := strings.Split(string(src), "\n")
		for i, l := range lines {
			if !start.MatchString(l) {
				continue
			}
			for i--; i >= 0; i-- {
				above := strings.TrimSpace(lines[i])
				if above != "" && !strings.HasPrefix(above, "//") {
					break
				}
				for _, m := range markers {
					if strings.HasPrefix(strings.TrimSpace(strings.TrimPrefix(above, "//")), "+") && strings.Contains(above, m) {
						return true
					}
				}
			}
		}
	}
	return false
}

// goText writes Go's types in the words of a .cube file.
type goText struct {
	name      func(path, name string) string // what a package is called
	mentioned map[string]bool                // the fields that matter
	missing   map[string][]string            // for each struct, the fields that were left out
}

// typ writes a type, or reports that it can't.
func (g goText) typ(t types.Type) (string, bool) {
	switch t := t.(type) {
	case *types.Basic:
		if t.Info()&types.IsUntyped != 0 || t.Kind() == types.UnsafePointer || t.Kind() == types.Uintptr {
			return "", false
		}
		return t.Name(), true
	case *types.Alias:
		if t.Obj().Pkg() == nil { // any
			return t.Obj().Name(), true
		}
		return g.named(t.Obj(), t.TypeArgs())
	case *types.Named:
		if t.Obj().Pkg() == nil {
			return t.Obj().Name(), true
		}
		return g.named(t.Obj(), t.TypeArgs())
	case *types.Pointer:
		s, ok := g.typ(t.Elem())
		return "*" + s, ok
	case *types.Slice:
		s, ok := g.typ(t.Elem())
		return "[]" + s, ok
	case *types.Array:
		s, ok := g.typ(t.Elem())
		return fmt.Sprintf("[%d]%s", t.Len(), s), ok
	case *types.Map:
		k, ok1 := g.typ(t.Key())
		v, ok2 := g.typ(t.Elem())
		return "map[" + k + "]" + v, ok1 && ok2 && isPlainKey(t.Key())
	case *types.Chan:
		s, ok := g.typ(t.Elem())
		return map[types.ChanDir]string{types.SendRecv: "chan ", types.SendOnly: "chan<- ", types.RecvOnly: "<-chan "}[t.Dir()] + s, ok
	case *types.Interface:
		if t.Empty() {
			return "any", true
		}
	case *types.TypeParam:
		return t.Obj().Name(), true
	case *types.Signature:
		s, ok := g.signature(t, false)
		return "func" + s, ok && !t.Variadic()
	case *types.Struct:
		return "struct{}", t.NumFields() == 0
	}
	return "", false
}

// isPlainKey reports whether the checker knows when two of these are equal.
func isPlainKey(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsFloat|types.IsComplex) == 0
	case *types.Struct:
		for i := range u.NumFields() {
			if !u.Field(i).Exported() || !isPlainKey(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (g goText) named(o *types.TypeName, args *types.TypeList) (string, bool) {
	s := g.name(o.Pkg().Path(), o.Pkg().Name()) + "." + o.Name()
	if !o.Exported() {
		return s, false
	}
	var list []string
	for i := range args.Len() {
		a, ok := g.typ(args.At(i))
		if !ok {
			return s, false
		}
		list = append(list, a)
	}
	if list != nil {
		s += "[" + strings.Join(list, ", ") + "]"
	}
	return s, true
}

// signature writes the parameters and results of a func. With names, it's how one would
// write a contract.
func (g goText) signature(f *types.Signature, names bool) (string, bool) {
	all := true
	list := func(vars *types.Tuple, variadic bool) string {
		var out []string
		for i := range vars.Len() {
			v := vars.At(i)
			t := v.Type()
			dots := ""
			if s, ok := t.(*types.Slice); ok && variadic && i == vars.Len()-1 {
				t, dots = s.Elem(), "..."
			}
			s, ok := g.typ(t)
			if !ok {
				s = types.TypeString(t, func(p *types.Package) string { return g.name(p.Path(), p.Name()) })
			}
			all = all && ok
			if name := v.Name(); names && name != "" {
				s = name + " " + dots + s
			} else {
				s = dots + s
			}
			out = append(out, s)
		}
		return strings.Join(out, ", ")
	}
	in, out := list(f.Params(), f.Variadic()), list(f.Results(), false)
	if f.Results().Len() > 1 || f.Results().Len() == 1 && names && f.Results().At(0).Name() != "" {
		out = "(" + out + ")"
	}
	if out != "" {
		out = " " + out
	}
	return "(" + in + ")" + out, all
}

// decl writes the declaration of name in pkg, or returns "" if there is none that is a fact.
func (g goText) decl(pkg *types.Package, name string) string {
	o := pkg.Scope().Lookup(name)
	if o == nil || !o.Exported() {
		return ""
	}
	full := g.name(pkg.Path(), pkg.Name()) + "." + name
	switch o := o.(type) {
	case *types.Const:
		v := o.Val().ExactString()
		if o.Val().Kind() == constant.Float {
			v = o.Val().String()
		}
		if b, ok := o.Type().(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
			return "trusted const " + full + " = " + v
		}
		t, ok := g.typ(o.Type())
		if !ok {
			return ""
		}
		return "trusted const " + full + " " + t + " = " + v
	case *types.Var:
		if t, ok := g.typ(o.Type()); ok {
			s := "trusted var " + full + " " + t
			if _, ok := o.Type().Underlying().(*types.Signature); ok { // believed
				s += " ensures " + full + " != nil"
			}
			return s
		}
	case *types.TypeName:
		if a, ok := o.Type().(*types.Alias); ok {
			if a.TypeParams().Len() > 0 {
				return ""
			}
			if t, ok := g.typ(a.Rhs()); ok {
				return "trusted type " + full + " = " + t
			}
			return ""
		}
		t, ok := o.Type().(*types.Named)
		if !ok {
			return ""
		}
		var params []string
		for i := range t.TypeParams().Len() {
			p := t.TypeParams().At(i)
			bound, ok := g.typ(p.Constraint())
			if p.Constraint().String() == "comparable" {
				bound, ok = "comparable", true
			}
			if !ok {
				return ""
			}
			params = append(params, p.Obj().Name()+" "+bound)
		}
		if params != nil {
			full += "[" + strings.Join(params, ", ") + "]"
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			return g.structDecl(full, u)
		case *types.Interface:
			return "trusted type " + full + " interface { ... }"
		default:
			if s, ok := g.typ(u); ok {
				return "trusted type " + full + " " + s
			}
			return "trusted type " + full
		}
	}
	return ""
}

// copies gives contracts for the methods that copy something from Kubernetes, which are all
// generated from the type.
func (g goText) copies(pkg *types.Package, name string) string {
	t, ok := pkg.Scope().Lookup(name).(*types.TypeName)
	if !ok || t.IsAlias() || !g.mentioned["DeepCopy"] && !g.mentioned["DeepCopyInto"] {
		return ""
	}
	if n, ok := t.Type().(*types.Named); !ok || n.TypeParams().Len() > 0 {
		return ""
	}
	ptr := types.NewPointer(t.Type())
	full := g.name(pkg.Path(), pkg.Name()) + "." + name
	has := func(method, sig string) bool {
		m, _, _ := types.LookupFieldOrMethod(ptr, false, nil, method)
		f, ok := m.(*types.Func)
		if !ok {
			return false
		}
		s, _ := g.signature(f.Signature(), false)
		return s == sig
	}
	if !has("DeepCopy", "() *"+full) || !has("DeepCopyInto", "(*"+full+")") {
		return ""
	}
	says := func(out string) string {
		return strings.Join(append([]string{"owns(" + out + ")"}, g.alike("(*"+out+")", "(*in)", t.Type(), 0)...), " && ")
	}
	return "trusted func (in *" + full + ") DeepCopy() *" + full + " requires reads(in) ensures " + says("result") + "\n" +
		"trusted func (in *" + full + ") DeepCopyInto(out *" + full + ") requires reads(in) && owns(out) ensures " + says("out") + "\n"
}

// alike says that a is a deep copy of b. That isn't a == b if there are pointers inside,
// because the copy has pointers of its own.
func (g goText) alike(a, b string, t types.Type, depth int) (all []string) {
	if _, ok := g.typ(t); !ok || depth > 6 {
		return nil
	}
	if !hasPointers(t, nil) {
		return []string{a + " == " + b}
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		all = append(all, fmt.Sprintf("(%s == nil) == (%s == nil)", a, b))
		for _, s := range g.alike("(*"+a+")", "(*"+b+")", u.Elem(), depth+1) {
			all = append(all, fmt.Sprintf("(%s == nil || %s)", b, s))
		}
	case *types.Slice:
		return []string{"len(" + a + ") == len(" + b + ")"}
	case *types.Struct:
		for i := range u.NumFields() {
			if f := u.Field(i); f.Exported() && (g.mentioned[f.Name()] || f.Embedded()) {
				all = append(all, g.alike(a+"."+f.Name(), b+"."+f.Name(), f.Type(), depth+1)...)
			}
		}
	}
	return all
}

// hasPointers reports whether two values of a type can be alike without being equal. For a
// struct that hides something it doesn't matter, because nobody can compare those.
func hasPointers(t types.Type, seen []types.Type) bool {
	if slices.Contains(seen, t) {
		return false
	}
	seen = append(seen, t)
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return false
	case *types.Slice:
		return hasPointers(u.Elem(), seen)
	case *types.Array:
		return hasPointers(u.Elem(), seen)
	case *types.Map:
		return hasPointers(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if f := u.Field(i); f.Exported() && hasPointers(f.Type(), seen) {
				return true
			}
		}
		return false
	}
	return true
}

func (g goText) structDecl(full string, u *types.Struct) string {
	var fields, needs []string
	small := isPlainKey(u) // then all of it matters, because it may be compared
	var missing []string
	defer func() { g.missing[full] = missing }()
	for i := range u.NumFields() {
		f := u.Field(i)
		if !f.Exported() || !f.Embedded() && !small && !g.mentioned[f.Name()] { // nobody can tell that it's missing, but see losesUnseen
			missing = append(missing, f.Name())
			continue
		}
		t, ok := g.typ(f.Type())
		if !ok {
			missing = append(missing, f.Name())
			continue
		}
		if _, pointer := types.Unalias(f.Type()).(*types.Pointer); pointer {
			if f.Embedded() {
				missing = append(missing, f.Name())
				continue
			}
			needs = append(needs, fmt.Sprintf("(%s == nil || frozen(%s))", f.Name(), f.Name()))
		}
		if !f.Embedded() {
			t = f.Name() + " " + t
		}
		fields = append(fields, t)
	}
	if fields == nil {
		return "trusted type " + full
	}
	s := "trusted type " + full + " struct { " + strings.Join(fields, "; ") + " }"
	if needs != nil {
		s += " requires " + strings.Join(needs, " && ")
	}
	return s
}

// hint says what Go knows about a func or a method that has no contract. name is F or T.M.
func (g goText) hint(pkg *types.Package, name string) string {
	first, method, isMethod := strings.Cut(name, ".")
	o := pkg.Scope().Lookup(first)
	if o == nil {
		return ""
	}
	full := g.name(pkg.Path(), pkg.Name()) + "." + first
	if !isMethod {
		f, ok := o.(*types.Func)
		if !ok {
			return ""
		}
		sig := f.Signature()
		var params []string
		for i := range sig.TypeParams().Len() {
			p := sig.TypeParams().At(i)
			params = append(params, p.Obj().Name()+" "+types.TypeString(p.Constraint(), types.RelativeTo(pkg)))
		}
		s, _ := g.signature(sig, true)
		if params != nil {
			full += "[" + strings.Join(params, ", ") + "]"
		}
		return "trusted func " + full + s
	}
	t := o.Type()
	if !types.IsInterface(t) {
		t = types.NewPointer(t)
	}
	m, _, _ := types.LookupFieldOrMethod(t, true, pkg, method)
	f, ok := m.(*types.Func)
	if !ok {
		return ""
	}
	recv := full
	if r := f.Signature().Recv(); r != nil {
		if _, pointer := r.Type().(*types.Pointer); pointer {
			recv = "*" + full
		}
	}
	s, _ := g.signature(f.Signature(), true)
	return "trusted func (x " + recv + ") " + method + s
}

// hint says what Go knows about pkg.name, or pkg.T.M.
func (ck *Checker) hint(pkg, name string) string {
	p := ck.goPkg(pkg)
	if p == nil {
		return ""
	}
	return goText{name: ck.called}.hint(p, name)
}

func (ck *Checker) goPkg(name string) *types.Package {
	if ck.Paths[name] == "" {
		return nil
	}
	return goPackage(ck.Dir, ck.Paths[name])
}

// called is the name that a package has in the file.
func (ck *Checker) called(path, own string) string {
	to := ""
	for name, p := range ck.Paths {
		if p == path && (to == "" || name < to) {
			to = name
		}
	}
	return cmp.Or(to, own)
}

// goType finds a type by how the checker writes it, such as *corev1.Pod.
func (ck *Checker) goType(text string) types.Type {
	name, isPtr := strings.CutPrefix(text, "*")
	pkg, own, ok := strings.Cut(name, ".")
	if !ok {
		return nil
	}
	p := ck.goPkg(pkg)
	if p == nil {
		return nil
	}
	o, ok := p.Scope().Lookup(own).(*types.TypeName)
	if !ok {
		return nil
	}
	if isPtr {
		return types.NewPointer(o.Type())
	}
	return o.Type()
}

// goHas reports whether Go knows that a type from another package has a method.
func (ck *Checker) goHas(text, method string) bool {
	t := ck.goType(text)
	if t == nil {
		return false
	}
	m, _, _ := types.LookupFieldOrMethod(t, false, nil, method)
	_, ok := m.(*types.Func)
	return ok
}

// fulfilsMore looks for the methods of an interface that nobody wrote down.
func (ck *Checker) fulfilsMore(at token.Pos, got Value, text, iface string) {
	i := ck.Ifaces[iface]
	if i == nil || !i.Open {
		return
	}
	t := ck.goType(iface)
	if t == nil {
		return
	}
	all, ok := t.Underlying().(*types.Interface)
	if !ok {
		return
	}
	for m := range all.Methods() {
		if !m.Exported() {
			if ck.goType(text) == nil {
				fail(at, "%s can't be used as %s, which has a method %s that only its own package can write", text, iface, m.Name())
			}
			continue
		}
		if _, g := ck.promoted(at, got, m.Name()); g == nil && !ck.goHas(text, m.Name()) {
			fail(at, "%s has no method %s, so it can't be used as %s", text, m.Name(), iface)
		}
	}
}

// dirOf is where the go command has to run for a file.
func dirOf(file *token.File) string {
	dir, err := filepath.Abs(filepath.Dir(file.Name()))
	if err != nil {
		return "."
	}
	return dir
}

// fromGo gives the declarations for names, such as corev1.Pod, that nobody has declared.
// paths says which package each name in front of the dot is.
func fromGo(files *token.FileSet, dir string, paths map[string]string, names []string, mentioned map[string]bool, called func(path, name string) string) ([]*Decl, *parser) {
	missing := map[string][]string{}
	slices.Sort(names)
	var text strings.Builder
	text.WriteString("package p\n")
	for _, n := range names {
		pkg, name, _ := strings.Cut(n, ".")
		if p := goPackage(dir, paths[pkg]); p != nil {
			g := goText{called, mentioned, missing}
			if s := g.decl(p, name); s != "" {
				text.WriteString(s + "\n" + g.copies(p, name))
			}
		}
	}
	src := []byte(text.String())
	f := files.AddFile("the types of Go", -1, len(src))
	f.SetLinesForContent(src)
	decls, p := parseWith(f, src, map[string]*Con{}, nil)
	for _, d := range decls {
		left, known := missing[d.Name]
		d.Std, d.Missing, d.Whole = true, left, known && len(left) == 0
	}
	return decls, p
}
