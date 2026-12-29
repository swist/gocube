package main

// templates.go: generic types that are only trusted.
//
//	trusted type workqueue.TypedInterface[T comparable] interface { Get() (item T, shutdown bool); ... }
//	trusted func (b *builder.WebhookBuilder[T]) Complete() error
//
// Nothing is checked about these as they are. The first time that somebody writes
// workqueue.TypedInterface[string], the text is read again with string in the place of T, and
// what comes out is an ordinary type with ordinary methods.

import (
	"go/token"
	"slices"
	"strings"
)

// template is a generic type, and its methods.
type template struct {
	typ     *Decl
	methods []*Decl
}

// instanceNames turns workqueue.TypedInterface[*api.Site] into a name that the parser takes for
// one word, and back. All of these are letters for Go.
var (
	toInstance   = strings.NewReplacer("[", "ᐸ", "]", "ᐳ", ".", "ᐧ", "*", "ᕽ", ",", "ᐟ", " ", "ᐨ", "{", "ᑕ", "}", "ᑐ", "(", "ᐸᐨ", ")", "ᐨᐳ", "<-", "ᐊ")
	fromInstance = strings.NewReplacer("ᐸᐨ", "(", "ᐨᐳ", ")", "ᐸ", "[", "ᐳ", "]", "ᐧ", ".", "ᕽ", "*", "ᐟ", ",", "ᐨ", " ", "ᑕ", "{", "ᑐ", "}", "ᐊ", "<-")
)

// isTemplate reports whether the parser is at the parameters of a generic type.
func (p *parser) isTemplate(i int) bool {
	return p.toks[i].kind == token.LBRACK && p.toks[i+1].kind == token.IDENT && p.toks[i+2].kind != token.RBRACK
}

// templates takes the generic trusted types out of the declarations.
func (ck *Checker) templates(decls []*Decl) []*Decl {
	ck.Templates = map[string]*template{}
	for _, d := range decls {
		if d.Template {
			ck.Templates[d.Name] = &template{typ: d}
		}
	}
	for _, d := range decls {
		if !d.Method && d.Sort == "func" && len(d.TParams) > 0 && ck.mentionsTemplate(d) {
			ck.Templates[d.Name] = &template{typ: d}
			d.Template = true
		}
		if d.Method {
			if t := ck.Templates[strings.TrimSuffix(d.Name, "."+shortName(d.Name))]; t != nil {
				t.methods = append(t.methods, d)
				d.Template = true
			}
		}
	}
	return decls
}

// mentionsTemplate reports whether a func has something to do with one of these types. Then it
// is one itself.
func (ck *Checker) mentionsTemplate(d *Decl) bool {
	for i := d.First + 2; i < d.Last; i++ {
		if d.toks[i].kind == token.IDENT && d.toks[i-1].kind == token.PERIOD {
			if t := ck.Templates[d.toks[i-2].lit+"."+d.toks[i].lit]; t != nil && t.typ.Sort != "func" {
				return true
			}
		}
	}
	return false
}

// funcInstance finds or makes the func that pkg.F[A](x) calls, or pkg.F(x).
func (c Ctx) funcInstance(e *Call) *Ident {
	if e.Bracket || len(c.Templates) == 0 {
		return nil
	}
	head := e.Fn
	var given []Expr
	if f, ok := head.(*Call); ok && f.Bracket {
		head, given = f.Fn, f.Args
	}
	sel, ok := head.(*Sel)
	if !ok {
		return nil
	}
	pkg, ok := sel.X.(*Ident)
	if !ok || c.lookup(pkg.Name) >= 0 {
		return nil
	}
	t := c.Templates[pkg.Name+"."+sel.Name]
	if t == nil || t.typ.Sort != "func" {
		return nil
	}
	args := make([]string, len(t.typ.TParams))
	if len(given) > len(args) {
		fail(e.Pos(), "%s needs %s in [ ]", t.typ.Name, plural(len(args), "type"))
	}
	text := func(at token.Pos, ty Value) string {
		s, ok := (Ctx{Checker: c.Checker}).typeText(ty)
		if !ok {
			fail(at, "%s only works with a type that is known here, and not with %s", t.typ.Name, c.show(ty))
		}
		return s
	}
	for i, a := range given {
		x, _ := c.typ(a)
		args[i] = text(a.Pos(), eval(c.Env, x))
	}
	for i, p := range t.typ.TParams {
		for j, q := range t.typ.Params {
			if args[i] != "" || j >= len(e.Args) {
				break
			}
			before, after, ok := strings.Cut(" "+toInstance.Replace(patternOf(q.Type, p.Name))+" ", "\x00")
			if !ok {
				continue
			}
			if ty := c.argType(e.Args[j]); ty != nil {
				s := " " + toInstance.Replace(text(e.Args[j].Pos(), ty)) + " "
				if s, ok1 := strings.CutPrefix(s, before); ok1 {
					if s, ok2 := strings.CutSuffix(s, after); ok2 {
						args[i] = fromInstance.Replace(s)
					}
				}
			}
		}
		if args[i] == "" {
			fail(e.Pos(), "can't work out the type arguments of %s here, so write them in [ ]", t.typ.Name)
		}
	}
	return &Ident{At: e.Pos(), Name: c.Checker.instantiate(t, args)}
}

// patternOf writes a type with a zero byte in the place of the type parameter.
func patternOf(e Expr, param string) string {
	switch e := e.(type) {
	case *Ident:
		if e.Name == param {
			return "\x00"
		}
		return e.Name
	case *Sel:
		return patternOf(e.X, param) + "." + e.Name
	case *Deref:
		return "*" + patternOf(e.X, param)
	case *Slice:
		return "[]" + patternOf(e.Elem, param)
	case *Call:
		var args []string
		for _, a := range e.Args {
			args = append(args, patternOf(a, param))
		}
		return patternOf(e.Fn, param) + "[" + strings.Join(args, ", ") + "]"
	}
	return "?"
}

// argType is the type of an argument that may still have to run, or nil.
func (c Ctx) argType(e Expr) Value {
	c.Uses, c.Need = nil, nil
	if a, ok := e.(*AddressOf); ok {
		if ty := c.argType(a.X); ty != nil {
			return prim("*", ty)
		}
		return nil
	}
	if g, _, args := c.callee(e); g != nil {
		ty := g.Type
		for range args {
			p, ok := ty.(VPi)
			if !ok {
				return nil
			}
			ty = p.Cod(VLit{true}) // a type never depends on an argument here
		}
		if of := results(ty); len(of) == 1 {
			return of[0]
		}
		return nil
	}
	_, ty := c.peek(e)
	return ty
}

// instance finds or makes the type that pkg.T[A] stands for.
func (c Ctx) instance(e *Call) *Ident {
	f, ok := e.Fn.(*Sel)
	if !ok || !e.Bracket || len(c.Templates) == 0 {
		return nil
	}
	pkg, ok := f.X.(*Ident)
	if !ok || c.lookup(pkg.Name) >= 0 {
		return nil
	}
	t := c.Templates[pkg.Name+"."+f.Name]
	if t == nil || t.typ.Sort == "func" {
		return nil
	}
	if len(e.Args) != len(t.typ.TParams) {
		fail(e.Pos(), "%s needs %s in [ ]", t.typ.Name, plural(len(t.typ.TParams), "type"))
	}
	var args []string
	for _, a := range e.Args {
		x, _ := c.typ(a)
		s, ok := (Ctx{Checker: c.Checker}).typeText(eval(c.Env, x))
		if !ok {
			fail(a.Pos(), "%s only works with a type that is known here", t.typ.Name)
		}
		args = append(args, s)
	}
	return &Ident{At: e.Pos(), Name: c.Checker.instantiate(t, args)}
}

func (ck *Checker) instantiate(t *template, args []string) string {
	pkg, own, _ := strings.Cut(t.typ.Name, ".")
	as := own + toInstance.Replace("["+strings.Join(args, ", ")+"]")
	name := pkg + "." + as
	if ck.Globals[name] != nil {
		return name
	}
	var text strings.Builder
	text.WriteString("package p\n")
	for _, d := range slices.Concat([]*Decl{t.typ}, t.methods) {
		if d.Iface == nil && t.typ.Iface != nil {
			continue // it's in there
		}
		text.WriteString("trusted ")
		names := map[string]string{}
		for i, p := range d.TParams {
			names[p.Name] = args[i]
		}
		for i := d.First; i < max(d.Last, d.Stop); i++ {
			k := d.toks[i]
			after := token.ILLEGAL
			if i > 0 {
				after = d.toks[i-1].kind
			}
			switch {
			case k.kind == token.IDENT && k.lit == own && after == token.PERIOD && d.toks[i-2].lit == pkg && d.toks[i+1].kind == token.LBRACK:
				text.WriteString(as + " ")
				i++
				for depth := 1; depth > 0; {
					i++
					if d.toks[i].kind == token.LBRACK {
						depth++
					} else if d.toks[i].kind == token.RBRACK {
						depth--
					}
				}
			case k.kind == token.IDENT && names[k.lit] != "" && after != token.PERIOD:
				text.WriteString(names[k.lit] + " ")
			case k.kind == token.SEMICOLON:
				text.WriteString("\n")
			case k.lit != "":
				text.WriteString(k.lit + " ")
			case k.kind == token.PERIOD:
				text.WriteString(".")
			default:
				text.WriteString(k.kind.String() + " ")
			}
		}
		text.WriteString("\n")
	}
	src := []byte(text.String())
	f := ck.Files.AddFile(t.typ.Name, -1, len(src))
	f.SetLinesForContent(src)
	decls, _ := parseWith(f, src, map[string]*Con{}, nil)
	for _, d := range decls {
		d.Std = true
	}
	ck.PointerMethods = pointerMethods(ck.PointerMethods, decls)
	ck.throughPointers(decls)
	ck.ending(decls)
	for _, d := range decls {
		ck.decl(d)
	}
	return name
}
