package main

// convert.go: Transport in code that is kept.
//
// In a proof, Transport(line, 0, 1, x) is computed by the checker and then erased. In a
// pure func, Go has to do the work. So the line of types is taken apart here, and each
// part says what Go has to do:
//
//	the same type everywhere           nothing
//	PathFromConversion(A, B, F, G...)  F(x), or G(x) the other way round
//	Join, Reverse                      one after the other, or the other way round
//	[]T                                a loop
//	func(A) B                          a func that converts what goes in and what comes out
//	Pair[A, B], a struct               each field
//
// The proofs in the path are only needed to know that this is right, so they leave no trace.
//
// None of this has to be trusted to pick the right functions. Each step here also gives what
// it means, and that has to be equal to what the theory says Transport is. What is trusted is
// that the text and the meaning of one step belong together.

import (
	"fmt"
	"go/token"
	"strings"
)

// convNames are the names in Go of the two funcs of a PathFromConversion. They have no
// meaning for the theory. A name is empty if Go has no such func, and then why says so.
type convNames struct {
	there, back       string
	whyThere, whyBack string
}

// goName gives the name that an argument of PathFromConversion has in Go.
func (c Ctx) goName(e Expr) (name, why string) {
	id, ok := e.(*Ident)
	if !ok || c.lookup(id.Name) >= 0 {
		return "", "a func that has no name of its own"
	}
	switch g := c.Globals[id.Name]; {
	case g == nil || g.Decl == nil:
		return "", id.Name
	case g.Proof:
		return "", id.Name + ", which is a proof"
	case g.Decl.Kind != "pure" || g.template() || len(g.Kinds) > 0:
		return "", id.Name + ", which isn't a plain pure func"
	}
	return id.Name, ""
}

// goStep is a conversion: the Go for it, and what it means. nil does nothing.
type goStep struct {
	text func(x string) string
	mean func(x Value) Value
	many bool // text uses x more than once, or inside a func
}

func (s *goStep) then(next *goStep) *goStep {
	if s == nil {
		return next
	}
	if next == nil {
		return s
	}
	return &goStep{
		func(x string) string { return next.text(s.text(x)) },
		func(x Value) Value { return next.mean(s.mean(x)) },
		s.many || next.many,
	}
}

type converter struct {
	c    Ctx
	at   token.Pos
	used map[string]bool
}

// name gives a name that nothing here has yet.
func (k *converter) name(like string) string {
	name := like
	for n := 2; k.used[name] || k.c.lookup(name) >= 0 || k.c.Globals[name] != nil || k.c.Taken[name]; n++ {
		name = fmt.Sprintf("%s%d", like, n)
	}
	k.used[name] = true
	return name
}

// once gives a step that uses x several times a name for x.
func (k *converter) once(from, to Value, s *goStep) *goStep {
	text := func(x string) string {
		if token.IsIdentifier(x) {
			return s.text(x)
		}
		v := k.name("x")
		return "func(" + v + " " + k.goType(from) + ") " + k.goType(to) + " { return " + s.text(v) + " }(" + x + ")"
	}
	return &goStep{text, s.mean, true}
}

// convert works out how to get from the type at from to the type at to.
func (k *converter) convert(line, from, to Value) *goStep {
	if sameDim(from, to) {
		return nil
	}
	z := unknownDim()
	whole := apply(line, z)
	start, end := apply(line, from), apply(line, to)
	up := to.(VEnd).One
	if !k.uses(whole, z) && k.solid(whole) {
		return nil
	}
	part := func(f func(Value) Value) Value { return along(func(i Value) Value { return f(apply(line, i)) }) }

	switch t := whole.(type) {
	case VConv:
		if !sameDim(t.Dim, z) {
			break
		}
		if k.uses(t.A, z) || k.uses(t.B, z) || k.uses(t.There, z) || k.uses(t.Back, z) {
			break
		}
		name, why, f := "", "", t.There
		if t.Names != nil {
			name, why = t.Names.there, t.Names.whyThere
		}
		if !up {
			f = t.Back
			if t.Names != nil {
				name, why = t.Names.back, t.Names.whyBack
			}
		}
		if name == "" {
			fail(k.at, "Go can't do this, because the path was made with %s. Give PathFromConversion the name of a pure func", why)
		}
		if k.c.lookup(name) >= 0 {
			fail(k.at, "Go would have to call %s here, but that name means something else in this func", name)
		}
		return &goStep{
			func(x string) string { return name + "(" + x + ")" },
			func(x Value) Value { return apply(f, x) },
			false,
		}

	case VComp:
		first, across, second, ok := joinedParts(z, t, up)
		if !ok {
			break
		}
		return k.convert(first, t.To, t.From).then(k.convert(across, from, to)).then(k.convert(second, t.From, t.To))

	case VPi:
		if _, ok := t.Dom.(VInterval); ok {
			break
		}
		x := unknownDim()
		if k.uses(t.Cod(x), x) {
			break
		}
		in := k.convert(part(func(v Value) Value { return v.(VPi).Dom }), to, from)
		out := k.convert(part(func(v Value) Value { return v.(VPi).Cod(x) }), from, to)
		if in == nil && out == nil {
			return nil
		}
		return k.once(start, end, &goStep{
			func(f string) string {
				a := k.name("a")
				res := f + "(" + in.write(a) + ")"
				return "func(" + a + " " + k.goType(end.(VPi).Dom) + ") " + k.goType(end.(VPi).Cod(x)) + " { return " + out.write(res) + " }"
			},
			func(f Value) Value {
				return VLam{t.Name, func(a Value) Value { return out.apply(apply(f, in.apply(a))) }}
			},
			true,
		})

	case VPrim:
		if t.Op != "[]" || t.Name != "" {
			break
		}
		each := k.convert(part(func(v Value) Value { return v.(VPrim).Args[0] }), from, to)
		if each == nil {
			return nil
		}
		for _, name := range []string{"Build", "len"} {
			if k.c.lookup(name) >= 0 {
				fail(k.at, "Go would have to call %s here, but that name means something else in this func", name)
			}
		}
		return k.once(start, end, &goStep{
			func(xs string) string {
				k.c.Checker.Build = k.c.Checker.Build || !k.c.Spec
				i := k.name("i")
				return "Build(len(" + xs + "), func(" + i + " int) " + k.goType(end.(VPrim).Args[0]) + " { return " + each.write(xs+"["+i+"]") + " })"
			},
			func(xs Value) Value {
				return prim("build", prim("len", xs), VLam{"i", func(i Value) Value { return each.apply(prim("at", xs, i)) }})
			},
			true,
		})

	case VData:
		if !movable(t.D) {
			break
		}
		fields := make([]*goStep, len(t.D.Names))
		for i, f := range t.D.Cons[0].Fields {
			fields[i] = k.convert(part(func(v Value) Value { return eval(v.(VData).Args, f) }), from, to)
		}
		return k.once(start, end, &goStep{
			func(x string) string {
				var out []string
				for i, n := range t.D.Names {
					out = append(out, n+": "+fields[i].write(x+"."+n))
				}
				return k.goType(end) + "{" + strings.Join(out, ", ") + "}"
			},
			func(x Value) Value {
				args := make([]Value, len(fields))
				for i, f := range fields {
					args[i] = f.apply(structField(t.D, start.(VData).Args, i, x))
				}
				return VCon{C: t.D.Cons[0], Args: args, Params: end.(VData).Args}
			},
			true,
		})
	}
	if s, ok := k.stuckOn(whole).(VVar); ok {
		if s.Level >= 0 && s.Level < len(k.c.Locals) {
			if _, ok := k.c.Locals[s.Level].Type.(VUniv); ok {
				fail(k.at, "this can't become Go yet, because %s can be any type, and then the checker can't tell that it stays the same", k.c.show(s))
			}
		}
		fail(k.at, "this can't become Go, because it isn't known which conversion %s is. A path is erased, so when the program runs there is nothing to call. Use the path that you mean right here", k.c.show(s))
	}
	fail(k.at, "this can't become Go yet: there is no conversion for the type %s, with i from %s to %s", k.c.bind("i", VInterval{}).show(replaceDim(whole, z, k.c.fresh("i"))), k.c.show(from), k.c.show(to))
	return nil
}

func (s *goStep) write(x string) string {
	if s == nil {
		return x
	}
	return s.text(x)
}

func (s *goStep) apply(x Value) Value {
	if s == nil {
		return x
	}
	return s.mean(x)
}

// uses reports whether v changes when x does.
func (k *converter) uses(v Value, x VVar) bool {
	return !equal(k.c.level(), v, replaceDim(v, x, unknownDim()))
}

// solid reports whether nothing happens to a value that moves along a line which is this type all
// the way. For an unknown type, the theory doesn't say so.
func (k *converter) solid(ty Value) bool {
	switch t := ty.(type) {
	case VPrim:
		return len(t.Args) == 0 || t.Op == "[]" && k.solid(t.Args[0])
	case VData:
		return len(t.Args) == 0 || movable(t.D) && !t.D.Paths && k.allSolid(t.Args)
	case VPi:
		if _, ok := t.Dom.(VInterval); ok {
			return false
		}
		return k.solid(t.Dom) && k.solid(t.Cod(unknownDim()))
	}
	return false
}

func (k *converter) allSolid(ts []Value) bool {
	for _, t := range ts {
		if !k.solid(t) {
			return false
		}
	}
	return true
}

// movable reports whether a struct can be taken apart and put together again: it has no
// condition that has to be proved again, and nobody can hold its mutex.
func movable(d *Data) bool {
	return d.Struct && !d.Partial && len(d.Requires) == 0 && len(d.Guards) == 0 && d.Mutex == ""
}

// stuckOn finds the variable that keeps v from being a known type.
func (k *converter) stuckOn(v Value) Value {
	for {
		switch x := v.(type) {
		case VApp:
			v = x.Fn
		case VIf:
			v = x.Cond
		case VElim:
			v = x.X
		default:
			return v
		}
	}
}

// goType writes a type as Go.
func (k *converter) goType(ty Value) string {
	switch t := ty.(type) {
	case VPi:
		return "func(" + k.goType(t.Dom) + ") " + k.goType(t.Cod(unknownDim()))
	case VData:
		if len(t.Args) == 0 {
			return t.D.Name
		}
		var args []string
		for _, a := range t.Args {
			args = append(args, k.goType(a))
		}
		return t.D.Name + "[" + strings.Join(args, ", ") + "]"
	case VPrim:
		if t.Name != "" {
			return t.Name
		}
		if t.Op == "[]" {
			return "[]" + k.goType(t.Args[0])
		}
		if len(t.Args) == 0 && goBasic[t.Op] {
			return t.Op
		}
	case VVar:
		if t.Level >= 0 && t.Level < len(k.c.Locals) {
			return k.c.Locals[t.Level].Name
		}
	}
	fail(k.at, "this can't become Go yet, because a func in it needs the type %s", k.c.show(ty))
	return ""
}

var goBasic = map[string]bool{"int": true, "bool": true, "string": true, "uint": true, "int8": true, "int16": true, "int32": true, "int64": true,
	"uint8": true, "uint16": true, "uint32": true, "uint64": true, "float32": true, "float64": true}

// transportKept checks Transport in code that is kept, and says what Go is to do instead.
func (c Ctx) transportKept(e *Call, id *Ident) (Term, Value) {
	if len(e.Args) != 4 {
		fail(id.At, "Transport needs four arguments: Transport(line of types, from, to, value)")
	}
	for _, l := range c.Locals {
		if l.Kind == kindStatic {
			fail(id.At, "Transport doesn't work yet in a func that gets a copy for each %s", l.Name)
		}
	}
	p := c
	p.Pure = false // the line is erased
	line := p.check(e.Args[0], VPi{"i", VInterval{}, func(Value) Value { return VUniv{Level: 0} }})
	from, to := p.check(e.Args[1], VInterval{}), p.check(e.Args[2], VInterval{})
	lv, fv, tv := eval(c.Env, line), eval(c.Env, from), eval(c.Env, to)
	for _, d := range []Value{fv, tv} {
		if _, ok := d.(VEnd); !ok {
			fail(id.At, "when the program runs, Transport has to go from 0 to 1 or from 1 to 0")
		}
	}
	x := c.check(e.Args[3], apply(lv, fv))
	ty := apply(lv, tv)

	k := &converter{c, id.At, map[string]bool{}}
	s := k.convert(lv, fv, tv)
	// Is this what the theory says?
	v := c.bind("x", apply(lv, fv))
	some := v.Env[c.level()]
	if got, want := s.apply(some), coe(lv, fv, tv, some); !equal(v.level(), got, want) {
		fail(id.At, "the Go for this would give something else than Transport does, so it isn't used\n    Go         %s\n    Transport  %s", v.show(got), v.show(want))
	}
	if !c.Spec {
		if c.Conversions == nil {
			c.Checker.Conversions = map[token.Pos]conversionText{}
		}
		c.Conversions[id.At] = conversionText{e, k.around(s, apply(lv, fv), ty)}
	}
	return TCoe{line, from, to, x}, ty
}

// conversionText is what Go gets in place of a Transport: what comes before and after its last
// argument, which stays as it is.
type conversionText struct {
	call *Call
	text [2]string
}

const hole = "\x01"

// around gives what to write before and after x.
func (k *converter) around(s *goStep, from, to Value) [2]string {
	if s == nil {
		return [2]string{"(", ")"}
	}
	if s.many { // x has to have a name, and in Go a func's argument gives it one
		v := k.name("x")
		return [2]string{"func(" + v + " " + k.goType(from) + ") " + k.goType(to) + " { return " + s.text(v) + " }(", ")"}
	}
	before, after, _ := strings.Cut(s.text(hole), hole)
	return [2]string{before, after}
}

// convertSpans puts the conversions into the output.
func (ck *Checker) convertSpans(p *parser) {
	for at, t := range ck.Conversions {
		from, end := p.file.Offset(at), p.file.Offset(t.call.End)
		x := t.call.Args[3]
		first := -1
		// The last argument begins after the third comma of the call.
		depth, commas := 0, 0
		last := -1
		for i, tk := range p.toks {
			o := p.file.Offset(tk.pos)
			if o < from || o > end {
				continue
			}
			switch tk.kind {
			case token.LPAREN, token.LBRACK, token.LBRACE:
				depth++
			case token.RPAREN, token.RBRACK, token.RBRACE:
				depth--
			case token.COMMA:
				if depth == 1 {
					if commas++; commas == 3 {
						first = p.file.Offset(p.toks[i+1].pos)
					} else if commas == 4 {
						last = o // a comma at the end
					}
				}
			}
		}
		if last < 0 {
			last = end
		}
		before, after := t.text[0], t.text[1]
		if name, ok := x.(*Ident); ok && strings.HasPrefix(before, "func(") {
			// x has a name already.
			head, body, _ := strings.Cut(before, " { return ")
			v, _, _ := strings.Cut(strings.TrimPrefix(head, "func("), " ")
			body = strings.TrimSuffix(body, " }(")
			p.erase = append(p.erase, span{from, end + 1, replaceIdent(body, v, name.Name)})
			continue
		}
		p.erase = append(p.erase, span{from, first, before}, span{last, end + 1, after})
	}
}

// replaceIdent puts another name in place of one that nothing else has.
func replaceIdent(s, name, by string) string {
	var out strings.Builder
	for i := 0; i < len(s); {
		j := i
		for j < len(s) && (s[j] == '_' || s[j] >= '0' && s[j] <= '9' || s[j] >= 'a' && s[j] <= 'z' || s[j] >= 'A' && s[j] <= 'Z' || s[j] >= 0x80) {
			j++
		}
		if j == i {
			out.WriteByte(s[i])
			i++
			continue
		}
		if word := s[i:j]; word == name {
			out.WriteString(by)
		} else {
			out.WriteString(word)
		}
		i = j
	}
	return out.String()
}
