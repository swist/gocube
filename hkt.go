package main

// hkt.go: type parameters that Go doesn't have, and how they are erased.
//
// In [ ], a pure func may take these kinds of parameters:
//
//	A any                                  a type, as in Go
//	F[_] any                               something generic, such as Option
//	Map func[A, B any](func(A) B, F[A]) F[B]    a generic function
//	M Functor[F]                           operations with their laws, see bundle.go
//	MapId func[A any](x F[A]) Path(...)    a proof, which I call a law
//
// Go can't express any but the first. So a func that has them isn't itself output.
// Instead each use, such as Twice[Option, MapOption, int], gets a copy with
// those arguments filled in: Twice_Option_MapOption[int]. Laws leave no trace.

import (
	"cmp"
	"fmt"
	"go/token"
	"path/filepath"
	"sort"
	"strings"
)

type kind int

const (
	kindType   kind = iota
	kindStatic      // filled in by specialising
	kindLaw         // a proof: checked, then dropped
)

// typeParam checks the type of a parameter in [ ].
func (c Ctx) typeParam(p Param) (Term, kind) {
	c.Pure = false // these don't exist when the program runs
	t, _ := c.domain(p.Type)
	ty := eval(c.Env, t)
	if u, ok := ty.(VUniv); ok && u.Level == 0 {
		return t, kindType
	}
	// What does it give, once it has all its arguments?
	for l := c.level(); ; l++ {
		switch v := ty.(type) {
		case VPi:
			ty = v.Cod(VVar{l, v.Name})
			continue
		case VPath:
			return t, kindLaw
		}
		return t, kindStatic
	}
}

// settle makes a type static if a later static parameter depends on it. In
// Fold[A any, M Monoid[A]] a copy for the ints works for no other A.
func (c Ctx) settle(doms []Term, kinds []kind) {
	for j := len(kinds) - 1; j > 0; j-- {
		if kinds[j] != kindStatic {
			continue
		}
		env := append(Env(nil), c.Env[:j]...)
		before := eval(env, doms[j])
		for i := range j {
			env[i] = unknownDim() // something else: does the type notice?
			if kinds[i] == kindType && !equal(j, before, eval(env, doms[j])) {
				kinds[i], c.Locals[i].Kind = kindStatic, kindStatic
			}
			env[i] = c.Env[i]
		}
	}
}

// alias checks `pure type Reader[E, A any] = func(E) A`.
func (ck *Checker) alias(d *Decl) {
	c := ck.newCtx(d)
	g := &Global{Arity: len(d.TParams), Decl: d}
	doms := make([]Term, len(d.TParams))
	for i, p := range d.TParams {
		var k kind
		doms[i], k = c.typeParam(p)
		g.Kinds = append(g.Kinds, k)
		c = c.bind(p.Name, eval(c.Env, doms[i]))
		c.Locals[i].Kind = k
	}
	c.settle(doms, g.Kinds)
	val, l := c.typ(d.Result)
	if l > 0 {
		fail(d.Result.Pos(), "this isn't an ordinary type")
	}
	typ := Term(TUniv{Level: 0})
	for i := len(doms) - 1; i >= 0; i-- {
		typ = TPi{d.TParams[i].Name, doms[i], typ}
		val = TLam{d.TParams[i].Name, val}
	}
	g.Type, g.Val = eval(nil, typ), eval(nil, val)
	if d.New && len(doms) == 0 {
		g.Val = withName(g.Val, d.Name)
	}
	ck.Globals[d.Name] = g
}

// withName gives a type a name of its own, if it's one that can have one.
func withName(ty Value, name string) Value {
	if p, ok := ty.(VPrim); ok && !isPointer(p) {
		p.Name = name
		return p
	}
	return ty
}

// template reports whether g only exists as specialised copies.
func (g *Global) template() bool {
	if g == nil || g.Proof || g.Decl == nil {
		return false
	}
	if g.Decl.Kind == "bundle" || g.Decl.Kind == "value" {
		return true
	}
	for _, k := range g.Kinds {
		if k != kindType {
			return true
		}
	}
	return false
}

// ---- Output

type emitter struct {
	*parser
	name    string
	ck      *Checker
	globals map[string]*Global
	spans   []span
	done    map[string]string // the copies: name to what it is a copy of
	copies  map[string]string // the Go for them, by the file that needs it
	site    string            // the file that is being written
}

// ref is a name with type arguments: Reader[int] is {Reader, [int]}.
//
// A type parameter that Go keeps, such as A, is written as mark+A+mark until the
// very end. A copy for Reader[A] has to take that A as a parameter of its own.
type ref struct {
	name string
	args []string

	// For a value of a bundle: where to find its fields. Its name is only good
	// for naming copies.
	value *Decl
	fill  map[string]ref
}

const mark = "\x00"

func (r ref) String() string {
	if len(r.args) == 0 {
		return r.name
	}
	return r.name + "[" + strings.Join(r.args, ", ") + "]"
}

// emit writes the Go for a whole file. Lines stay where they were. The copies
// go at the end of the file that first needs them, each saying which line it came from.
func (p *parser) emit(name string, decls []*Decl, ck *Checker) []byte {
	globals := ck.Globals
	e := &emitter{parser: p, name: name, ck: ck, globals: globals, spans: p.erase, done: map[string]string{}, copies: map[string]string{}}
	sort.SliceStable(e.spans, func(i, j int) bool { return e.spans[i].from < e.spans[j].from })
	var out strings.Builder
	out.Write(p.src[:e.off(0)]) // comments above the package clause
	at := 0                     // token
	for _, d := range decls {
		if d.Std || strings.HasPrefix(d.Name, "struct{") {
			continue // it's inside something else
		}
		if d.Kind != "data" && globals[d.Name].template() {
			from, to := e.off(d.First), e.off(d.Last)
			out.WriteString(e.text(at, d.First, nil))
			out.WriteString(blank(string(p.src[from:to])))
			at = d.Last
		} else if d.Kind == "pure" || d.Kind == "checked" || d.Kind == "type" || d.Kind == "struct" {
			out.WriteString(e.text(at, d.First, nil))
			fill := map[string]ref{}
			for _, tp := range d.TParams {
				fill[tp.Name] = ref{name: mark + tp.Name + mark}
			}
			for i := d.First; i < d.Last-1; i++ {
				if con := p.toks[i+1]; p.toks[i].kind == token.CASE && p.cons[con.lit] != nil && strings.Contains(con.lit, ".") {
					fail(con.pos, "%s is from another package, and for now only that one can take such a value apart in Go that runs. In a proof this works", con.lit)
				}
			}
			e.site = e.fileOf(d.First)
			out.WriteString(e.text(d.First, d.Last, fill))
			at = d.Last
		}
	}
	out.WriteString(e.text(at, len(p.toks)-1, nil))
	pieces := splitFiles(out.String())
	for i := range pieces {
		pieces[i].text += e.copies[cmp.Or(pieces[i].name, filepath.Base(name))]
	}
	return []byte(strings.ReplaceAll(string(joinFiles(pieces)), mark, ""))
}

// fileOf gives the name of the file that token i came from.
func (e *emitter) fileOf(i int) string {
	return filepath.Base(e.file.Position(e.toks[i].pos).Filename)
}

func (e *emitter) off(i int) int { return e.file.Offset(e.toks[i].pos) }

func (e *emitter) end(i int) int { // just after token i
	t := e.toks[i]
	if t.kind == token.SEMICOLON && t.lit == "\n" {
		return e.off(i)
	}
	if t.lit != "" {
		return e.off(i) + len(t.lit)
	}
	return e.off(i) + len(t.kind.String())
}

func blank(s string) string {
	return strings.Map(func(r rune) rune {
		if r == '\n' {
			return r
		}
		return ' '
	}, s)
}

// text gives the Go for tokens i up to j. It applies the erasures, fills in the
// static parameters, and points uses of a template at the right copy. Outside
// the checked declarations, fill is nil.
func (e *emitter) text(i, j int, fill map[string]ref) string {
	var out strings.Builder
	at, stop := e.off(i), e.off(j)
	next := sort.Search(len(e.spans), func(k int) bool { return e.spans[k].from >= at })
	erase := func(upTo int) {
		for next < len(e.spans) && e.spans[next].from < stop && e.spans[next].from <= upTo {
			s := e.spans[next]
			next++
			if s.from < at {
				continue // inside something already erased
			}
			out.Write(e.src[at:s.from])
			out.WriteString(s.put)
			out.WriteString(blank(string(e.src[s.from:s.to])))
			at = s.to
		}
	}
	for k := i; k < j; k++ {
		if erase(e.off(k)); e.off(k) < at {
			continue
		}
		if !e.special(k, fill) {
			continue
		}
		if fill == nil {
			e.site = e.fileOf(k)
			e.checkUse(k)
		}
		r, after := e.use(k, fill)
		if r.value != nil || e.isBundle(r.name) {
			fail(e.toks[k].pos, "%s exists only at compile time, so it can only be used in [ ], or for one of its fields", e.toks[k].lit)
		}
		out.Write(e.src[at:e.off(k)])
		out.WriteString(r.String())
		at = e.end(after - 1)
		k = after - 1
	}
	erase(stop)
	if at < stop {
		out.Write(e.src[at:stop])
	}
	return out.String()
}

// special reports whether token k is a name that has to be replaced.
func (e *emitter) special(k int, fill map[string]ref) bool {
	t := e.toks[k]
	if t.kind != token.IDENT || k > 0 && e.toks[k-1].kind == token.PERIOD {
		return false
	}
	if before := e.toks[max(k-1, 0)].kind; e.toks[k+1].kind == token.COLON && (before == token.LBRACE || before == token.COMMA) {
		return false // a field's name in a struct literal
	}
	_, ok := fill[t.lit]
	return ok || e.globals[t.lit].template()
}

func (e *emitter) isBundle(name string) bool { return e.ck.Bundles[name] != nil }

// brackets reads [x, y] at token k, if it's there. It returns the tokens of each
// argument, and the token after it.
func (e *emitter) brackets(k int) (args [][2]int, after int) {
	if e.toks[k].kind != token.LBRACK {
		return nil, k
	}
	depth, from := 0, k+1
	for after = k; ; after++ {
		t := e.toks[after].kind
		switch t {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
		case token.EOF:
			fail(e.toks[k].pos, "this [ is never closed")
		}
		if depth == 1 && t == token.COMMA || depth == 0 {
			if after > from {
				args = append(args, [2]int{from, after})
			}
			from = after + 1
		}
		if depth == 0 {
			return args, after + 1
		}
	}
}

// use reads a name at token k, with its [ ] and its fields if there are any. It
// returns what to write, and the token after it.
func (e *emitter) use(k int, fill map[string]ref) (ref, int) {
	args, after := e.brackets(k + 1)
	r := e.instance(k, args, fill)
	for r.value != nil && e.toks[after].kind == token.PERIOD {
		name := e.toks[after+1]
		var f *Field
		for i := range r.value.Fields {
			if r.value.Fields[i].Name == name.lit {
				f = &r.value.Fields[i]
			}
		}
		if f == nil || f.Proof {
			fail(name.pos, "%s has no field %s that a program can use", r.value.Name, name.lit)
		}
		args, after = e.brackets(after + 2)
		inside := r.fill
		if r = (ref{}); e.toks[f.From].kind == token.IDENT {
			if whole, end := e.use(f.From, inside); end == f.To {
				r = whole
			}
		}
		if r.name == "" {
			r.name = "(" + e.text(f.From, f.To, inside) + ")"
		}
		r.args = append([]string(nil), r.args...)
		for _, a := range args {
			r.args = append(r.args, e.text(a[0], a[1], fill))
		}
	}
	return r, after
}

// instance gives the name at token k its arguments. For a template, it makes
// sure that the copy for them exists.
func (e *emitter) instance(k int, args [][2]int, fill map[string]ref) ref {
	id := e.toks[k]
	r, ok := fill[id.lit]
	g := e.globals[id.lit]
	if ok || !g.template() || e.isBundle(id.lit) {
		if !ok {
			r = ref{name: id.lit}
		}
		r.args = append([]string(nil), r.args...)
		for _, a := range args {
			r.args = append(r.args, e.text(a[0], a[1], fill))
		}
		return r
	}
	if len(args) > len(g.Kinds) {
		fail(id.pos, "%s takes %d arguments in [ ], not %d", id.lit, len(g.Kinds), len(args))
	}
	value := g.Decl.Kind == "value"
	name := id.lit
	var plain []string
	inside := map[string]ref{}
	for i, kd := range g.Kinds {
		p := g.Decl.TParams[i].Name
		if i >= len(args) {
			if kd != kindType || value {
				fail(id.pos, "%s must be given its type argument %s, because Go can't infer it", id.lit, p)
			}
			continue
		}
		a := args[i]
		switch {
		case kd == kindType && value:
			inside[p] = ref{name: e.text(a[0], a[1], fill)}
			name += "_" + mangle(inside[p])
		case kd == kindType:
			plain = append(plain, e.text(a[0], a[1], fill))
		case kd == kindStatic:
			if id, ok := g.Decl.TParams[i].Type.(*Ident); ok && id.Name == "any" {
				inside[p] = ref{name: e.text(a[0], a[1], fill)}
			} else {
				inside[p] = e.static(a[0], a[1], fill)
			}
			if !e.implied(g, i) {
				name += "_" + mangle(inside[p])
			}
		}
	}
	if value {
		return ref{name: name, value: g.Decl, fill: inside}
	}
	// Type parameters of the place we are in become T1_, T2_ and so on in the
	// copy, where they are parameters again.
	free := &renamer{to: map[string]string{}}
	for i, tp := range g.Decl.TParams {
		if g.Kinds[i] == kindStatic {
			inside[tp.Name] = free.ref(inside[tp.Name])
		}
	}
	name = free.text(name)
	e.copy(&name, g, inside, free.from, id.pos)
	return ref{name: name, args: append(append([]string(nil), free.from...), plain...)}
}

// implied reports whether a later parameter settles parameter i, as M Functor[F]
// does for F. Then the name of a copy can do without it.
func (e *emitter) implied(g *Global, i int) bool {
	for j := i + 1; j < len(g.Kinds); j++ {
		call, ok := g.Decl.TParams[j].Type.(*Call)
		if !ok || g.Kinds[j] != kindStatic {
			continue
		}
		if id, ok := call.Fn.(*Ident); !ok || !e.isBundle(id.Name) {
			continue
		}
		for _, a := range call.Args {
			if id, ok := a.(*Ident); ok && id.Name == g.Decl.TParams[i].Name {
				return true
			}
		}
	}
	return false
}

// renamer replaces marked names by T1_, T2_, ... in the order it finds them.
type renamer struct {
	from []string // marked
	to   map[string]string
}

func (r *renamer) text(s string) string {
	parts := strings.Split(s, mark) // every second part was marked
	for i := 1; i < len(parts); i += 2 {
		if r.to[parts[i]] == "" {
			r.from = append(r.from, mark+parts[i]+mark)
			r.to[parts[i]] = fmt.Sprintf("T%d_", len(r.from))
		}
		parts[i] = r.to[parts[i]]
	}
	return strings.Join(parts, mark)
}

func (r *renamer) ref(x ref) ref {
	x.name = r.text(x.name)
	x.args = append([]string(nil), x.args...)
	for i := range x.args {
		x.args[i] = r.text(x.args[i])
	}
	if x.value != nil {
		fill := map[string]ref{}
		for _, p := range x.value.TParams { // in order, so that the names are stable
			fill[p.Name] = r.ref(x.fill[p.Name])
		}
		x.fill = fill
	}
	return x
}

// static reads an argument that gets filled in. It must be a name, because the
// copy is named after it.
func (e *emitter) static(from, to int, fill map[string]ref) ref {
	if e.toks[from].kind == token.IDENT {
		if r, after := e.use(from, fill); after == to {
			return r
		}
	}
	fail(e.toks[from].pos, "give this a name first, with pure type or pure func, so that the copy for it can have a name")
	return ref{}
}

// checkUse checks a use of a template in the part of the file that is plain Go.
// Go will check the rest, but it can't see the laws.
func (e *emitter) checkUse(k int) {
	ranges, after := e.brackets(k + 1)
	c := e.ck.newCtx(&Decl{})
	bound := map[string]bool{}
	for i := k + 2; i < after; i++ {
		// Types that the checker doesn't know are types it knows nothing about.
		t := e.toks[i]
		if t.kind == token.IDENT && e.globals[t.lit] == nil && !builtin[t.lit] && !bound[t.lit] && e.toks[i-1].kind != token.PERIOD {
			bound[t.lit] = true
			c = c.bind(t.lit, VUniv{Level: 0})
		}
	}
	g := e.globals[e.toks[k].lit]
	ty := g.Type
	for i, r := range ranges {
		pi, ok := ty.(VPi)
		if !ok || i >= len(g.Kinds) {
			fail(e.toks[k].pos, "%s takes %d arguments in [ ], not %d", e.toks[k].lit, len(g.Kinds), len(ranges))
		}
		if g.Kinds[i] == kindType && r[1] > r[0]+1 && e.toks[r[0]+1].kind == token.PERIOD {
			// time.Duration, or another type from elsewhere.
			c = c.bind("_", VUniv{Level: 0})
			ty = pi.Cod(c.Env[c.level()-1])
			continue
		}
		p := &parser{file: e.file, src: e.src, toks: e.toks, i: r[0], cons: e.cons}
		x := p.expr()
		if p.i != r[1] {
			fail(e.toks[p.i].pos, "can't read this as an argument in [ ]")
		}
		in := c
		in.Pure = g.Kinds[i] != kindLaw
		ty = pi.Cod(eval(c.Env, in.check(x, pi.Dom)))
	}
}

func mangle(r ref) string {
	return strings.Trim(strings.Map(func(c rune) rune {
		if c == '_' || c == 0 || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c > 127 {
			return c
		}
		return '_'
	}, strings.ReplaceAll(r.String(), " ", "")), "_")
}

// copy writes the copy of g for these arguments, if it isn't there yet. The names
// of two different ones can look the same, so it may have to change the name.
func (e *emitter) copy(name *string, g *Global, fill map[string]ref, free []string, at token.Pos) {
	d := g.Decl
	if d.Std {
		fail(at, "%s is generic over something that is generic itself, so Go needs a copy of it, and for now that only works in its own package. In a proof it can be used", d.Name)
	}
	*name = strings.ReplaceAll(*name, mark, "")
	key := d.Name
	for i, tp := range d.TParams {
		if g.Kinds[i] == kindStatic {
			key += "|" + fill[tp.Name].key()
		}
	}
	if strings.Contains(key, ".") {
		key += "|" + e.site // time.Duration can mean something else in another file
	}
	for base, n := *name, 2; ; n++ {
		other, used := e.done[*name]
		if used && other == key {
			return
		}
		if !used && !e.taken(*name) {
			break
		}
		*name = fmt.Sprintf("%s_%d", base, n)
	}
	e.done[*name] = key
	if len(e.done) > 1000 {
		fail(at, "this needs more than 1000 copies, probably because each one needs a bigger one")
	}
	var plain []string
	for i := range free {
		plain = append(plain, fmt.Sprintf("T%d_", i+1))
	}
	inside := map[string]ref{}
	for _, p := range plain {
		inside[p] = ref{name: mark + p + mark}
	}
	for i, k := range g.Kinds {
		p := d.TParams[i].Name
		switch k {
		case kindType:
			plain = append(plain, p)
			inside[p] = ref{name: mark + p + mark}
		case kindStatic:
			inside[p] = fill[p]
		}
	}
	head := "func "
	if d.Kind == "type" {
		head = "type "
	}
	head += *name
	if len(plain) > 0 {
		head += "[" + strings.Join(plain, ", ") + " any]"
	}
	if d.Kind == "type" {
		head += " "
	}
	body := e.text(d.Close, d.Last, inside)
	line := e.file.Position(e.toks[d.Close].pos).Line
	e.copies[e.site] += fmt.Sprintf("\n//line %s:%d\n%s%s\n", e.fileOf(d.Close), line, head, body)
}

func (r ref) key() string {
	s := r.String()
	if r.value != nil {
		for _, p := range r.value.TParams {
			s += "{" + r.fill[p.Name].key() + "}"
		}
	}
	return s
}

// taken reports whether the package already uses a name for something.
func (e *emitter) taken(name string) bool {
	if e.ck.Taken[name] {
		return true
	}
	for _, t := range e.toks {
		if t.kind == token.IDENT && t.lit == name {
			return true
		}
	}
	return false
}
