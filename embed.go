package main

// embed.go: embedded fields, as in
//
//	type Reconciler struct {
//		client.Client
//		Name string
//	}
//
// Such a field has the name of its type, and r.Get is short for r.Client.Get. The checker
// writes the long form into the syntax tree the first time that it sees the short one, and
// from then on nothing else has to know. What Go gets is the text as it was.

import (
	"go/token"
	"slices"
)

// embeds reports whether an embedded field starts here, and gives its name.
func (p *parser) embeds() string {
	i := p.i
	if p.toks[i].kind == token.MUL {
		i++
	}
	if p.toks[i].kind != token.IDENT {
		return ""
	}
	if p.toks[i+1].kind == token.PERIOD {
		i += 2
	}
	switch p.toks[i+1].kind {
	case token.SEMICOLON, token.RBRACE, token.STRING:
		return p.toks[i].lit
	}
	return ""
}

// promoted finds the embedded fields that lead from a value of type ty to a field or a method
// that it doesn't have itself. Go takes the one that is the least deep.
func (ck *Checker) promoted(at token.Pos, ty Value, name string) (path []string, g *Global) {
	type way struct {
		ty   Value
		path []string
	}
	level := []way{{ty, nil}}
	for depth := 0; len(level) > 0 && depth < 8; depth++ {
		var found []way
		var next []way
		for _, w := range level {
			ty := w.ty
			if isPointer(ty) {
				ty = ty.(VPrim).Args[0]
			}
			d, ok := ty.(VData)
			isStruct := ok && d.D.Struct
			m := ck.ownMethod(w.ty, name)
			lock := isMutex(ty) && slices.Contains([]string{"Lock", "Unlock", "RLock", "RUnlock", "TryLock"}, name)
			if m != nil || lock || isStruct && d.D.field(name) >= 0 {
				found, g = append(found, w), m
				continue
			}
			if !isStruct {
				continue
			}
			for i, n := range d.D.Names {
				if slices.Contains(d.D.Embedded, n) {
					next = append(next, way{eval(d.Args, d.D.Cons[0].Fields[i]), append(w.path[:len(w.path):len(w.path)], n)})
				}
			}
		}
		if len(found) > 1 {
			fail(at, "%s could be about %s or %s, so write out which", name, found[0].path[len(found[0].path)-1], found[1].path[len(found[1].path)-1])
		}
		if len(found) == 1 {
			return found[0].path, g
		}
		level = next
	}
	return nil, nil
}

// promote writes out the embedded fields in x.Name, if it needs any.
func (c Ctx) promote(e *Sel) {
	if id, ok := e.X.(*Ident); ok { // a pointer that is itself in memory, see box.go
		if i := c.lookup(id.Name); i >= 0 && isPointer(c.Locals[i].Type) && isPointer(c.Locals[i].Type.(VPrim).Args[0]) {
			e.X = &Deref{id.At, id}
		}
	}
	if !c.Checker.Embeds {
		return
	}
	var ty Value
	quiet := c
	quiet.Uses, quiet.Need = nil, nil
	if try(func() { _, ty = quiet.peek(e.X) }) != nil {
		return
	}
	path, _ := c.promoted(e.At, ty, e.Name)
	for _, n := range path {
		e.X = &Sel{X: e.X, At: e.At, Name: n}
	}
}
