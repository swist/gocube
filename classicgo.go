package main

// classicgo.go: goroutines as they were written before wg.Go.
//
//	wg.Add(1)
//	go func() {
//		defer wg.Done()
//		...
//	}()
//
// is wg.Go(func() { ... }), and then there's nothing left to count. This rewrites it if the
// numbers agree by the look of it: Add(k) with k such goroutines after it, or Add(n) with a loop
// after it that has n rounds and starts one in each. What isn't rewritten is refused later.
//
// It also turns go func(x T) { ... }(a) into x := a; go func() { ... }(), because the argument
// is worked out right there.
//
// And it writes  promise owed(ch) == n  after ch := make(chan T), if ch stays in this func and
// the number of sends is n whichever way it goes. That is the usual errc and done.
//
// Only the checker sees this. The Go code that comes out has what you wrote.

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"
	"strconv"
)

type classic struct {
	next int
	body *Block // of the whole func
}

func (ck *Checker) classicGo(d *Decl) {
	if d.Body == nil || d.Classic {
		return
	}
	d.Classic = true
	ck.errGroups(d)
	k := &classic{body: d.Body}
	lists := []*[]Stmt{&d.Body.List}
	visit(d.Body, func(n any) {
		switch n := n.(type) {
		case *Block:
			lists = append(lists, &n.List)
		case *If:
			lists = append(lists, &n.Else)
		}
	})
	for _, list := range lists {
		k.adds(list)
	}
	defer func() {
		for _, list := range lists {
			for i := 0; i < len(*list); i++ {
				n, id := willSend(d, *list, i)
				if at := roomy(d, *list, i); at != 0 {
					if ck.Roomy == nil {
						ck.Roomy = map[string]bool{}
					}
					ck.Roomy[fmt.Sprint("@", at)] = true
				}
				if n > 0 {
					owed := &Call{Fn: &Ident{At: id.At, Name: "owed"}, Args: []Expr{&Ident{At: id.At, Name: id.Name}}, End: id.At}
					*list = slices.Insert(*list, i+1, Stmt(&Promise{id.At, &Binary{L: owed, Op: token.EQL, R: &Num{id.At, n}, At: id.At}}))
				}
			}
		}
	}()
	for _, list := range lists {
		for i := 0; i < len(*list); i++ {
			if before := k.arguments((*list)[i]); before != nil {
				*list = slices.Insert(*list, i, before...)
				i += len(before)
			}
		}
	}
}

// adds finds each wg.Add in a list, and what belongs to it.
func (k *classic) adds(list *[]Stmt) {
	for i := 0; i < len(*list); i++ {
		wg, n := groupAdd((*list)[i])
		if wg == "" {
			continue
		}
		rest := (*list)[i+1:]
		var found []*Stmt
		if num, ok := n.(*Num); ok {
			for j := range rest {
				if len(found) == int(num.N) || leavesOut(rest[j]) {
					break
				}
				if doneIn(rest[j], wg) != nil {
					found = append(found, &rest[j])
				} else if usesName(rest[j], wg) {
					break
				}
			}
			if len(found) != int(num.N) {
				found = nil
			}
		}
		if found == nil && !changedAnywhere(k.body, n) {
			for j := range rest {
				if body := roundsOf(rest[j], n); body != nil {
					found = oneEach(body, wg)
					break
				}
				if usesName(rest[j], wg) || leavesOut(rest[j]) || changesNames(rest[j], n) {
					break
				}
			}
		}
		if found == nil {
			continue
		}
		for _, s := range found {
			g := (*s).(*Go)
			body := doneIn(g, wg)
			fn := &Routine{At: g.Call.Fn.Pos(), Body: body}
			call := &Call{Fn: &Sel{X: &Ident{At: g.At, Name: wg}, At: g.At, Name: "Go"}, Args: []Expr{fn}, End: g.Call.End}
			if lit, ok := g.Call.Fn.(*FuncLit); ok {
				call.Args[0] = &Call{Fn: &FuncLit{Type: lit.Type, Body: body}, Args: g.Call.Args, End: g.Call.End}
			}
			*s = &Do{call}
		}
		*list = slices.Delete(*list, i, i+1)
		i--
	}
}

// groupAdd recognises wg.Add(n).
func groupAdd(s Stmt) (wg string, n Expr) {
	do, ok := s.(*Do)
	if !ok {
		return "", nil
	}
	wg, args := groupMethod(do.Call, "Add")
	if len(args) != 1 {
		return "", nil
	}
	return wg, args[0]
}

func groupMethod(e Expr, name string) (wg string, args []Expr) {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return "", nil
	}
	sel, ok := call.Fn.(*Sel)
	if !ok || sel.Name != name {
		return "", nil
	}
	id, ok := sel.X.(*Ident)
	if !ok {
		return "", nil
	}
	return id.Name, call.Args
}

// doneIn recognises go func() { ... }() with a wg.Done() that surely runs at its end. It gives
// what else there is in the body.
func doneIn(s Stmt, wg string) *Block {
	g, ok := s.(*Go)
	if !ok {
		return nil
	}
	lit := asLit(g.Call.Fn)
	if lit == nil || len(lit.Body.List) == 0 {
		return nil
	}
	list := lit.Body.List
	last := len(list) - 1
	if d, ok := list[0].(*Defer); ok {
		if name, _ := groupMethod(d.Call, "Done"); name == wg {
			list = list[1:]
			last = -1
		}
	}
	if last >= 0 {
		d, ok := list[last].(*Do)
		if !ok {
			return nil
		}
		if name, _ := groupMethod(d.Call, "Done"); name != wg {
			return nil
		}
		if list = list[:last]; slices.ContainsFunc(list, leavesOut) {
			return nil
		}
	}
	body := &Block{List: slices.Clone(list), End: lit.Body.End}
	if usesName(body, wg) {
		return nil
	}
	for _, a := range g.Call.Args {
		if usesName(a, wg) {
			return nil
		}
	}
	return body
}

// leavesOut reports whether what comes after s may not run.
func leavesOut(s Stmt) (found bool) {
	var walk func(n any)
	walk = func(n any) {
		switch n.(type) {
		case *Return, *Jump:
			found = true
		case *FuncLit, *Routine:
			return
		}
		children(n, walk)
	}
	walk(s)
	return found
}

func usesName(n any, name string) (found bool) {
	visit(n, func(m any) {
		id, ok := m.(*Ident)
		found = found || ok && id.Name == name
	})
	return found
}

// changesNames reports whether s may change a variable in e.
func changesNames(s any, e Expr) (found bool) {
	names := map[string]bool{}
	visit(e, func(n any) {
		if id, ok := n.(*Ident); ok {
			names[id.Name] = true
		}
	})
	visit(s, func(n any) {
		switch n := n.(type) {
		case *Assign:
			for _, id := range n.Names {
				found = found || names[id.Name]
			}
		case *Range:
			for _, id := range []*Ident{n.Key, n.Value} {
				found = found || id != nil && names[id.Name]
			}
		case *Var:
			found = found || names[n.Name.Name]
		case *AddressOf:
			visit(n.X, func(m any) {
				id, ok := m.(*Ident)
				found = found || ok && names[id.Name]
			})
		}
	})
	return found
}

// changedAnywhere reports whether a variable in n could change without that being visible where it
// happens: in a func literal, or through a pointer.
func changedAnywhere(body *Block, n Expr) (found bool) {
	visit(body, func(m any) {
		switch m := m.(type) {
		case *FuncLit:
			found = found || changesNames(m.Body, n)
		case *Routine:
			found = found || changesNames(m.Body, n)
		case *AddressOf:
			found = found || changesNames(m, n)
		}
	})
	return found
}

// roundsOf gives the body of s if that is a loop that surely has n rounds.
func roundsOf(s Stmt, n Expr) *Block {
	size := func(e Expr) bool { // n is e or len(e)
		if looksSame(n, e) {
			return true
		}
		call, ok := n.(*Call)
		return ok && !call.Bracket && len(call.Args) == 1 && isIdent(call.Fn, "len") && looksSame(call.Args[0], e)
	}
	// A name in n could be a field that somebody changes.
	simple := true
	visit(n, func(m any) {
		switch m.(type) {
		case *Ident, *Num, *Call:
		default:
			_, isExpr := m.(Expr)
			simple = simple && !isExpr
		}
	})
	if !simple {
		return nil
	}
	switch s := s.(type) {
	case *Range:
		if size(s.Over) {
			return s.Loop.Body
		}
		if xs, ok := s.Over.(*Part); ok && xs.From == nil && xs.To != nil && looksSame(n, xs.To) { // xs[:n]
			return s.Loop.Body
		}
	case *For:
		from, ok := s.Init.(*Assign)
		if !ok || !from.Define || len(from.Names) != 1 || len(from.Values) != 1 {
			return nil
		}
		i := from.Names[0].Name
		zero, ok := from.Values[0].(*Num)
		cond, ok2 := s.Cond.(*Binary)
		if !ok || !ok2 || zero.N != 0 || cond.Op != token.LSS || !isIdent(cond.L, i) || !looksSame(cond.R, n) || changesNames(s.Body, n) || changesNames(s.Body, from.Names[0]) {
			return nil
		}
		post, ok := s.Post.(*Assign)
		if !ok || len(post.Names) != 1 || post.Names[0].Name != i || len(post.Values) != 1 {
			return nil
		}
		plus, ok := post.Values[0].(*Binary)
		if !ok || plus.Op != token.ADD || !isIdent(plus.L, i) {
			return nil
		}
		if one, ok := plus.R.(*Num); ok && one.N == 1 {
			return s.Body
		}
	}
	return nil
}

// oneEach finds the one goroutine that each round of a loop starts.
func oneEach(body *Block, wg string) []*Stmt {
	var found []*Stmt
	for i, s := range body.List {
		if leavesOut(s) {
			return nil
		}
		if doneIn(s, wg) != nil {
			found = append(found, &body.List[i])
		} else if usesName(s, wg) {
			return nil
		}
	}
	if len(found) != 1 {
		return nil
	}
	return found
}

// looksSame reports whether two expressions look the same.
func looksSame(a, b Expr) bool {
	pos := reflect.TypeFor[token.Pos]()
	var same func(x, y reflect.Value) bool
	same = func(x, y reflect.Value) bool {
		if x.IsValid() != y.IsValid() || x.IsValid() && x.Type() != y.Type() {
			return false
		}
		if !x.IsValid() || x.Type() == pos {
			return true
		}
		switch x.Kind() {
		case reflect.Pointer, reflect.Interface:
			if x.IsNil() || y.IsNil() {
				return x.IsNil() == y.IsNil()
			}
			return same(x.Elem(), y.Elem())
		case reflect.Struct:
			for i := range x.NumField() {
				if !same(x.Field(i), y.Field(i)) {
					return false
				}
			}
			return true
		case reflect.Slice:
			if x.Len() != y.Len() {
				return false
			}
			for i := range x.Len() {
				if !same(x.Index(i), y.Index(i)) {
					return false
				}
			}
			return true
		}
		return x.Equal(y)
	}
	return same(reflect.ValueOf(a), reflect.ValueOf(b))
}

// arguments turns go func(x T) { ... }(a), and the same in wg.Go, into one without parameters.
// It returns what goes before it.
func (k *classic) arguments(s Stmt) (before []Stmt) {
	var call *Call
	var put func(Expr)
	switch s := s.(type) {
	case *Go:
		call = s.Call
		put = func(r Expr) { s.Call = &Call{Fn: r, End: call.End} }
	case *Do:
		if _, args := groupMethod(s.Call, "Go"); len(args) == 1 {
			call, _ = args[0].(*Call)
			put = func(r Expr) { args[0] = r }
		}
	}
	if call == nil || call.Bracket || call.Spread {
		return nil
	}
	lit, ok := call.Fn.(*FuncLit)
	if !ok || len(lit.Type.Params) != len(call.Args) || len(call.Args) == 0 {
		return nil
	}
	if r, ok := lit.Type.Result.(*Results); !ok || len(r.List) > 0 {
		return nil
	}
	var in []Stmt
	for i, p := range lit.Type.Params {
		k.next++
		at := call.Args[i].Pos()
		id := &Ident{At: at, Name: "·arg" + strconv.Itoa(k.next)}
		before = append(before, &Assign{At: at, Define: true, Names: []*Ident{id}, Values: []Expr{call.Args[i]}, Type: p.Type})
		if p.Name != "" && p.Name != "_" {
			in = append(in, &Assign{At: at, Define: true, Names: []*Ident{{At: p.Type.Pos(), Name: p.Name}}, Values: []Expr{&Ident{At: at, Name: id.Name}}, Type: p.Type})
		}
	}
	put(&Routine{At: lit.Pos(), Body: &Block{List: append(in, lit.Body.List...), End: lit.Body.End}})
	return before
}

// willSend recognises ch := make(chan T) at place i, and counts the sends on ch.
func willSend(d *Decl, list []Stmt, i int) (int64, *Ident) {
	s, ok := list[i].(*Assign)
	if !ok || !s.Define || len(s.Names) != 1 || len(s.Values) != 1 {
		return 0, nil
	}
	made, ok := s.Values[0].(*Call)
	if !ok || !isIdent(made.Fn, "make") || len(made.Args) == 0 {
		return 0, nil
	}
	if _, ok := made.Args[0].(*ChanType); !ok {
		return 0, nil
	}
	if i+1 < len(list) {
		if _, said := list[i+1].(*Promise); said {
			return 0, nil
		}
	}
	id := s.Names[0]
	// All uses have to be sends and receives.
	if !onlyHere(d, id.Name, false) {
		return 0, nil
	}
	n, _, ok := sends(list[i+1:], id.Name)
	if !ok {
		return 0, nil
	}
	return n, id
}

// roomy recognises ch := make(chan T, k) if there are never more than k sends on it. It gives the
// place of the make, or 0.
func roomy(d *Decl, list []Stmt, i int) token.Pos {
	s, ok := list[i].(*Assign)
	if !ok || !s.Define || len(s.Names) != 1 || len(s.Values) != 1 {
		return 0
	}
	made, ok := s.Values[0].(*Call)
	if !ok || !isIdent(made.Fn, "make") || len(made.Args) != 2 {
		return 0
	}
	if _, isChan := made.Args[0].(*ChanType); !isChan || !onlyHere(d, s.Names[0].Name, true) {
		return 0
	}
	if oncePerRound(d, list[i+1:], s.Names[0].Name, made.Args[1]) {
		return made.Pos()
	}
	k, ok := made.Args[1].(*Num)
	if !ok {
		return 0
	}
	if n, ok := mostSent(list[i+1:], s.Names[0].Name); ok && n <= k.N {
		return made.Pos()
	}
	return 0
}

// oncePerRound recognises a loop with n rounds that sends at most once on ch in each, if nothing
// else sends. So ch, which was just made with room for n, has room for all of them.
func oncePerRound(d *Decl, list []Stmt, ch string, n Expr) bool {
	for j, s := range list {
		if body := roundsOf(s, n); body != nil {
			most, ok := mostWays(body.List, ch)
			if after, ok2 := mostSent(list[j+1:], ch); ok && ok2 && most <= 1 && after == 0 {
				return !changedAnywhere(d.Body, n)
			}
			return false
		}
		if most, ok := mostSent([]Stmt{s}, ch); !ok || most > 0 || changesNames(s, n) {
			return false
		}
	}
	return false
}

// mostSent counts the sends on ch, whichever way they go. In a loop, or in a func that could run
// more than once, there's no telling.
func mostSent(list []Stmt, ch string) (n int64, ok bool) {
	ok = true
	var walk func(m any)
	walk = func(m any) {
		switch m := m.(type) {
		case *Send:
			if isIdent(m.Ch, ch) {
				n++
			}
		case *Go, *Do:
			fn := Expr(nil)
			if g, is := m.(*Go); is {
				fn = g.Call.Fn
			} else if _, args := groupMethod(m.(*Do).Call, "Go"); len(args) == 1 {
				fn = args[0]
			}
			if r, is := fn.(*Routine); is {
				k, ok1 := mostWays(r.Body.List, ch)
				n, ok = n+k, ok && ok1
				return
			}
		case *For, *Range, *FuncLit, *Routine:
			sending := false
			visit(m, func(x any) {
				s, is := x.(*Send)
				sending = sending || is && isIdent(s.Ch, ch)
			})
			ok = ok && !sending
			return
		case *If:
			a, ok1 := mostSent(m.Then.List, ch)
			b, ok2 := mostSent(m.Else, ch)
			n, ok = n+max(a, b), ok && ok1 && ok2
			return
		}
		children(m, walk)
	}
	for _, s := range list {
		walk(s)
	}
	return n, ok
}

// mostWays is mostSent for a list in which an if with a return skips the rest.
func mostWays(list []Stmt, ch string) (int64, bool) {
	for i, s := range list {
		if f, ok := s.(*If); ok && endsHere(f.Then.List) && len(f.Else) == 0 {
			before, ok1 := mostSent(list[:i], ch)
			in, ok2 := mostSent(f.Then.List, ch)
			rest, ok3 := mostWays(list[i+1:], ch)
			return before + max(in, rest), ok1 && ok2 && ok3
		}
	}
	return mostSent(list, ch)
}

// onlyHere reports whether all uses of ch in d are sends and receives, or also close and range.
func onlyHere(d *Decl, name string, closes bool) bool {
	uses, known := 0, 0
	is := func(e Expr) bool { return isIdent(e, name) }
	visit(d.Body, func(n any) {
		switch n := n.(type) {
		case *Ident:
			if n.Name == name {
				uses++
			}
		case *Send:
			if is(n.Ch) {
				known++
			}
		case *Recv:
			if is(n.X) {
				known++
			}
		case *Range:
			if closes && is(n.Over) {
				known++
			}
		case *Call:
			if closes && !n.Bracket && isIdent(n.Fn, "close") && len(n.Args) == 1 && is(n.Args[0]) {
				known++
			}
		}
	})
	return known+1 == uses
}

// sends counts the sends on ch, also those in goroutines that are started. n is for getting
// to the end, and exits has the count for each way out before that. If there's no one number,
// ok is false.
func sends(list []Stmt, ch string) (n int64, exits []int64, ok bool) {
	for _, s := range list {
		if !usesName(s, ch) {
			if leavesOut(s) {
				if _, all := s.(*Return); all {
					return n, append(exits, n), true
				}
				exits = append(exits, n)
			}
			continue
		}
		var ways [][]Stmt
		switch s := s.(type) {
		case *Send:
			if !isIdent(s.Ch, ch) || usesName(s.X, ch) {
				return 0, nil, false
			}
			n++
			continue
		case *Go:
			k, ok := sentBy(s.Call.Fn, ch)
			if !ok || len(s.Call.Args) > 0 {
				return 0, nil, false
			}
			n += k
			continue
		case *Do:
			if _, args := groupMethod(s.Call, "Go"); len(args) == 1 {
				k, ok := sentBy(args[0], ch)
				if !ok {
					return 0, nil, false
				}
				n += k
				continue
			}
		case *If:
			if (s.Init == nil || !usesName(s.Init, ch)) && !usesName(s.Cond, ch) {
				ways = [][]Stmt{s.Then.List, s.Else}
			}
		case *Block:
			ways = [][]Stmt{s.List}
		case *Select:
			for _, k := range s.Cases {
				if snd, is := k.Do.(*Send); is && isIdent(snd.Ch, ch) {
					return 0, nil, false
				}
				ways = append(ways, k.Body.List)
			}
		}
		if ways == nil { // it may receive as often as it likes
			sending := false
			visit(s, func(n any) {
				_, is := n.(*Send)
				sending = sending || is
			})
			if sending {
				return 0, nil, false
			}
			if leavesOut(s) {
				exits = append(exits, n)
			}
			continue
		}
		through, first := int64(0), true
		for _, w := range ways {
			k, out, ok := sends(w, ch)
			if !ok {
				return 0, nil, false
			}
			for _, o := range out {
				exits = append(exits, n+o)
			}
			if endsHere(w) {
				continue
			}
			if !first && k != through {
				return 0, nil, false
			}
			through, first = k, false
		}
		n += through
	}
	return n, exits, true
}

func endsHere(list []Stmt) bool {
	if len(list) == 0 {
		return false
	}
	switch list[len(list)-1].(type) {
	case *Return, *Jump:
		return true
	}
	return false
}

// sentBy is sends for a goroutine, which has to send the same number whichever way it ends.
func sentBy(fn Expr, ch string) (int64, bool) {
	r, ok := fn.(*Routine)
	if !ok {
		return 0, false
	}
	n, exits, ok := sends(r.Body.List, ch)
	for _, o := range exits {
		if endsHere(r.Body.List) {
			n = exits[0]
		}
		ok = ok && o == n
	}
	return n, ok
}
