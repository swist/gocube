package main

// locks.go: mutexes.
//
//	pure type Counter struct {
//		mu    sync.Mutex
//		Count int
//	} requires 0 <= Count
//
// The mutex guards all the other fields. While it's unlocked, nobody owns them.
// Lock gives them to whoever called it, and Unlock takes them back. In between,
// others may have changed them. All that Lock tells you is what the struct
// requires, which every assignment to a field keeps true.
//
// shared(c) says that c points to such a struct. It's an ordinary fact: any number
// of goroutines may know it. As a requirement of a func it also says that the
// caller doesn't have it locked, because the func may want to lock it.
//
// owns(c) says that it's locked, and that you may unlock it.
//
// In papers, shared(c) is is_lock(c, R), where R is what the lock guards.

import (
	"go/token"
	"slices"
)

var mutexType = VPrim{Op: "sync.Mutex"}

// share is something that we may lock.
type share struct {
	Ptr, Type Value
	Unless    Value // if this is true, we may not after all
}

func isMutex(ty Value) bool {
	p, ok := ty.(VPrim)
	return ok && (p.Op == mutexType.Op || p.Op == "sync.RWMutex")
}

func hasMutex(ty Value) bool { return mutexOf(ty) != "" }

// mutexOf gives the name of the field that is a mutex.
func mutexOf(ty Value) string {
	if d, ok := ty.(VData); ok {
		return d.D.Mutex
	}
	return ""
}

// noMutex refuses types that would lead to copies of a mutex.
func (c Ctx) noMutex(at token.Pos, ty Value) {
	if hasMutex(ty) {
		fail(at, "%s has a mutex, which must not be copied, so use a pointer: *%s", c.show(ty), c.show(ty))
	}
}

// plainField is a field that can be used as a value.
func (c Ctx) plainField(e *Sel, x Term, data VData) (Term, Value) {
	t, ty := c.structField(e, x, data)
	if isMutex(ty) {
		fail(e.At, "a mutex isn't a value: only %s.Lock() and %s.Unlock() work, each on its own line", e.Name, e.Name)
	}
	return t, ty
}

func (c Ctx) share(ptr, ty, unless Value) Ctx {
	n := len(c.Shared)
	c.Shared = append(c.Shared[:n:n], share{ptr, ty, unless})
	return c
}

func (c Ctx) isShared(ptr Value) (share, bool) {
	for _, s := range c.Shared {
		if (equal(c.level(), s.Ptr, ptr) || c.proves(prim("same", s.Ptr, ptr))) && (s.Unless == nil || c.proves(negate(s.Unless))) {
			return s, true
		}
	}
	return share{}, false
}

// among reports whether m is memory that is in a list, perhaps with other values.
func (c Ctx) among(list []cell, m cell) bool {
	for _, x := range list {
		if x.ID == m.ID || equal(c.level(), x.Ptr, m.Ptr) {
			return true
		}
	}
	return false
}

// mustUnlock reports whether m is there because of a lock.
func (m cell) mustUnlock() bool {
	return hasMutex(m.Type) && (!m.Read || m.Locked.IsValid())
}

// newShared makes a struct with a mutex. From the start, it has to be locked. So
// what it requires has to be true from the start too.
func (c Ctx) newShared(at token.Pos, v, elem, ty Value, then func(Ctx, Term, Value) Term) Term {
	out := c.hidden("&"+c.show(elem), ty)
	p := out.Env[c.level()]
	out = out.assume(prim("same", p, null(ty)), false)
	for _, s := range c.Shared {
		out = out.assume(either(s.Unless, negate(prim("same", p, s.Ptr))), true)
	}
	for _, m := range c.Held {
		out = out.assume(either(m.Unless, negate(prim("same", p, m.Ptr))), true)
	}
	out = out.hold(cell{Ptr: p, Val: v, Type: elem})
	i := len(out.Held) - 1
	id := out.Held[i].ID
	out.Stores = true
	out = out.close(i, at, "what "+c.show(elem)+" requires", c.show(elem), nil)
	out.Stores = c.Stores
	out.Held = slices.DeleteFunc(append([]cell(nil), out.Held...), func(m cell) bool { return m.ID == id })
	return then(out.share(p, elem, nil), out.quote(p), ty)
}

// mutexCall handles c.mu.Lock() and c.mu.Unlock(). For other calls it returns nil.
func (c Ctx) mutexCall(e Expr, next func(Ctx) Term) Term {
	name, at, ptr, elem := c.mutexMethod(e)
	switch name {
	case "":
		return nil
	case "Lock":
		return next(c.lock(at, ptr, elem, false))
	case "Unlock":
		return next(c.unlock(at, ptr, elem, false))
	case "RLock", "RUnlock":
		if !elem.(VData).D.RW {
			fail(at, "%s needs a sync.RWMutex", name)
		}
		if name == "RLock" {
			return next(c.lock(at, ptr, elem, true))
		}
		return next(c.unlock(at, ptr, elem, true))
	}
	fail(at, "a mutex has no %s here, only Lock and Unlock, and RLock and RUnlock for a sync.RWMutex", name)
	return nil
}

// mutexMethod takes c.mu.Lock() apart. The name is empty if it's something else.
func (c Ctx) mutexMethod(e Expr) (name string, at token.Pos, ptr, elem Value) {
	call, ok := e.(*Call)
	if !ok || call.Bracket {
		return
	}
	method, ok := call.Fn.(*Sel)
	if !ok {
		return
	}
	mu, ok := method.X.(*Sel)
	if !ok || !c.Owner {
		return
	}
	t, ty := c.infer(mu.X)
	if !isPointer(ty) || mutexOf(ty.(VPrim).Args[0]) != mu.Name {
		return
	}
	if len(call.Args) > 0 {
		fail(call.Args[0].Pos(), "%s takes no arguments", method.Name)
	}
	return method.Name, method.At, eval(c.Env, t), ty.(VPrim).Args[0]
}

// isMutexField reports whether e is the mutex of a struct, as in l.mu.
func (c Ctx) isMutexField(e *Sel) bool {
	found := false
	c.Uses = nil
	try(func() {
		_, ty := c.peek(e.X)
		found = isPointer(ty) && mutexOf(ty.(VPrim).Args[0]) == e.Name
	})
	return found
}

func (c Ctx) lock(at token.Pos, ptr, elem Value, read bool) Ctx {
	mu := c.show(ptr) + "." + mutexOf(elem)
	if i := c.find(ptr); i >= 0 {
		m := c.Held[i]
		if _, used := c.Uses[m.ID]; !c.Outer[m.ID] || used {
			fail(at, "deadlock: %s is already locked here%s", mu, c.lockedOn(m))
		}
		// The code around this goroutine has it, and we wait until it doesn't.
		c.Held = append(append([]cell(nil), c.Held[:i]...), c.Held[i+1:]...)
		c = c.withoutParts(m.ID)
	} else if _, ok := c.isShared(ptr); !ok {
		fail(at, "can't prove that %s is ready to be locked. Say so with requires shared(%s)", mu, c.show(ptr))
	}
	c.locks(ptr, at)
	c.waitsFor(at, option{point: point{forLock, elem.(VData).D.Name}})
	c = c.hidden("("+c.show(ptr)+" when locked)", elem)
	c = c.hold(cell{Ptr: ptr, Val: c.Env[c.level()-1], Type: elem, Locked: at, Read: read})
	return c.open(c.Held[len(c.Held)-1], "", nil)
}

func (c Ctx) lockedOn(m cell) string {
	if !m.Locked.IsValid() {
		return ", because owns(" + c.show(m.Ptr) + ") says so"
	}
	return ", since it was locked" + c.onLine(m.Locked)
}

func (c Ctx) unlock(at token.Pos, ptr, elem Value, read bool) Ctx {
	i := c.find(ptr)
	mu := c.show(ptr) + "." + mutexOf(elem)
	if i < 0 {
		why, taken := "", false
		for _, g := range c.Gone {
			if equal(c.level(), g.ptr, ptr) {
				taken = !g.unlocked
				why = "\n    it was already unlocked" + c.onLine(g.at)
			}
		}
		if taken {
			c.notHeld(at, ptr, "that "+mu+" is locked here")
		}
		fail(at, "%s isn't locked here, and unlocking it would crash the program%s", mu, why)
	}
	m := c.Held[i]
	if m.Read && !m.Locked.IsValid() {
		fail(at, "this func may only read %s, so it can't unlock it", c.show(ptr))
	}
	if m.Read != read {
		fail(at, "%s was locked with %s%s, so this is the wrong way to unlock it", mu, map[bool]string{false: "Lock", true: "RLock"}[m.Read], c.onLine(m.Locked))
	}
	if len(m.Readers) > 0 {
		c.race(at, m, "can't unlock "+mu+" here")
	}
	c.used(m, !read)
	if read {
		for _, x := range c.Held {
			if x.Parent == m.ID && len(x.Readers) > 0 {
				c.race(at, x, "can't unlock "+mu+" here")
			}
		}
		c = c.withoutParts(m.ID)
	} else {
		stores := c.Stores
		c.Stores = true
		c = c.close(i, at, "what "+c.show(elem)+" requires, before this unlocks it", "Unlock", nil)
		c.Stores = stores
		i = c.find(ptr)
	}
	c.Held = append(append([]cell(nil), c.Held[:i]...), c.Held[i+1:]...)
	c.Gone = append(c.Gone[:len(c.Gone):len(c.Gone)], gone{ptr: ptr, at: at, unlocked: true})
	return c.share(ptr, elem, nil)
}

// mayLock proves shared(ptr) for a func that is called.
func (c Ctx) mayLock(at token.Pos, ptr, elem Value, what, who string) {
	i := c.find(ptr)
	if i >= 0 && !c.Outer[c.Held[i].ID] && c.Entry == nil {
		fail(at, "possible deadlock: %s may lock %s.%s, which is already locked here%s", who, c.show(ptr), mutexOf(elem), c.lockedOn(c.Held[i]))
	}
	if _, ok := c.isShared(ptr); !ok && i < 0 {
		fail(at, "can't prove %s: shared(%s)", what, c.show(ptr))
	}
	c.locks(ptr, at)
}

// locks notes that a goroutine locks something that others know about.
func (c Ctx) locks(ptr Value, at token.Pos) {
	if c.Locks != nil {
		*c.Locks = append(*c.Locks, gone{ptr: ptr, at: at})
	}
}

// wouldBlock looks for a goroutine that needs a mutex which we hold while we wait
// for it.
func (c Ctx) wouldBlock(at token.Pos, r *routine) {
	for _, l := range r.locks {
		for _, m := range c.Held {
			if _, used := c.Uses[m.ID]; equal(c.level(), m.Ptr, l.ptr) && (used || !c.Outer[m.ID]) {
				fail(at, "deadlock: this waits for the goroutine started%s, which locks %s.%s%s, and that is still locked here%s",
					c.onLine(r.at), c.show(m.Ptr), mutexOf(m.Type), c.onLine(l.at), c.lockedOn(m))
			}
		}
	}
}

func (c Ctx) stillLocked(at token.Pos, m cell) {
	fail(at, "%s.%s is still locked here%s. Nobody else can ever lock it again", c.show(m.Ptr), mutexOf(m.Type), c.lockedOn(m))
}

// deferred handles defer c.mu.Unlock() and defer close(ch).
func (c Ctx) deferred(s *Defer, next func(Ctx) Term) Term {
	if call := c.builtinCall(s.Call, "close"); call != nil && len(call.Args) == 1 {
		ch, ty := c.channel(call.Args[0], "close")
		n := len(c.Deferred)
		c.Deferred = append(c.Deferred[:n:n], gone{ptr: ch, at: call.Pos(), chanType: ty})
		return next(c)
	}
	if x, ty := c.cancelFunc(s.Call); x != nil {
		n := len(c.Deferred)
		c.Deferred = append(c.Deferred[:n:n], gone{ptr: x, at: s.Call.Pos(), chanType: ty})
		return next(c)
	}
	name, at, ptr, _ := c.mutexMethod(s.Call)
	if name != "Unlock" && name != "RUnlock" {
		fail(s.At, "defer only works for unlocking, for closing a channel and for a cancel func, for now: defer c.mu.Unlock(), defer close(ch), or defer cancel()")
	}
	n := len(c.Deferred)
	c.Deferred = append(c.Deferred[:n:n], gone{ptr: ptr, at: at, read: name == "RUnlock"})
	return next(c)
}

// runDeferred does what was put off until the end, last one first.
func (c Ctx) runDeferred(at token.Pos) Ctx {
	for i := len(c.Deferred) - 1; i >= 0; i-- {
		d := c.Deferred[i]
		if d.chanType != nil && !isChan(d.chanType) {
			c = c.cancels(d.at, d.ptr, d.chanType)
			continue
		}
		if d.chanType != nil {
			c = c.closes(d.at, d.ptr, d.chanType)
			continue
		}
		j := c.find(d.ptr)
		if j < 0 {
			fail(d.at, "this unlocks something that isn't locked any more when the func ends")
		}
		c = c.unlock(d.at, d.ptr, c.Held[j].Type, d.read)
	}
	c.Deferred = nil
	return c
}
