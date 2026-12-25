package main

// linear.go: conditions that add up several unknowns, such as
//
//	start + len(xs) - 1 >= offset
//
// prove.go only follows differences between two of them. This is Fourier-Motzkin
// elimination: to get rid of an unknown, combine every lower bound for it with
// every upper bound. If 0 <= -1 comes out, there is a contradiction. The answer is
// only used if there is one, so giving up early is safe.
//
// An int wraps around. So a sum is what you'd expect plus some multiple of 2^64,
// and every multiple that is possible has to lead to a contradiction.

// most is how many unknowns it can deal with.
const most = 24

// num is over*half + plus, where half is 2^63 or 2^31: that is quicker than big ints.
type num struct{ over, plus int64 }

// form is a sum of unknowns, each times something, plus a constant.
type form struct {
	times [most]int32
	c     num
}

type linearSums struct {
	level  int
	bits   uint
	vals   []Value // the unknowns
	work   int     // how much is left to do before giving up
	tooBig bool
}

// sign says whether n is below, at or above 0.
func (l *linearSums) sign(n num) int {
	v := n.over
	if l.bits <= 32 {
		v = n.over<<(l.bits-1) + n.plus
	} else if v == 0 {
		v = n.plus // which is far smaller than half, or tooBig is set
	}
	switch {
	case v < 0:
		return -1
	case v > 0:
		return 1
	}
	return 0
}

// plusTimes is f + n*g.
func (l *linearSums) plusTimes(f form, n int64, g *form) form {
	for i := range l.vals {
		k := int64(f.times[i]) + n*int64(g.times[i])
		if k > 1<<14 || k < -1<<14 {
			l.tooBig = true
		}
		f.times[i] = int32(k)
	}
	f.c.over += n * g.c.over
	f.c.plus += n * g.c.plus
	if max(f.c.over, -f.c.over) > 1<<28 || max(f.c.plus, -f.c.plus) > 1<<45 {
		l.tooBig = true
	}
	return f
}

// add adds v, times n, to f. It doesn't look at wrapping, so f is only right up to
// a multiple of 2*half.
func (l *linearSums) add(f *form, v Value, n int64) {
	switch v := v.(type) {
	case VLit:
		k := v.V.(int64)
		if k > 1<<33 || k < -1<<33 {
			l.tooBig = true
			return
		}
		f.c.plus += n * k
		return
	case VPrim:
		if v.Op == "+" || v.Op == "-" {
			l.add(f, v.Args[0], n)
			if v.Op == "-" {
				n = -n
			}
			l.add(f, v.Args[1], n)
			return
		}
		if x, k, ok := multiple(v); ok && k < 1<<10 && k > -1<<10 && n < 1<<10 && n > -1<<10 {
			l.add(f, x, n*k)
			return
		}
	}
	for i, w := range l.vals {
		if equal(l.level, v, w) {
			f.times[i] += int32(n)
			return
		}
	}
	if len(l.vals) == most {
		l.tooBig = true
		return
	}
	l.vals = append(l.vals, v)
	f.times[len(l.vals)-1] = int32(n)
}

// multiple recognises k * x and x * k, where k is a constant.
func multiple(p VPrim) (x Value, k int64, ok bool) {
	if p.Op != "*" || len(p.Args) != 2 {
		return nil, 0, false
	}
	for i, a := range p.Args {
		if l, ok := a.(VLit); ok {
			return p.Args[1-i], l.V.(int64), true
		}
	}
	return nil, 0, false
}

// linearConflict reports whether the comparisons among the atoms contradict each
// other.
func linearConflict(level int, atoms []Fact, bits uint) bool {
	l := &linearSums{level: level, bits: bits, work: 20000}

	type sum struct {
		v Value
		f form
	}
	var sums []sum
	// side gives the form of v, and which of the sums it is, or -1.
	side := func(v Value) (form, int) {
		p, ok := v.(VPrim)
		isSum := ok && (p.Op == "+" || p.Op == "-")
		if ok && !isSum {
			_, _, isSum = multiple(p)
		}
		if isSum {
			for i, s := range sums {
				if equal(level, s.v, v) {
					return s.f, i
				}
			}
		}
		var f form
		if l.add(&f, v, 1); !isSum {
			return f, -1
		}
		sums = append(sums, sum{v, f})
		return f, len(sums) - 1
	}
	type comparison struct { // x + plus <= y
		x, y   form
		sx, sy int
		plus   int64
	}
	var all []comparison
	several := false
	compare := func(x, y Value, plus int64) {
		c := comparison{plus: plus}
		c.x, c.sx = side(x)
		c.y, c.sy = side(y)
		all = append(all, c)
	}
	for _, a := range atoms {
		p, ok := a.V.(VPrim)
		if !ok || p.Op != "<" && p.Op != "<=" && p.Op != "==" {
			continue
		}
		x, y := p.Args[0], p.Args[1]
		switch {
		case p.Op == "==":
			compare(x, y, 0)
			compare(y, x, 0)
		case p.Op == "<" && a.Is:
			compare(x, y, 1)
		case p.Op == "<=" && a.Is:
			compare(x, y, 0)
		case p.Op == "<":
			compare(y, x, 0)
		default:
			compare(y, x, 1)
		}
	}
	for _, s := range sums {
		if p := s.v.(VPrim); p.Op == "*" {
			several = true
		} else if _, constant := p.Args[1].(VLit); !constant {
			several = true
		}
	}
	if !several || l.tooBig || len(sums) > 12 {
		return false
	}

	var base []form // each says that it is at most 0
	limits := func(known []form, f form) []form {
		up := f // f - half + 1 <= 0
		up.c.over--
		up.c.plus++
		down := l.plusTimes(form{}, -1, &f) // -f - half <= 0
		down.c.over--
		return append(known, up, down)
	}
	for i, v := range l.vals {
		var f form
		f.times[i] = 1
		base = limits(base, f)
		if p, ok := v.(VPrim); ok && p.Op == "len" {
			base = append(base, l.plusTimes(form{}, -1, &f))
		}
	}
	// Which multiple each sum is off by: try all.
	var try func(i int, known []form) bool
	try = func(i int, known []form) bool {
		for _, c := range all { // those whose sums have just been settled
			if max(c.sx, c.sy) != i-1 {
				continue
			}
			x, y := c.x, c.y
			if c.sx >= 0 {
				x = sums[c.sx].f
			}
			if c.sy >= 0 {
				y = sums[c.sy].f
			}
			f := l.plusTimes(x, -1, &y)
			f.c.plus += c.plus
			known = append(known, f)
		}
		if l.impossible(known) {
			return true
		}
		if i == len(sums) || l.work <= 0 || l.tooBig {
			return false
		}
		var n int64
		for _, k := range sums[i].f.times {
			n += int64(max(k, -k))
		}
		// Each unknown is at most half, and so is the constant.
		n = n/2 + 1
		if l.bits < 32 {
			n += max(sums[i].f.c.plus, -sums[i].f.c.plus)>>(l.bits-1) + 1
		}
		if n > 8 {
			return false
		}
		was := sums[i].f
		defer func() { sums[i].f = was }()
		for w := -n; w <= n; w++ {
			sums[i].f = was
			sums[i].f.c.over += 2 * w
			if !try(i+1, limits(known[:len(known):len(known)], sums[i].f)) {
				return false
			}
		}
		return true
	}
	return try(0, base)
}

// impossible eliminates all unknowns, the cheapest first.
func (l *linearSums) impossible(known []form) bool {
	for {
		// Of those that only differ in the constant, one says the most.
		best := make(map[[most]int32]num, len(known))
		var ups, downs [most]int
		for i := range known {
			k := &known[i]
			if k.times == [most]int32{} {
				if l.sign(k.c) > 0 && !l.tooBig {
					return true
				}
				continue
			}
			old, ok := best[k.times]
			if !ok {
				for i := range l.vals {
					if k.times[i] > 0 {
						ups[i]++
					} else if k.times[i] < 0 {
						downs[i]++
					}
				}
			}
			if !ok || l.sign(num{k.c.over - old.over, k.c.plus - old.plus}) > 0 {
				best[k.times] = k.c
			}
		}
		pick, cost := -1, 0
		for i := range l.vals {
			if c := ups[i]*downs[i] - ups[i] - downs[i]; ups[i]+downs[i] > 0 && (pick < 0 || c < cost) {
				pick, cost = i, c
			}
		}
		if pick < 0 || l.tooBig {
			return false
		}
		if l.work -= ups[pick]*downs[pick] + 1; l.work <= 0 {
			return false
		}
		var up, down, rest []form
		for t, c := range best {
			switch f := (form{t, c}); {
			case t[pick] > 0:
				up = append(up, f)
			case t[pick] < 0:
				down = append(down, f)
			default:
				rest = append(rest, f)
			}
		}
		for i := range up {
			for j := range down {
				n, m := int64(up[i].times[pick]), int64(-down[j].times[pick])
				if n == m {
					n, m = 1, 1
				}
				rest = append(rest, l.plusTimes(l.plusTimes(form{}, m, &up[i]), n, &down[j]))
			}
		}
		known = rest
	}
}
