# Lesson 22: memory that has several names

```sh
go run . check examples/lesson22.cube
```

In Go, two names can mean the same memory. `ys := xs[1:]` is a second name for a part of `xs`, `p := &xs[0]` for one element, and `row := grid[0]` for one row. A closure has the variables around it, and everybody has the package variables. Until now most of that was refused. With it, 66 of the 94 programs in [`tour/`](tour) pass.

## Two names, one memory

```go
xs := []int{1, 2, 3}
p := &xs[1]
xs[1] = 7
assert *p == 7
```

The checker keeps the memory in one place, and remembers the way from `p` to it: element 1 of `xs`. So a write through either name is seen by the other. There's nothing to write for this inside a func.

Between funcs, the contracts of [lesson 10](LESSON-10.md) do the work:

```go
checked func Zero(xs []int)
	preserves owns(xs)
	ensures every(xs, func(i, x int) bool { return x == 0 })

xs := []int{1, 2, 3, 4}
Zero(xs[1:3])
assert xs[0] == 1 && xs[1] == 0 && xs[3] == 4
```

`Zero` owns a part for the time of the call. So the rest of `xs` is as it was, and you get that for free.

What it catches is the usual `append` mistake:

```go
p := &xs[0]
xs = append(xs, 4)
*p = 5
```
```
this can't be used any more, because append on line 3 may have moved the slice to other memory, or not
```

## Funcs that remember something

```go
checked func Adder() func(int) int
	ensures owns(result)
{
	sum := 0
	return func(x int) int {
		sum += x
		return sum
	}
}
```

Two calls of this func with the same number give different answers, and two goroutines that call it would race. So it's treated as memory: one place has it, and `owns(result)` hands it over.

If you take a func, say what you do with it:

- **`requires calls(f)`** is a loan. You may call `f` until you return, but not keep it. The caller can pass a func that changes its variables.
- **Nothing** means that `f` may be kept, and called at any time by anybody. The caller can only pass a func that shares nothing, or that locks.
- **`calls(f, func(i int) bool { return 0 <= i && i < n })`** also says with which arguments you call it. So `f` can rely on that, for example to use `i` as an index.

`sort.Slice` has such a contract, and so `xs[i] < xs[j]` in there needs no bounds check.

## Package variables that change

```go
checked var verbose bool

checked func Log(s string)
	requires reads(&verbose)
```

A `checked var` is memory that `main` has at the start. Funcs that use it say so, as they would for a pointer. If it has a mutex, everybody shares it, and nothing has to be said:

```go
checked var hits counter

checked func Hit() {
	hits.mu.Lock()
	defer hits.mu.Unlock()
	hits.n++
}
```

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `requires calls(f)` | `f` is lent: call it, but don't keep it | none | none |
| `requires calls(f, P)` | and only with arguments that meet `P` | `f : (i : Int) → P i → α` | a branded type for the argument |
| `ensures owns(result)` on a func | the caller is the only one who has this func | none | none |
| `checked var v T` | memory that `main` has at the start | `IO.Ref T` | `let v: T` in a module |
| `requires reads(&v)` | this func uses the package variable `v` | none | none |

## The price

### 1. What you have to write

- **Every func that uses a `checked var` has to say so**, and so does everyone who calls it, up to `main`. A mutex avoids that.
- **`calls(f)` or `owns(result)`**, if funcs with variables of their own go in or out.

### 2. Correct code is refused

- **Two elements for two goroutines.** `xs[0] = 1` in one and `xs[1] = 2` in the other is fine in Go, but a goroutine takes the whole slice.
- **`p[i] = append(p[i], x)`**, for a slice of slices.
- **A func with variables of its own in a struct or a slice.** It can only be returned, or handed to a func with `calls`.
- **`s[i:j:k]`**, if you write to the result. And `p[i]`, where `p` is a pointer to an array.
- **`cap` in a contract or a proof.** Two slices that are equal can have different capacities.
- **After a loop that may put another slice in `p[i]`**, an older `q := p[i]` can't be used any more.
- **Calling a func you were given while you hold a lock**, if some func in the package takes that lock and is kept. It may be the same one.

### 3. What isn't proved

- **What a kept func returns.** After `a := Adder()`, nothing is known about `a(1)`. `ensures` for func values is still missing.
- **That `append` doesn't write into somebody else's part.** It does what Go does. `ys := xs[:1]; ys = append(ys, 9)` changes `xs[1]`, and that's accepted. But if you believe that `xs[1]` is still 2, the proof is refused.

### 4. What is trusted

- **Ordinary `.go` files that change a `checked var`.** Nobody looks there.

## Does it work?

`TestViewsRandom` writes random programs in which slices, pointers and closures share memory, runs them with Go, and asks for the result. In 250 programs it could prove 4487 of 5093 values, and it never proved a wrong one. If I break the code that finds out what is shared, the test fails, as it should.
