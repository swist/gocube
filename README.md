# gocube

Go with cubical proofs that the compiler never sees.

You write proofs beside Go code in a `.cube` file. `gocube` checks them, erases them, and writes an ordinary `.go` file next to it. The Go compiler, and everyone who imports your package, only sees plain Go.

```go
// PriceAt can't panic when it is called from checked code.
pure func PriceAt(prices []int, i int) int
	requires 0 <= i && i < len(prices)
{
	return prices[i]
}

pure func Not(b bool) bool { return !b }

proof Stay[A any](x A) x == x {
	return func(along Interval) A { return x }
}

proof NotNot(b bool) Not(Not(b)) == b {
	if b {
		return Stay(true)
	}
	return Stay(false)
}
```

## This is an experiment

- **The checker isn't proved sound.** It has tests for false claims that it must refuse, but it may still accept a wrong proof. Don't rely on it for anything that matters.
- **It covers a part of Go**: pure, terminating functions over numbers, strings, bools, slices, maps, structs and its own data types. Funcs and methods that change memory through pointers can be checked too, and so can goroutines with `sync.WaitGroup`, `sync.Mutex`, `sync.RWMutex` and channels. Maps work too. It refuses programs that may wait or loop for ever, but not a func that keeps calling itself. 89 of the 94 programs in A Tour of Go pass, see [`tour/`](tour), and the other five hang, leak, panic or don't compile. Code that isn't checked can be used if you write down what you believe about it, and for parts of Go's library that has been done.
- **You also trust [Z3](https://github.com/Z3Prover/z3)**, which answers the questions about numbers and cases, and the translation of those questions in `smt.go`. The paths are checked without it.
- **Ordinary Go isn't checked.** If it calls a checked function without meeting its `requires`, nothing stops it.
- **Claude, Anthropic's AI model, wrote the code and the lessons**, directed by [swist](https://github.com/swist), as a way to learn cubical type theory.

The idea comes from [Rattle](https://github.com/anthropics/rattle), which does this for Rust-like code. This project isn't connected to it.

## Try it

You need Go 1.27 or later, and Z3 4.8.12 or later: `brew install z3`, `apt install z3` or `pip install z3-solver`. If it isn't in your `PATH`, set `GOCUBE_Z3` to where it is. The Go that comes out needs neither gocube nor Z3.

```sh
git clone https://github.com/swist/gocube
cd gocube
go run . check examples/lesson1.cube    # check the proofs
go run . erase examples/lesson1.cube    # print the plain Go
go run . check examples/wrong.cube      # see a false claim refused
```

To use it in a package of your own:

```sh
go install .
gocube build ./...     # check, and write x.go beside each x.cube
gocube verify ./...    # for CI: also fails if the generated Go is out of date
```

[`events/`](events) is a small package written the usual way, with a lock, errors and a context. [Lesson 13](LESSON-13.md) shows how to prove things about code like that, and you can start there. [`stock/`](stock) does the same for a map, in [lesson 14](LESSON-14.md). [`digest/`](digest) reads files with several goroutines and channels, in [lesson 15](LESSON-15.md), which is also about what the proofs cost and leave out. [`shop/`](shop) mixes checked and ordinary Go.

## Lessons

They assume that you know Go and have seen a little Lean. Many end with an exercise.

1. [Equality is a function](LESSON-1.md)
2. [Transport](LESSON-2.md)
3. [Proving that Get never panics](LESSON-3.md)
4. [Loops](LESSON-4.md)
5. [Boxes, induction, and types with paths in them](LESSON-5.md)
6. [A conversion is a path](LESSON-6.md) (univalence)
7. [.cube files in a normal Go package](LESSON-7.md)
8. [.cube files in your editor](LESSON-8.md)
9. [Structs you can trust, and shorter proofs](LESSON-9.md)
10. [Pointers, and who owns them](LESSON-10.md)
11. [Goroutines without races](LESSON-11.md)
12. [Locks](LESSON-12.md)
13. [Proofs about the Go you already have](LESSON-13.md)
14. [Maps, and numbers that wrap around](LESSON-14.md)
15. [Channels, and what they cost](LESSON-15.md)
16. [Counting what goes through a channel](LESSON-16.md)
17. [Programs that never hang](LESSON-17.md)
18. [Loops that end](LESSON-18.md)
19. [Who calls cancel](LESSON-19.md)
20. [Many workers, and leaving early](LESSON-20.md)
21. [The Go that everybody writes](LESSON-21.md)
22. [Memory that has several names](LESSON-22.md)
23. [Interfaces, and who may use what is in them](LESSON-23.md)
24. [Timeouts, quit channels and other ordinary concurrency](LESSON-24.md)
25. [Kubernetes controllers](LESSON-25.md)
26. [Controllers that get there](LESSON-26.md)
27. [One child for each item](LESSON-27.md), server-side apply and statuses
28. [Finalizers, and controllers that delete](LESSON-28.md)
29. [The cluster as a file that you can read](LESSON-29.md)
30. [The same, with the real client](LESSON-30.md)
31. [What was true when you looked](LESSON-31.md)
32. [Waiting until it's gone](LESSON-32.md)
33. [Liveness once, for every controller](LESSON-33.md)
36. [One proof for many packages](LESSON-36.md)
37. [Conversions that Go can run](LESSON-37.md)
38. [Upgrades that add a field](LESSON-38.md)
39. [A conversion webhook](LESSON-39.md)
40. [More ways to write a controller](LESSON-40.md)
41. [For each field](LESSON-41.md), and how far a controller has to go
42. [Delete it, and make a new one](LESSON-42.md)
43. [What the controller doesn't hear](LESSON-43.md), and functions on a quotient
44. [Try again after a conflict](LESSON-44.md), and why an invariant is a preorder
45. [Remember what you've read](LESSON-45.md), and history variables

To prove something about your own Kubernetes controller, start with [this page](controllers/PROVING.md).

[DESIGN-MEMORY.md](DESIGN-MEMORY.md) explains the choices behind lessons 10 to 33, and what could come next.

There are also functors and other generics over generics, erased to one plain copy per use, in [`examples/functor.cube`](examples/functor.cube).

## Licence

[BSD 3-Clause](LICENSE). Copyright 2026 swist.
