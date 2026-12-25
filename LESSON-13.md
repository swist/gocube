# Lesson 13: proofs about the Go you already have

The earlier lessons used Go that was written for the checker. This one starts from a package written the usual way, with methods, errors, a context, a lock and `append`, and adds proofs to it. [`events/`](events) is the example: a log in memory.

```sh
go install .
gocube build ./events
go test -race ./events
```

## Five steps

**1. Rename `events.go` to `events.cube`.** It still is Go. Anything the checker isn't asked about, it leaves alone. Files that you don't rename stay as they are, such as `new.go`.

**2. Put a word in front of what you want checked.** `pure type` for structs, `checked func` for funcs. Then run `gocube build` and follow the errors. Here is the first one for `Append`:

```
can't prove that l.mu is ready to be locked. Say so with requires shared(l)
```

**3. Say who may use what.** Most methods of a type with a lock need one of two lines:

```go
// Called from outside. It takes the lock itself.
checked func (l *Log) Append(ctx context.Context, data []byte) (int, error)
	requires shared(l) && reads(data)

// The helper. The caller has the lock.
checked func (l *Log) append(ctx context.Context, data []byte) (int, error)
	preserves owns(l)
	requires reads(data)
```

This alone gives you: no data races, no forgotten unlocks, no index out of range, and no `panic` that can be reached.

**4. Say what holds between calls**, on the struct:

```go
pure type Log struct {
	maxSize int

	mu     sync.RWMutex
	first  int
	next   int
	events []Event
} requires 0 <= first && first <= next && next - first == len(events)
```

You may assume this after `Lock`, and have to prove it again before `Unlock`. In between it can be broken. Now `l.events[number-l.first]` is known to be in range.

**5. Say what a func does**, as far as you care:

```go
	ensures err != nil || result == old(l.next) && l.next == result + 1
	ensures err != nil || l.events == append(old(l.events), Event{Number: result, Data: data})
	ensures err == nil || l.next == old(l.next) && l.events == old(l.events)
```

## A proof about several calls is a func

It's never called. If it passes, it's true for every `l` and `data`. This is in `proofs_test.cube`, so it isn't even in your package:

```go
// What goes in comes out, and it's the same data.
checked func appendThenGet(ctx context.Context, l *Log, data []byte) (e Event, err error)
	preserves owns(l)
	requires reads(data)
	ensures err != nil || e.Data == data
{
	number, err := l.append(ctx, data)
	if err != nil {
		return Event{}, err
	}
	return l.get(ctx, number)
}
```

The checker only knows what the `ensures` of `append` and `get` say, not what is inside them. If such a proof fails, one of these usually says too little.

It uses `l.append` and not `l.Append`, because between two locked calls somebody else could call `Forget`.

## What the errors look like

Each of these is one change to `events.cube`.

Keep the caller's slice, `Data: data`:

```
events.cube:69:58: data is only borrowed, because the contract says reads(data), so it can't be kept or passed on as it is. Copy it first
```

Leave out the lock in `Get`:

```
events.cube:78:11: possible race: can't prove what Log.get requires: reads(l)
    l is shared, so lock l.mu first
```

Write `number > l.next` instead of `>=`:

```
events.cube:95:18: can't prove that this index is below the length
    need  (number - l.first) < len(l.events)
    know  0 <= l.first
          l.first <= l.next
          (l.next - l.first) == len(l.events)
          !((number < l.first || l.next < number))
```

**Read `need` first, then look for what is missing under `know`.** Here nothing rules out `number == l.next`. Then one of three things is wrong: the code, the contract, or the contract of something it calls. To find out how far the checker gets, put `assert` in front of the line:

```go
	assert number < l.next
```

It's erased, as are all contracts.

## The words

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `requires P` | the caller proves `P` | an argument `(h : P)` | none |
| `ensures P` | whoever calls it knows `P` | a result `{ r // P r }` | `asserts x is T` |
| `preserves P` | both | none | none |
| `invariant P` | true before each round | `invariants` with `mvcgen` | none |
| `assert P` | prove it here | `have : P := by omega` | `x satisfies T` |
| `requires` on a struct | true whenever nobody has it locked | a proof field in a `structure` | a branded type |
| `trusted func` | believe this | `axiom` | `declare function` |
| `panic("...")` | prove that this is never reached | `absurd` | `const x: never = y` |
| `old(x)` | `x` as it was before the call | none | none |

Results are called `result`, and `err` if the last one is an `error`. The second and third are `result2` and `result3`. If they have names of their own, use those.

## Slices

A slice in a proof is a value that never changes, so the checker makes sure that nobody can see one change.

| Contract | You may | You can't |
|---|---|---|
| none | read it and keep it | write to it |
| `requires reads(xs)` | read it | keep it, because the caller may change it later |
| `preserves owns(xs)` | also write `xs[i] = x` | keep it, or `append` to it |

A slice from `make` is yours until you put it somewhere. Then it's a value, and writing to it is an error. `append` only works as `xs = append(xs, x)`. If you do that to a field, nobody can take the slice out of that field, because the next `append` may write to memory that they share.

In a contract, `a == b` says that two slices have the same length and the same elements. A loop that compares them proves it with an `every`:

```go
checked func same(a, b []int) bool
	ensures result == (a == b)
{
	if len(a) != len(b) {
		return false
	}
	for i := range a
		invariant every(a, func(j, x int) bool { return i <= j || x == b[j] })
	{
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
```

## Switch

A `switch` on ordinary values works as in Go, with two limits: there's no `fallthrough`, and a `break` can't belong to the switch. If you switch on the result of a call, name it: `switch s := f(); s { ... }`.

The checker knows which cases came before. It also knows that a type with three constants can hold a fourth value, so a missing `default` is often what a proof trips over.

## A struct that points to other structs

```go
pure type Pages struct {
	mu     sync.RWMutex
	active *Page
	old    *Page
} requires owns(active) && (old == nil || owns(old))
```

Whoever owns a `Pages` owns its pages too. The same goes for `reads` and for the lock. It also says that they are two different pages.

## What you believe without proof

`trusted.cube` has everything that the proofs rely on and nobody checked:

```go
trusted type context.Context
trusted func (ctx context.Context) Err() error
	ensures err == nil || isDone(err)
trusted func errors.New(text string) error
	ensures err != nil
```

- **Take these from the documentation, and claim as little as you can.** A wrong one can make every proof worthless.
- The Go compiler does compare the signature with the real one.
- `trusted pure func` also promises the same answer each time, so contracts can use it.
- It also works for your own Go. That is how you do a large package one file at a time: trust the rest, and replace `trusted` by the real thing later.

You also believe the checker itself, `prove.go` and `linear.go` most of all. Nothing proves that they're right. They're tested with random programs that are run as well, to see that nothing is proved that turns out false.

## When something isn't supported

These need another way of writing it, or have to stay in an ordinary `.go` file behind a `trusted func`:

- channels, `select`, interfaces of your own, embedded structs and type assertions
- funcs of your own with `...` arguments. Trusted ones can end in `args ...any`, as `fmt.Errorf` does.
- `xs[i].Field = x`, and slices of slices such as `xs[1:3]`
- `atomic`, `sync.Once`, and a `WaitGroup` that is passed on
- a struct with a pointer to its own type, such as a linked list
- calling the same thing twice. `if ctx.Err() != nil { return ctx.Err() }` could return `nil`, as far as the checker knows. Write `if err := ctx.Err(); err != nil { return err }`.
- `int64`, `uint64`, floats, and bit operations

Not found: goroutines that wait for each other's locks in a circle, and anything that ordinary Go in the same package does to your fields.

[Lesson 14](LESSON-14.md) is about maps and numbers of other sizes.

## Tests

`realgo_test.go` has 50 programs that must pass and more than 90 that must be refused, most of them for a race, an alias or a broken promise. Then it writes random programs with slices, pointers and structs that own them, runs them with Go, and checks that nothing is proved about their results that isn't so. That found a real hole while this was made: a loop that changed a slice through a call was thought to leave it as it was. Another 800 random programs start goroutines that use parts of the same struct, and have to agree with a simple model of the rules.
