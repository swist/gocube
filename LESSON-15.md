# Lesson 15: channels, and what they cost

```sh
go run . check examples/lesson15.cube
go run . build ./digest && go test -race ./digest
```

[`digest/`](digest) computes the checksums of many files at once: one goroutine hands out paths, a few workers read files, and the results come back over a channel. It has the shape of the last program in [Go's article on pipelines](https://go.dev/blog/pipelines).

## Two rules

**A send hands over what a pointer points to.** From then on it belongs to whoever receives it:

```
digest.cube:77:4: possible race: can't prove that f may be written to here
    f was sent away on line 76, so whoever receives it may be using it
```

**Sending and closing need a right.** In Go, a send on a closed channel crashes the program, and so does a second `close`. Whoever makes a channel gets the right to close it, once. It can be lent to goroutines that only send. Leave out `wg.Wait()` before the `close`:

```
digest.cube:31:3: possible panic: can't close files here
    the goroutine started on line 28 may still send on files. Wait for it first
```

Receiving needs no right, unless somebody counts what comes. That is [lesson 16](LESSON-16.md).

## What you write

For most code, nothing. This has no contract at all:

```go
checked func Count(n int) <-chan int {
	out := make(chan int)
	go func() {
		defer close(out)
		for i := range n {
			out <- i
		}
	}()
	return out
}
```

A func that gets a channel to send on has to say so:

| Contract | Meaning | Closest in Rust | Closest in Lean | Closest in TypeScript |
|---|---|---|---|---|
| `requires sends(ch)` | it stays open until I return, and I only send | `&Sender<T>` | none | none |
| `requires owns(ch)` | nobody else can close it, and I may | the only `Sender<T>` | none | none |
| `out <- p` | `p` isn't mine any more | `tx.send(p)` | none | `worker.postMessage(p, [p])`, which checks it when it runs |
| `p, ok := <-in` | it's mine, if `ok` | `if let Ok(p) = rx.recv()` | none | `{ value, done } = await it.next()` |

What comes with a value goes by its type, so you never write it down for a channel:

| Type | What comes along |
|---|---|
| `chan *T` | `owns(p)` |
| `chan *T`, if `T` has a mutex | `shared(p)` |
| `chan T`, if `T` is a struct | what the `requires` of `T` says about memory |
| anything else | nothing, it's only a value |

The third one makes a reply channel work. Whoever receives a `*Question` may send on its `Reply`:

```go
pure type Question struct {
	N     int
	Reply chan int
} requires owns(Reply)
```

## The price

None of this is free. Each choice gives something up.

### 1. The promise is about each value, not about all of them

A channel's type can't say how many values come, in which order, or which were sent. So **`digest` isn't proved to return every file**. Make a worker send an empty `File` instead of the one it read, and the checker accepts it:

```go
case files <- &File{Path: path}: // forgets the checksum
```

Only the test in `digest_test.go` finds that. If a worker sends too little, `digest` returns an error, but it only notices when it runs. [Lesson 16](LESSON-16.md) proves how many come, for channels where that is known from the start. Compare lesson 11, where `ParallelSum` is proved equal to the simple version. There, each goroutine had its own memory, and the checker knew all of it. Through a channel, it forgets.

The other design describes the whole conversation: first a path, then an answer, and after that a close. Papers call it session types, or protocols. It can prove that nothing is lost. But then you write that protocol down for each channel, and prove at each send how far along you are. With several workers, whose order nobody knows, you also need a way to add up what each of them did.

### 2. A program that hangs is accepted

Take the `go` away from around `wg.Wait()` and `close(files)` in `digest`. Now nobody reads the results, so the workers wait for ever, and so does everyone else. **The checker accepts this**, and only the test finds it.

"If it returns, the result is right" and "it returns" are two different claims, and this only proves the first. The second needs an order on everything that can wait, for each program.

It does report two cases that can't be right, both a forgotten `close`: a `range` over a channel that only you could close, and a `Wait` for a goroutine that does that.

`digest` has the same problem in a place that's easy to miss. After an error, the workers still want to send, so `SumAll` has to cancel the context. It's ordinary Go, and nothing checks that it does.

### 3. Correct programs are refused

This is right, because `n` jobs are sent and `n` are received:

```go
go func() {
	defer close(out)
	for i := range n {
		out <- &Job{N: i}
	}
}()
for range n {
	job := <-out
	total += job.N
}
```

```
can't prove that nil may be read here
    this pointer is nil here
    the receive on line 13 gives nil if the channel is closed. To rule that out, use v, ok := <-ch and look at ok
```

A closed channel gives zero values, and the reason why it isn't closed yet is the count from the first point. So you write an `ok` that is always true, or you prove the count, as in [lesson 16](LESSON-16.md).

It's easy to be wrong about that, though. The same loop over `files` in `digest` would be a real bug: after a cancel, the workers stop early, `files` is closed, and the program crashes on a nil pointer.

These are also refused:

- **Sending a pointer and still reading it**, even if the receiver only reads too. Ownership goes over as a whole.
- **A pointer that says "I'm done with it" by coming back**, unless it does so over a channel or a `Wait`. A `done` channel without values tells the checker nothing about memory.
- **A func for any type `T` that sends a `T`.** It could be a pointer, and nobody would have handed over what it points to.

### 4. Something is still only believed

- **`trusted.cube`**: that `Done` gives a channel, and that `sumFile` has no surprises.
- **Ordinary Go in the same package.** If it sends a pointer and goes on using it, whoever receives that in checked code relies on something false.
- **The checker itself.** While channels were added, a mistake turned up that had been there since lesson 12. Inside a goroutine, a pointer found under a lock was taken to differ from everything that the code around it had held at the start. But that code may have put it there since. False claims could be proved that way. Now they can't, but nobody has proved that it was the last one.

### Two numbers

`TestChannelsRandom` writes random programs with goroutines, channels and several names for things, and runs them with Go's race detector. In one run of 200:

- **None of the 200 accepted programs raced or crashed.** But 101 of them never finished.
- Of 200 programs with a last statement that was refused, 47 raced or crashed. The others got lucky, hung before they got there, or were fine.

So "accepted" is worth a lot, but for races and crashes only. And "refused" often means "I can't tell".

## What it can do, and what it can't

- `make`, sends, receives, `range`, `close`, `defer close` and `select`, with `default` and `break`. No labels.
- Goroutines can be started in a loop, if what they share is only read or sent on. `Wait` may also be in a goroutine of its own, as in `digest`.
- **`requires sends(ch)` is a loan**, so a func that starts a goroutine with it has to wait for it. To hand the right on for good, use `owns(ch)`.
- A `nil` channel can be received from, for ever. Sending on one is refused.
- `len` and `cap` of a channel aren't supported, because the answer can be out of date at once.

Read `channels.go`. `send`, `closes` and `receive` are the three rules.
