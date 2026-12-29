# Lesson 17: programs that never hang

```sh
go run . check examples/lesson17.cube
go run . build ./digest && go test -race ./digest
```

Until now, a deadlocked program passed. Nothing false was proved about it, but it never gave you a result either. Now it's refused, and **there is nothing new to write for it**. What it costs is that some programs have to be built differently.

## Two questions

Everything that waits in Go waits for somebody else:

| Go | What has to happen |
|---|---|
| `<-ch`, `range ch` | somebody sends on `ch`, or closes it |
| `ch <- x` | somebody receives, unless there is room |
| `mu.Lock()` | whoever has it unlocks it |
| `wg.Wait()` | its goroutines end |

So for each of these, the checker asks two things.

### 1. Is there anybody?

```go
for x := range Double(Upto(n)) {
	if x > 10 {
		return x
	}
}
```

```
lesson17.cube:43:17: possible deadlock: Double, called here, waits until somebody receives from result of Double, and maybe nobody does
    First ends on line 45, and may leave something in result of Double by then. Receive until it's closed, ...
```

`First` has its answer, but the goroutine in `Double` still wants to send the next number, and will want that until the program ends. That is a goroutine leak, and it counts as hanging here.

The other direction is a `close` that is forgotten, maybe only in one branch.

### 2. Can they get there?

Whoever you wait for may be waiting too. Take the `go` in `Sum` away, so that it first sends everything and then receives:

```
lesson17.cube:27:8: possible deadlock: these can all wait for each other
    Sum has to receive from doubled, but may be waiting on line 27 for somebody to receive from todo
    the goroutine started on line 14 has to receive from todo, but may be waiting on line 17 for somebody to receive from doubled
```

Each line is an arrow: who has to do something, and what they may be waiting for first. **If everybody is stuck, following the arrows never ends, so somewhere they go around in a circle.** If there is no circle, somebody can always go on. That is the whole proof idea.

Locks are the same thing. `Sell` locks the stock and then the till. If `Refund` does it the other way around:

```
lesson17.cube:88:7: possible deadlock: these can all wait for each other
    Sell has a Stock locked, but may be waiting on line 88 to lock a Till
    Refund has a Till locked, but may be waiting on line 99 to lock a Stock
    always lock them in the same order
```

No test has to be unlucky enough to hit it. It's enough that both funcs are in the package.

### Why a channel isn't a circle by itself

A receiver waits for the sender, and the sender waits for the receiver. That looks like a circle, but both can't be stuck at once: if one is there to send and the other to receive, the value goes over. So those arrows are left out. All the others count.

## One result

This is the usual way to get one answer from a goroutine:

```go
answer := make(chan int, 1)
promise owed(answer) == 1
go func() { answer <- n * n }()
return <-answer
```

Nobody closes `answer`. The `promise` from [lesson 16](LESSON-16.md) says that one value comes, so receiving one is fine. And since there is room for all that is promised, the goroutine never waits, even if nobody wants the answer any more.

Without the `promise`, you'd have to close it and receive until the end.

## The price

### 1. You can't just stop

In lesson 15, `digest` returned at the first error and let its caller cancel the context. [Go's own article on pipelines](https://go.dev/blog/pipelines) does it like that too, and it's correct. It was refused when this lesson was written, so `digest` had to change:

```go
for f := range files { // to the end, also after an error, or a worker may wait for ever
	got++
	if f.Err != nil && failed == nil {
		failed = f.Err
		ctx.stop()
	}
	...
```

It still stops soon after the first error, because `stop` makes the workers skip the rest. But `SumAll` now waits for files that are being read at that moment, where it used to return at once.

The reason is that a worker in the old version was safe because of two things together: somebody receives, **or** the context gets cancelled. The checker needs one case of a `select` that is enough by itself. Since then, it has learned to look for who calls `cancel()`, so stopping early does work with one sender for each channel: see [lesson 19](LESSON-19.md). With several workers that send on one channel, as in `digest`, it works since [lesson 20](LESSON-20.md). `digest` still waits, so that nothing is running any more when it returns.

### 2. Correct programs are refused

- **Two locks of the same type at once.** There is one order for all structs of a type, so `Transfer(from, to *Account)` can't lock both. Locking them by number, which is what most Go does, is correct but can't be said yet.
- **A channel from a field, a slice or another channel.** Nobody knows who sends there. An exception is a field that a struct owns, as with `Question` in lesson 15.
- **A buffer only helps if there's a promise.** `make(chan int, 40)` with three sends is fine in Go, but somebody has to count to three.
- **A goroutine that receives a fixed number**, unless there's a promise about how many come.
- **`select { }`, and servers that run for ever on a channel that nobody closes.** Write that func in ordinary Go, and say `trusted`.
- **Waiting for a goroutine that needed your lock, but is done with it.** The checker doesn't follow in which order two goroutines get somewhere. If a goroutine locks something at any time, waiting for it with that lock is refused.

### 3. Errors are about lines that are far apart

Everything else in gocube goes one func at a time, by its contract. This looks at the whole package. So a new line in one func can cause an error in another, and nothing in a contract warns you.

The alternative is to write down for each func what it may wait for, and an order for all channels and locks. [Research tools do that](https://doi.org/10.1007/978-3-642-11957-6_22). It keeps funcs separate, but every signature gets longer.

### 4. Something is still only believed

- **Loops that never end** don't wait, so nothing here finds them. They're in [lesson 18](LESSON-18.md). A goroutine that gets no turn isn't found either.
- **Ordinary Go.** If it passes in a channel that it never closes, `for range in` waits for ever. A func that is checked only promises that it doesn't hang if whoever calls it does their part, and for checked callers that is checked too.
- **`trusted` funcs never wait**, as far as the checker knows. If one gives you a channel, it can say that something will come:

```go
trusted func time.After(d time.Duration) <-chan time.Time
	ensures arrives(result)
```

- **The checker.** These rules are new, and nobody has proved them.

## Does it work?

`TestHangsRandom` takes small programs that end, with goroutines, channels, a `WaitGroup` and two locks, and changes them at random: it moves a line, drops one, or puts one in an `if` or a goroutine. In a run over 18,000 of these:

- **3,981 were accepted. Each ran six times, and none left a goroutine waiting.**
- Of 600 that were refused, 513 did hang within two runs. The other 87 are correct, or only hang if they're unlucky.

The first version of this test had no func that sends on a channel it gets. So it missed a real hole, which has been closed since: if you called such a func without `go` and only received after that, it was accepted, and hung. **A random test only finds mistakes about what it can write.**

To see if the test would notice a mistake, six rules were taken out one at a time. For five of them, it found accepted programs that hang. It didn't notice the sixth, which is about a func or goroutine that never gets to its end.

Read `hangs.go`. `owes` lists what somebody still has to do, `wait` draws the arrows, and `problem` looks for circles.
