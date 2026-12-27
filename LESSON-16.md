# Lesson 16: counting what goes through a channel

```sh
go run . check examples/lesson16.cube
```

In lesson 15, nothing was known about how many values come. Now a channel can have a promise about that. **It's all erased**: the Go has an ordinary channel, and nothing counts when it runs.

## The idea

A promise starts two counts at the same number, one at each end:

```go
out := make(chan int)
promise owed(out) == len(nums)
```

- **`owed(out)`** is how many still have to be sent. Each send takes one off, and `close(out)` needs it to be 0.
- **`coming(out)`** is how many are still to be received. Each receive takes one off. If you find the channel closed, it's 0.

The second one follows from the first: at `close`, all were sent, and a closed channel that is empty has given all of them away. But that only works for whoever receives everything. So the receiving end now has an owner too, written `owns(<-out)`.

## What a caller sees

```go
checked func Squares(nums []int, workers int) <-chan *Job
	requires 1 <= workers
	ensures owns(<-result) && coming(result) == len(nums)
```

With that, this needs no `ok`, which lesson 15 refused:

```go
jobs := Squares(nums, 3)
for i := range nums
	invariant coming(jobs) == len(nums) - i
{
	job := <-jobs
	sum += job.Square
}
```

And a loop until the channel is closed has seen exactly `len(nums)` of them:

```go
got := 0
for range jobs
	invariant got + coming(jobs) == len(nums)
{
	got++
}
return got // ensures result == len(nums)
```

| Contract | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `promise owed(ch) == n` | exactly `n` are sent before it's closed | none | none |
| `owns(ch) && owed(ch) == n` | I have to send `n` more, then I may close it | a goal that is left | none |
| `owns(<-ch) && coming(ch) == n` | `n` more come, and all of them to me | `Vector α n`, but over time | `[A, B]` for a fixed number, never for `n` |
| `sends(ch)`, `receives(ch)` | a loan: others may do it too | none | none |
| `drained(ch)` | it's closed and empty | none | `done === true` |

## Several workers

`Squares` starts any number of workers. None of them knows how many jobs it gets. So each says something else: **I send one for each that I receive.**

```go
for range workers
	invariant owed(out) == coming(todo)
{
	wg.Go(func() {
		for n := range todo
			invariant owed(out) == coming(todo)
		{
			out <- &Job{N: n, Square: n * n}
		}
	})
}
go func() {
	wg.Wait()
	close(out)
}()
```

Each goroutine counts by itself, from what was there when it started. Whoever starts it takes off right away what it will have done at the end. That number isn't known, but it's the same for both channels. After `Wait`, everything adds up: `todo` is closed and empty, so `coming(todo)` is 0, and so is `owed(out)`.

A worker that skips something doesn't get through:

```
lesson16.cube:38:15: can't prove that a round of the loop keeps this invariant
    need  (owed(out) in the loop) == ((owed(out) in the loop) - 1)
    ...
          !(0 < n)
```

Without `requires 1 <= workers`, there may be nobody to do the work:

```
lesson16.cube:45:3: can't prove that out has got all that was promised before it's closed here
    need  owed(out) == 0
    know  owed(out) == coming(todo), but not that nothing more is coming
    that takes at least one goroutine that surely starts, only ends when todo is closed, and is waited for here
```

## The price

### 1. It counts, and doesn't look

A worker that sends `&Job{}` for each number passes. All `n` come, and all are empty. **"n came back" isn't "the right n came back".** For that, a promise would have to say which values were sent, and with several workers also that the order doesn't matter.

For a part of it you don't need channels: what the `requires` of `Job` says is true for each one that you receive. With `requires Square == N * N`, an empty job is still fine, but a wrong square isn't.

### 2. It may still never end

The promise says how many were sent **if** the channel is closed. A sender that stops too early, and never closes it, is accepted. Then the receiver waits for ever, and no line after that runs. Nothing false was proved, but you don't have your result either.

### 3. More to write

`Squares` has 35 lines, and 7 of them are only for the count: two promises, three invariants and two lines of contract. Without a promise, a channel works as in lesson 15, and needs none of this.

### 4. Correct programs are refused

- **A channel with a promise can't go into a struct, a slice or another channel.** Somebody could take it out there and receive, and then your count would be wrong.
- **A func that only gets `<-chan T` can't have it either.** It has to say `receives(ch)` or `owns(<-ch)`. So this spreads to the funcs that you call.
- **The number has to be known when the channel is made.** A search that sends what it finds has none.
- **Stopping early breaks the promise.** That is why `digest` has none: if the context is cancelled, not all files come.
- A receive of one more than `n` isn't known to find the channel closed.

## When you can't promise: count for real

In `digest`, the count is an ordinary variable:

```go
got++
...
if got != len(paths) { // no promise says that they all come, because ctx may stop it
	return nil, fmt.Errorf("%d of %d files went missing", len(paths)-got, len(paths))
}
```

That works in any Go. It needs no wrapper around the channel, because only the receiver has to count.

| | A promise | An `if` when it runs |
|---|---|---|
| A worker loses a value | the build fails | the caller gets an error |
| Known for | every run | the runs that happen |
| Cost | invariants | one int, and an error that somebody has to handle |
| Stopping early | not possible | fine |
| Everybody waits for ever | not noticed | not noticed |

## What is still only believed

The same as in lesson 15: `trusted`, ordinary Go in the same package, and the checker. The rules for the counts are new, and nobody has proved them. `TestCountsRandom` writes random pipelines and runs them. Of 500 that were accepted, none crashed, raced or counted wrong, and 179 never finished. Leaving out the check at `close` made it fail at once. Three other rules could be left out one at a time without the random programs noticing. For those, only the cases in `TestCountsReject` say that they are needed.

Read `counts.go`. `promises`, `allSent` and `empty` are the three rules, and `endings` is about the workers.
