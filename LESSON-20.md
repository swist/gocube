# Lesson 20: many workers, and leaving early

```sh
go run . check examples/lesson20.cube
```

This is probably the most common way to use goroutines in Go. A few workers share one channel for their results, and the first error stops them all. [Go's own article on pipelines](https://go.dev/blog/pipelines) ends with it. Until now it was refused:

```go
pages := make(chan Page)
var wg sync.WaitGroup
for range workers {
	wg.Go(func() { fetchSome(ctx, todo, pages) })
}
go func() {
	wg.Wait()
	close(pages)
}()

total := 0
for p := range pages {
	if p.Err != nil {
		return 0, p.Err // the workers may still be sending
	}
	total += p.Size
}
```

Now it passes. There is `defer cancel()` at the top of `FetchAll`, and each worker sends like this:

```go
select {
case pages <- Page{url, size, err}:
case <-ctx.Done():
	return
}
```

The only contract is `requires sends(pages)` on `fetchSome`, as in [lesson 15](LESSON-15.md). It works for any number of workers, also for none.

A channel that you close does the same job as a context. `FirstAbove` in the example has `defer close(done)` instead of `defer cancel()`.

## Why it was hard

The checker asks who waits for whom, and looks for a circle. Here it found one:

1. `FetchAll` receives until `pages` is closed. Only after that, it cancels.
2. The goroutine that closes `pages` waits for the workers.
3. A worker may wait until `ctx` ends, which is up to `FetchAll`.

That circle is there, but nobody can get stuck in it. While `FetchAll` receives, a worker that waits in its `select` can send. So 1 and 3 can't both last.

With a single sender, the checker already saw that, because the same goroutine sends and closes. Now it also sees it through a `WaitGroup`: **whoever could send on a channel isn't stuck while somebody receives from it until it's closed.**

That has to be true of every goroutine in the group. Add one that can't send:

```go
wg.Go(func() { <-ctx.Done() })
```

and all of them hang, as soon as there is no error:

```
lesson20.cube:66:17: possible deadlock: these can all wait for each other
    FetchAll has to end ctx, but may be waiting on line 66 for something from pages
    the goroutine started on line 60 has to close pages, but may be waiting on line 61 for goroutines to end
    the goroutine started on line 59 has to end, but may be waiting on line 59 for the end of ctx
```

If a worker sends without the `select`, there is no circle, but nobody receives after an error:

```
lesson20.cube:57:18: possible deadlock: fetchSome, called here, waits until somebody receives from pages, and maybe nobody does
    FetchAll ends on line 67, and may leave something in pages by then. Receive until it's closed, [...] Or let the sender give up when a context ends, with a select, and call the cancel func of that on every way out
```

Nothing new to write, so there is no new notation:

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `requires sends(pages)` | the worker may send, but not close | none. A borrowed value, in languages that have those | none |
| `defer cancel()` | stops all workers, however you leave | none | `using`, with a `Disposable` that aborts an `AbortController` |

## The price

### 1. `FetchAll` returns before its workers do

"Nobody waits for ever" doesn't mean that they're gone when you return. A worker finishes the page that it's fetching, and only then sees that `ctx` has ended. If the next thing you do is to delete a file that they read, that's too early. No contract tells your callers.

If you want to wait, receive until the end after `cancel()`, as [`digest/`](digest) does. Then the caller waits for the slowest page.

### 2. Correct programs are refused

- **Taking one value, then `cancel()` and `wg.Wait()`** in the same func. Say in a goroutine what happens after `Wait`, as above.
- **A `WaitGroup` inside a worker**, if that waits for others that send. The checker looks through one group, not two.
- **A channel as a semaphore**, as in `sem <- 1` and later `<-sem`. Start a fixed number of workers instead.
- **A signal that isn't a `WaitGroup`**, such as a `finished` channel that each worker sends on when it's done. Nobody then knows that `pages` can be closed safely.
- **`errgroup`**, or a `WaitGroup` that another func gets.

### 3. One worker that is wrong spoils it for all

If the third of three workers has no way out, the error can be about line 66, although the mistake is on line 59. All lines of the circle are in the error, so read all of it.

### 4. Something is still only believed

- **`fetch` returns some time.** It's `trusted`, and so is that. If it hangs, cancelling doesn't help, unless it gets `ctx` too.
- **`select` is fair.** Go picks at random if several cases are ready, and all of this counts on it.
- **The checker.** These rules are new, and nobody has proved them.

## Does it work?

`TestHangsRandom` now writes programs with such workers too: some give up when a context ends, some don't, some never stop sending. Of 10,000 programs, 2,074 were accepted. Each ran six times, and none left a goroutine running. Of 609 that were refused, 507 did hang within two runs.

Then the rule was broken on purpose, in five ways. The tests noticed each of them. But the random programs noticed only one. The small ones that are written by hand, such as those in `sharing_test.go`, had to find the others.

One of the five led to an old mistake. This was accepted before, although the last goroutine waits for ever:

```go
for range 3 {
	q := 1
	x := make(chan int)
	wg.Go(func() { for range x { } })
	close(x)
}
out := make(chan int)
go func() { out <- 1 }()
```

The checker numbers what it knows. After the loop, `out` got the number that `x` had in there, so the goroutines that receive from `x` seemed to receive from `out`. Without `q`, the numbers are different, and it was refused. Now a goroutine from a loop only counts for channels that are older than the loop.

Read `members` and `meets` in `hangs.go`.
