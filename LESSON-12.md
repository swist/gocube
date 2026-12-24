# Lesson 12: locks

```sh
go run . check examples/lesson12.cube
```

Goroutines in lesson 11 could only split up the work. With a mutex they can share.

## A mutex guards the other fields

```go
pure type Stock struct {
	mu   sync.Mutex
	Left int
	Sold int
} requires 0 <= Left && 0 <= Sold
```

There is nothing new to write here. If a struct has a `sync.Mutex`, you need it to use the other fields:

```
22:9: possible race: can't prove that s may be read here
    s is shared, so lock s.mu first
```

| Go | What happens to ownership |
|---|---|
| `s.mu.Lock()` | you get `owns(s)` |
| `s.mu.Unlock()` | you give it back |
| `defer s.mu.Unlock()` | you give it back at every `return` |

After `Lock`, you know nothing about the values, because others may have changed them. You only know what the struct requires. That is why `Sell` can't sell more than there is: every assignment has to keep `0 <= Left`.

## shared(s) and owns(s)

| Contract | Meaning | Closest in Rust | Closest in Lean | Closest in TypeScript |
|---|---|---|---|---|
| `requires shared(s)` | I may lock it, so you mustn't have it locked | `&Mutex<Stock>` | none | none |
| `preserves owns(s)` | you have it locked, and still do afterwards | `&mut Stock`, from the guard | none | none |

`shared(s)` is an ordinary fact, unlike `owns(s)`. You can use it as often as you like, so any number of goroutines can have it. A new struct with a mutex is shared from the start.

## Forgotten and repeated locks

A path that forgets to unlock is an error:

```
21:10: acc.mu is still locked here, since it was locked on line 19. Nobody else can ever lock it again
```

So is locking twice, also when the second lock is inside another function. In Go that hangs forever:

```
24:10: possible deadlock: Left may lock s.mu, which is already locked here, since it was locked on line 22
```

It also finds a `Wait` for a goroutine that needs a lock you're holding.

**It doesn't find all deadlocks.** If one goroutine locks `a` and then `b`, and another locks `b` and then `a`, both can hang. Ruling that out needs an order on locks.

## Tests

1,500 random programs with goroutines, two mutexes and several names for them are compared with a simple model of the rules. The 608 that are accepted were also run 20 times each under Go's race detector, which found nothing, and none of them hung.

## Limits

- **One mutex per struct, and it guards every other field.** A field that never changes needs the lock too. `RWMutex` isn't supported.
- **What the struct requires must hold after every assignment**, not only at `Unlock`. Changing two fields that depend on each other may need another order.
- **Nothing is known about how a value changes over time.** You can't prove yet that two goroutines that each add 1 add 2 together.
- **`defer` only works for `Unlock`**, and not inside a loop.
- **Ordinary Go can still use the fields without the lock**, in the same package. Keep them lower case.

## Your turn

`examples/exercise10.cube`: the checker finds two bugs in `Withdraw`, one after the other. Fix both.
