# Lesson 14: maps, and numbers that wrap around

Lesson 13 could check a package with a lock and a slice. This one adds maps, `uint32` and friends, and `fmt.Errorf`. The example is [`stock/`](stock), which counts what is in a shop:

```sh
go install .
gocube build ./stock
go test -race ./stock
```

## Say what holds for every key

```go
pure type Stock struct {
	mu     sync.RWMutex
	counts map[string]int
} requires counts != nil && every(counts, func(item string, count int) bool { return 0 < count })
```

`every` is a promise about all keys and what they lead to. As in lesson 13, you may assume it after `Lock`, and have to prove it again before `Unlock`. It also works for slices, where the key is the index.

Here is `Take`, without the lock around it:

```go
checked func (s *Stock) take(item string, n int) error
	preserves owns(s)
	ensures err == nil || n <= 0 || old(s.counts)[item] < n
	ensures err != nil || s.counts[item] == old(s.counts)[item] - n
	ensures err != nil || delete(s.counts, item) == delete(old(s.counts), item)
	ensures err == nil || s.counts == old(s.counts)
{
	count := s.counts[item]
	if n <= 0 || count < n {
		return fmt.Errorf("can't take %d of %q, there are %d", n, item, count)
	}
	if count == n {
		delete(s.counts, item)
	} else {
		s.counts[item] = count - n
	}
	return nil
}
```

The four `ensures` say:

1. It only fails if `n` makes no sense, or if there are too few.
2. If it works, there are `n` fewer.
3. Everything else stayed as it was. **Without `item`, the maps before and after are the same map.** You'll use this line often.
4. If it fails, nothing changed.

In a contract, `delete(m, k)` and `put(m, k, v)` are values: the map that you'd get. `add` needs only one line, because it says exactly what the new map is:

```go
	ensures err != nil || 0 < n && s.counts == put(old(s.counts), item, old(s.counts)[item] + n)
```

## Use it

This is in `proofs_test.cube`, and is never called:

```go
// What you just added can always be taken again, and then nothing has changed.
checked func addThenTake(s *Stock, item string, n int) error
	preserves owns(s)
	ensures s.counts == old(s.counts)
{
	if err := s.add(item, n); err != nil {
		return err
	}
	if err := s.take(item, n); err != nil {
		panic("there are enough")
	}
	return nil
}
```

Two things are proved here. The `panic` can't be reached, so `take` can't fail after `add`. And the map is the same as before, also if the item wasn't there at first. That is only true because `take` deletes an item when none are left, and because the struct promises that no count is 0.

## What it finds

Each of these is one change to `stock.cube`.

Always write `s.counts[item] = count - n`, and never delete:

```
stock.cube:77:9: can't prove what is ensured here, as Stock requires
    need  every(put(s.counts, item, …s.counts[item] - n…), func(item', count') { return 0 < count' })
    know  !((n <= 0 || …s.counts[item] < n…))
```

What is known allows `s.counts[item] == n`, and then the new count is 0.

Leave out `count+n < count` in `add`. The error is much the same, but the reason is that the sum may be too big for an `int` and become negative.

Forget to make the map, with `return &Stock{}`:

```
stock.cube:18:9: can't prove what Stock requires
    need  false
```

Pick a shelf with `int(int32(hash)) % len(shelves)`:

```
stock.cube:106:17: can't prove that this index isn't negative
    need  0 <= (int32(hash) % len(shelves))
```

Half of all hashes are negative as an `int32`, and in Go `-5 % 3` is `-2`.

## The words

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `every(m, func(k K, v V) bool { return P })` | `P` for all keys | `∀ k v, m[k]? = some v → P` | `Record<string, Positive>`, with a branded type |
| `put(m, k, v)` in a contract | `m` after `m[k] = v` | `m.insert k v` | `{ ...m, [k]: v }` |
| `delete(m, k)` in a contract | `m` without `k` | `m.erase k` | `const { [k]: _, ...rest } = m` |
| `m == n` in a contract | the same keys, with the same values | `m ~m n` | none |
| `v, ok := m[k]` | is it there? | `match m[k]? with` | `m[k]` with `noUncheckedIndexedAccess` |
| `m[k]` | the zero value if it isn't | `m.getD k 0` | `m[k] ?? 0` |
| `uint32(x)` | keeps the last 32 bits | `x.toUInt32` | `x >>> 0` |
| `args ...any` in a `trusted func` | anything goes | none | `...args: unknown[]` |

## Who has the map?

A map is shared by everyone who has it, like the memory of a slice, so the rules are the same.

| Contract | You may | You can't |
|---|---|---|
| none | read it and keep it | write to it |
| `requires reads(m)` | read it | keep it, because the caller may change it later |
| `preserves owns(m)` | also write `m[k] = v` and `delete(m, k)` | keep it |

- A map that you made is yours until you put it somewhere.
- If something writes to the map in a field, nobody can take the map out of that field. Copy what you need.
- **Writing to a map needs a proof that it isn't nil**, because Go panics otherwise. Reading never does.

`for k, v := range m` gives you some key that is in the map, with its value. In which order, and that you have seen all of them, isn't known.

## Numbers

`uint`, `int8` to `int32`, `uint8` to `uint32` and conversions between them do what Go does, including when a number is too big and wraps around. Nothing is an error by itself: only what you ask for, such as an index in range, has to be proved.

`int64` and `uint64` aren't supported, because an `int` can have 32 bits and the checker makes sure that proofs hold for both sizes.

## When something isn't supported

The list in [lesson 13](LESSON-13.md) still holds, without maps and `...` arguments of trusted funcs. For maps:

- `m[k] = append(m[k], x)`, and maps in maps
- keys that are floats, arrays or interfaces, and structs with those in them
- a loop over a map in a `pure func`, since the order could change the answer
- `clear` and the `maps` package
- a proof that needs all keys to have been seen, such as a sum

## Tests

`maps_test.go` has more than 75 programs that must pass, and more than 105 that must be refused. It also writes random programs with maps and numbers of all sizes, runs them with Go, and checks that nothing is proved about their results that isn't so.
