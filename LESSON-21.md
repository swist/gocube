# Lesson 21: the Go that everybody writes

```sh
go run . check examples/lesson21.cube
```

Until now, a `.cube` file could hold a lot about goroutines and very little of everything else. No floats, no `const`, no `s[1:3]`, no `fallthrough`. The programs of [A Tour of Go](https://go.dev/tour) are a good test for that. Put `checked` before every func, and see what is refused. At first that was all 94 of them. This lesson is about the 45 that pass now. They are in [`tour/`](tour), and three small edits were needed.

| Go | What the checker knows about it |
|---|---|
| `const`, `iota` | the exact value, however large |
| `float64`, `float32`, `complex128` | rounds as Go does, knows about NaN |
| `& \| ^ &^ << >>` | the value for constants, and bounds: `h & 15` is at most 15 |
| `int64`, `uint64` | wrap around at 64 bits |
| strings | length, single bytes, `s[i:j]`, `range`, `[]byte(s)` |
| `xs[i:j]` | length and elements, as a value that nobody changes |
| `var`, `x, y = y, x`, `a.X, a.Y = f()` | |
| `switch` with `break` and `fallthrough`, labels | |
| `defer` of anything | runs last to first, and may change named results |
| package variables | their value, if nobody ever assigns to them |
| `fmt`, `errors`, `math`, `strings`, `strconv`, `time` | short contracts that come with gocube |

You no longer have to say what you believe about `fmt.Println`. Just import it. Those contracts are in [`std/`](std), and your own `trusted func` wins if there is one.

## Package variables

```go
pure var ErrEmpty = errors.New("empty")
```

`pure` promises that nobody changes it. gocube looks through all `.go` and `.cube` files of the package for an assignment, a `&` or a call that could:

```
t.cube:1:10: Primes is a pure var, so nothing may change it
```

So a checked func can rely on `Primes[3]` being 7.

## Floats

```go
checked func Clamp(x, low, high float64) float64
	requires low <= high
	ensures low <= result && result <= high
```

The usual mistake here is NaN, which isn't below `low` and isn't above `high`. If you only test for those two and return `x` at the end, the second `ensures` is refused, because `!(x > high)` doesn't mean that `x <= high`.

In a contract, `==` between floats means the same value. So NaN is NaN there, and 0 isn't -0. In the code, `==` is Go's. To say in a contract that something isn't NaN, write `x <= x`.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `pure var X = v` | `X` is always `v` | `def X := v` | `const X = v as const` |
| `ensures result == x` on a float | the same value, so NaN counts | `result = x` | `Object.is(result, x)` |
| `x == y` in code | Go's comparison, false for NaN | `x == y` on `Float` | `x === y` |

## The price

### 1. What you have to write

- **A reason for some loops to end.** `for sum < 1000 { sum += sum }` needs `invariant 0 < sum`. If `sum` were 0, it would never stop.
- **`float64(x*x) + float64(y*y)`**, in a `pure` func or func literal. [Go may leave out the rounding](https://go.dev/ref/spec#Floating_point_operators) of a product that you add to, and does so on some machines and not on others. A pure func has to give the same answer everywhere, and `float64(...)` makes sure of that. In other checked funcs you can leave it out, but then nothing is known about the sum.

### 2. Correct code is refused

- **`xs[i:j]` with `j` beyond the length.** Go allows it up to the capacity.
- **Changing `xs` while part of it is in use.** `ys := xs[1:3]` is a value here, and `xs[1] = 0` would change it.
- **Changing what a deferred call gets**, if that is a slice, a map or a pointer.
- **Newton's method.** Nobody proved that it always settles, so the loop also counts to 100.
- **A `pure var` that is set in `init`.**

### 3. Some of it needs 64 bits

An `int` has 32 bits on some machines, so everything is proved for both sizes. That doesn't work well with an `int64`. If a package uses `int64`, `uint64` or `time.Duration`, it's only proved for 64 bits. The generated Go then doesn't compile for the others.

### 4. What isn't proved

- **How close a float is.** The checker knows what `0.1 + 0.2` is, but not that `Sqrt(x)` squared is about `x`.
- **Most facts about bits.** `x & 7 <= 7` is known. That `x & (x - 1) == 0` means a power of two isn't.
- **What `Println` prints.**

### 5. What is trusted

- **The contracts in `std/`.** A test compiles them against Go's library, so the types are right. What they ensure was written by hand.
- **Other packages.** They can assign to an exported `pure var`, and nobody looks there.

## Does it work?

`TestBasicsRandom` writes random programs with all of this, runs them with Go, and asks for the result. In 100 programs it could prove 85 of 100 values, and it never proved a wrong one.
