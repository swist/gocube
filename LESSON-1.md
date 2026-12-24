# Lesson 1: equality is a function

You need Go installed (1.27 is what I used). From this folder:

```sh
go run . check examples/lesson1.cube       # check the proofs
mkdir -p out && go run . erase examples/lesson1.cube > out/main.go
go run out/main.go                         # MERRY CHRISTMAS 2026
```

## From Lean to cubical

In Lean, `a = b` is an inductive type with one constructor, `rfl`. You use an equality by matching on it. That works well until you want two functions to be equal because at each input there is a proof that their results are equal: `rfl` can't prove that, so Lean derives `funext` from an axiom (`Quot.sound`).

Cubical type theory changes what an equality *is*. It adds an `Interval` with two known points, `0` and `1`. A proof that `start` equals `end` is a function out of it, and its type `Path(A, start, end)` says where it must be at each end: `start` at `0`, and `end` at `1`.

The simplest one proves that `x` equals itself, so `start` and `end` are both `x`:

```go
proof Stay[A any](x A) Path(A, x, x) {
	return func(along Interval) A { return x }
}
```

The checker puts `0` and then `1` in place of `along` in the body, and compares:

| `along` | the body gives | the type wants |
|---|---|---|
| `0` | `x` | `x`, the start |
| `1` | `x` | `x`, the end |

The body ignores `along`, so this path never moves:

```
0 ----------- 1
x      x      x
```

Now claim more with the same body. `AllEqual` in `examples/wrong.cube` says that any two values are equal:

```go
proof AllEqual[A any](x, y A) Path(A, x, y) {
	return func(along Interval) A { return x }
}
```

It starts at `x` as it should, but it's still at `x` when it should have reached `y`:

```
$ go run . check examples/wrong.cube
examples/wrong.cube:8:9: this path ends in the wrong place at along = 1
    have  x
    want  y
```

In Lean, that's trying to prove `x = y` with `rfl`. To get to a different `y`, you need something that takes you there, such as a path you were given.

You can't inspect `along` either. There is no `if along == 0`. So a path can't jump from one value to another, and an equality can't be faked.

| Lean | Here | Closest in TypeScript |
|---|---|---|
| `a = b` | `Path(A, a, b)` | `Equal<A, B>`, but only between types |
| `rfl` | `Stay`: `func(along Interval) A { return a }` | `const same: Equal<A, A> = true` |
| `congrArg f p` | `ApplyToPath`: `func(along Interval) B { return f(p(along)) }` | none: `Equal<A, B>` doesn't give you `Equal<F<A>, F<B>>` |
| `(x : A) → B x` | `func(x A) B(x)` | `<X extends A>(x: X) => B<X>`, which depends on the type of `x`, not its value |
| `Type` | `any` | none: `<A>` takes a type, but a type isn't a value. TypeScript's `any` is something else, it turns checking off |

TypeScript has no built-in `Equal`. This is the usual trick:

```ts
type Equal<A, B> =
  (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false
```

It answers `true` or `false` for types that `tsc` can already see. It isn't evidence that you can pass around and use, and that's what a path adds.

In TypeScript types compute, but the values of a running program can't appear in them. Here types and values share one grammar, so `Path(A, f(x), y)` is a type that mentions the running code.

## The payoff: function extensionality

Papers call this `funext`.

```go
proof PathFromPoints[A, B any](f, g func(A) B, atEach func(x A) Path(B, f(x), g(x))) Path(func(A) B, f, g) {
	return func(along Interval) func(A) B {
		return func(x A) B { return atEach(x)(along) }
	}
}
```

`atEach` is a witness, not just a promise that the results match: at each `x` it hands you a curve from `f(x)` to `g(x)`. It takes `x`, then `along`. The goal takes `along`, then `x`. The proof swaps two arguments, and no axiom is involved.

## How the checker does it

There are three pieces worth reading, in this order.

1. **`checkFunc`, case `VPath`, in `check.go`.** To check a lambda against `Path(A, L, R)`, check its body with `along` unknown. Then evaluate the body at `0` and compare with `L`, and at `1` and compare with `R`. This is the only new typing rule for building paths.
2. **`eval`, case `TPApp`, in `core.go`.** If `p` is an unknown path from `L` to `R`, then `p(0)` is `L` and `p(1)` is `R`. This is the only new computation rule.
3. **`equal`, in `core.go`.** This is what Lean calls definitional equality. To compare two functions, apply both to a fresh variable and compare the results. Paths are functions here, so they get the same rule for free.

Everything else is an ordinary small dependent type checker.

## Your turn

1. `examples/exercise1.cube` is the converse of `PathFromPoints`, with a wrong body. Fix it. It takes a few characters.
2. Now try symmetry: from `p Path(A, x, y)`, build `Path(A, y, x)`. You will get stuck, and that is the point. You need `p` run backwards, but the interval has no "1 minus along". Some systems add that operation (Cubical Agda does). Rattle's prover, AnTT, leaves it out, and so do we. Lesson 2 supplies what is missing.

## What this does and doesn't prove about Go

`pure` functions are checked as mathematics, then compiled unchanged. In this lesson they only contain a `return`, function literals and calls to earlier `pure` functions, with type arguments written out. Recursion isn't allowed, so they always terminate.

The theorems assume the functions you pass in are well behaved. If `f` prints, panics or is `nil`, Go can tell apart two programs the checker calls equal. Closing that gap is what makes verifying real Go hard.

The checker is a teaching tool. It has tests for false claims it must reject, but nobody has proved it sound.

## Roadmap

1. **Paths** (this lesson).
2. **Transport.** Move a value between equal types. This is Lean's `▸`, and it gives symmetry and transitivity.
3. **Safety.** Branching, contracts and a small arithmetic prover, enough to show that an index function never panics.
4. **Loops**, with invariants you write.
5. **Composition, and types with paths in them.** Joining paths, proofs by induction, and a bag type that has no order.
6. **Univalence.** Equivalent types are equal, so you can prove something about a simple version of some code and carry the proof to a fast one.
7. **Packages.** `.cube` files next to your ordinary Go files.
8. **Editor.** Colours, errors, hover and go to definition in VS Code.

Lessons 3 and 4 are about safety. If you're here for the type theory, go from 2 to 5.
