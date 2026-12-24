# Lesson 5: boxes, induction, and types with paths in them

```sh
go run . check examples/lesson5.cube
mkdir -p out && go run . erase examples/lesson5.cube > out/main.go
go run out/main.go
```

The names are longer than in papers. The usual ones are in the table at the end.

## Closing a box

You have a path from `x` to `y` and one from `y` to `z`. To join them, draw three sides of a square. The fourth side is the answer:

```
    x - - - - - z       the lid, at up = 1: this is the result
    |           |
  x |           | yToZ(up)
    |           |
    x --------- y       the cap, at up = 0: xToY(along)
along = 0   along = 1
```

```go
proof Join[A any](x, y, z A, xToY Path(A, x, y), yToZ Path(A, y, z)) Path(A, x, z) {
	return func(along Interval) A {
		return CloseBox(A, 0, 1, xToY(along),
			When(along == 0, func(up Interval) A { return x }),
			When(along == 1, func(up Interval) A { return yToZ(up) }))
	}
}
```

`CloseBox(type, from, to, cap, walls...)` needs each wall to stand on the cap, and walls to agree where they meet. That is all the checker verifies.

`Reverse` is another choice of walls: the cap stands still at `x`, and the left wall climbs `xToY`.

`to` can be a variable. Stopping at `k` instead of `1` gives the inside of the square, and that inside is a proof too. `JoinStay` uses it to show that joining a path to one that stands still gives the same path. It's a path between paths.

## Induction is recursion

```go
proof PlusZero(a Nat) Path(Nat, Plus(a, Zero()), a) {
	switch a {
	case Zero():
		return Stay[Nat](Zero())
	case Succ(n):
		return func(along Interval) Nat { return Succ(PlusZero(n)(along)) }
	}
}
```

In Lean you'd write `induction a`, and get a hypothesis called `ih`. Here `PlusZero(n)` is that hypothesis. A function may call itself only on a field that the switch took out, so it always ends.

`PlusComm`, which says `a + b = b + a`, joins two steps: the hypothesis under `Succ`, then `PlusSucc` reversed.

## A type with a path in it

```go
data Bag[A any] {
	Empty()
	Add(x A, rest Bag[A])
	Swap(x, y A, rest Bag[A]) Path(Bag[A], Add(x, Add(y, rest)), Add(y, Add(x, rest)))
}
```

`Swap` isn't an operation. It *declares* that two bags are equal. This is a higher inductive type: a type given by its values and by the paths between them. Lean has quotients for this. Here it's one more constructor.

A function out of `Bag` has to say where it sends that path:

```go
pure func Sum(b Bag[int]) int {
	switch b {
	case Empty():
		return 0
	case Add(x, rest):
		return x + Sum(rest)
	case Swap(x, y, rest)(along):
		return ByArithmetic(x+(y+Sum(rest)), y+(x+Sum(rest)))(along)
	}
}
```

The last case must start at the sum of one bag and end at the sum of the other. Here that is `x + (y + s) = y + (x + s)`, and `ByArithmetic` is a path between ints that `+` and `-` make equal, like Lean's `ring`.

`examples/unordered.cube` tries to return the first element of a bag, and can't:

```
this function doesn't respect Swap: at along = 1, this case and the value there disagree
    this case  x
    the value  y
```

So no checked function can tell two orders apart. `NobodyCanTell` proves that for every function at once, including ones nobody has written.

## What Go sees

`Nat` and `Bag` become structs, and `switch` becomes a switch on a tag. The `Swap` constructor and its cases are gone. While a program runs, nothing is ever part way along a path, so that case could never be reached. You get the guarantee and pay nothing for it.

Ordinary Go in the same package can still read the struct's fields, and see the order. The guarantee covers checked code.

## How the checker does it

- **`compose` in `comp.go`** computes `CloseBox` from the shape of the type. For functions it closes one box per argument. For paths it adds two walls that hold the ends still.
- **`coePath` in `comp.go`** is `Transport` on a path, which lesson 2 left out. Sliding the ends of a path is a box whose walls are what the ends do.
- **`where` in `comp.go`** checks a wall. It puts `0` or `1` in place of the dimension everywhere, and checks the wall in that world.
- **`respects` in `comp.go`** compares a path case with the values at its ends.
- **`elim` in `core.go`** runs a switch.

## Limits

- A recursive call can only change the value being switched on, and proofs can't contain loops.
- A data type's own recursive fields must be exactly that type, so a tree with a slice of children doesn't work.
- As before, there are tests for false proofs that must be refused, and no proof that the checker is sound.

## Your turn

`examples/exercise5.cube` has two:

1. `Corner`: two paths out of the same point, make one between their ends. The cap is right, and both walls need changing.
2. `Size`: say where the number of elements sends a swap.

## Next

Univalence: two types that convert back and forth without loss are equal, and transport along that equality runs the conversion. It's what gives the second path from `bool` to `bool`, the one that flips. It also lets the circle prove something: how many times a loop goes round.

## Names

| Here | In papers | Lean | Closest in TypeScript |
|---|---|---|---|
| `Interval` | `I` or `𝕀` | | none |
| `Transport` | `coe`, `transp` | `▸`, `cast` | `a as unknown as B`, but nothing checks it |
| `CloseBox` | `hcom`, `hcomp` | | none |
| `Stay` | `refl` | `rfl` | `const same: Equal<A, A> = true` |
| `Reverse` | `sym`, `p⁻¹` | `Eq.symm` | none, `tsc` works out each concrete pair again |
| `Join` | `trans`, `p ∙ q` | `Eq.trans` | none, `tsc` works out each concrete pair again |
| `ApplyToPath` | `ap`, `cong` | `congrArg` | none, `tsc` works out each concrete pair again |
| `PathAtPoint` | `happly` | `congrFun` | none, functions can't be compared by what they return |
| `PathFromPoints` | `funext` | `funext` | none, for the same reason |
| `data` with paths | higher inductive type | `Quot` | a tagged union, without the paths |

`Equal` is the trick from lesson 1. It compares types, never values.
