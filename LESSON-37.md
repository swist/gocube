# Lesson 37: Conversions that Go can run

```sh
go run . erase examples/lesson37.cube
```

In [lesson 6](LESSON-6.md) a lossless conversion was a path between two types, and `Transport` along it ran the conversion. But only the checker ran it. Go saw nothing.

Now `Transport` also works in a `pure func`, and there it becomes Go code.

## The example

The settings of some program have three versions. `V1` says `Paused bool`, `V2` has a `State` instead, and `V3` counts the replicas above the first one.

You write each step by hand, both ways, and prove that nothing is lost:

```go
pure func V1ToV2(old V1) V2 { ... }
pure func V2ToV1(new V2) V1 { ... }

proof V1Survives(old V1) V2ToV1(V1ToV2(old)) == old { ... }
proof V2Survives(new V2) V1ToV2(V2ToV1(new)) == new { ... }

proof V1IsV2() Path(any, V1, V2) {
	return PathFromConversion(V1, V2, V1ToV2, V2ToV1, V1Survives, V2Survives)
}
```

`V2IsV3` is made in the same way, and `V1IsV3` joins the two.

## What Go gets

Everything else is worked out from the type.

A whole list:

```go
pure func Upgrade(all []V1) []V3 {
	return Transport(func(along Interval) any { return []V1IsV3()(along) }, 0, 1, all)
}
```

```go
func Upgrade(all []V1) []V3 {
	return Build(len(all), func(i int) V3 { return V2ToV3(V1ToV2(all[i])) })
}
```

It's one loop for both steps. From 1 to 0 instead of from 0 to 1, and you get `Downgrade`, which calls `V2ToV1(V3ToV2(all[i]))`.

A function that only knows `V1`, for use on a `V3`:

```go
pure func TogglePauseV3() func(V3) V3 {
	return Transport(func(along Interval) any { return func(V1IsV3()(along)) V1IsV3()(along) }, 0, 1, TogglePause)
}
```

```go
func TogglePauseV3() func(V3) V3 {
	return func(a V3) V3 { return V2ToV3(V1ToV2(TogglePause(V2ToV1(V3ToV2(a))))) }
}
```

The proofs are gone.

## Is it worth it?

For one conversion, no. Go calls `V1ToV2(x)`, which you wrote yourself. You gain when types are built from other types, and when there are proofs to bring along:

- **`NothingLost`** says that `Downgrade(Upgrade(all))` is `all`. The proof is one line. `ThereAndBack` proves it once for every path, so there's no induction over the list.
- **`ToggleTwiceV3`** says that toggling a `V3` twice does nothing. It moves the proof about `V1` along the path, and never looks inside a `V3`.

Both are about the functions that Go runs, not about copies of them.

## Which types work

| Type | What Go does |
|---|---|
| the same all the way | nothing |
| a `PathFromConversion` | calls `there`, or `back` in the other direction |
| two paths joined, or one reversed | one call after the other, or the other direction |
| `[]T` | one loop |
| `func(A) B` | converts what goes in one way, and what comes out the other way |
| a struct with type parameters, such as `Pair[A, B]` | each field |

## What is refused

**A new field.** `examples/newfield.cube` adds a `Zone` to `V3`. Go from `V4` to `V3` and back, and `Zone` is empty:

```
examples/newfield.cube:167:62: type mismatch
    have  Path(V4, new, new)
    want  Path(V4, V4{Extra: new.Extra, State: new.State, Zone: ""}, new)
```

Real upgrades often look like this. [Lesson 38](LESSON-38.md) gives the new field a place to go, and then it works.

**A path that comes in as an argument.** Paths are erased, so when the program runs there's nothing to call:

```go
pure func Convert[aToB Path(any, V1, V2)](x V1) V2 {
	return Transport(func(i Interval) any { return aToB(i) }, 0, 1, x)
}
```

```
this can't become Go, because it isn't known which conversion aToB is
```

**A path made with a function that Go doesn't have**: a `proof`, or a function without a name.

**Not there yet**: maps, pointers, arrays, channels, functions with several parameters, structs with a `requires` or a mutex, types that a generic function gets as a parameter, and `Transport` directly in a `checked func`.

If `V1` is a field of another struct, there's no path for that struct unless the field's type is a type parameter. Otherwise you write that conversion too.

## What it costs

- You write two functions and two proofs for each step. A proof that looks at a field needs a helper that takes the fields one by one, as in `V1Fields`.
- A function that was moved converts on every call, in and out. If you call `TogglePauseV3` in a loop, it's better to convert once.
- An empty list comes out as an empty list, never as `nil`. In JSON that's `[]` instead of `null`.
- Going there and back is two loops. gocube knows that they cancel out, but it doesn't remove them.

## What you have to trust

The Go for each step comes with its meaning. Those meanings together have to be equal to what the theory says `Transport` is, or gocube refuses. So calling the right functions in the wrong order gets caught. What isn't checked is that the text of a step says what its meaning does, for example that `V1ToV2(x)` calls `V1ToV2`. That's a few lines for each shape, in `convert.go`.

The theory itself has two new rules: `Transport` of a list goes to its elements, and `Transport` of a struct goes to its fields. They're tested as in lesson 6, not proved.

## Names

| Here | In papers | Lean | Closest in TypeScript |
|---|---|---|---|
| `Transport` along `PathFromConversion` | `coe` along `ua` | `e x`, for `e : A ≃ B` | calling `there(x)` |
| the same at `[]T` | functorial action of lists | `List.map e` | `xs.map(there)` |
| the same at `func(A) B` | conjugation | `Equiv.arrowCongr` in Mathlib | `a => there(f(back(a)))` |
| moving `ToggleTwice` | transport of a proof | rewriting by hand with the two laws of `e` | none |

In Lean you pick `List.map` or `arrowCongr` yourself. Here the type picks it. Lean can't have univalence as it is, because there any two proofs of `A = B` are equal.
