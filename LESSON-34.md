# Lesson 34: Upgrades that add a field

```sh
go run . erase examples/lesson34.cube
```

In [lesson 33](LESSON-33.md) an upgrade that adds a field was refused, because the new field has nowhere to go on the way back. So give it a place. Then it's a path like any other, and `Transport` works as before.

## In an annotation

Kubernetes APIs often do this. `V4` has a `Zone`, and `V3` keeps it in an annotation:

```go
pure func V3ToV4(old V3) V4 {
	return V4{old.Replicas, old.Annotations["zone"], Without(old.Annotations, "zone")}
}

pure func V4ToV3(new V4) V3 {
	if new.Zone == "" {
		return V3{new.Replicas, new.Annotations}
	}
	return V3{new.Replicas, With(new.Annotations, "zone", new.Zone)}
}
```

It's only lossless if some objects can't exist. gocube refuses the proof until you say which:

| Object | What goes wrong | So the type says |
|---|---|---|
| a `V3` with the annotation `zone: ""` | it comes back without the annotation | a `zone` in `V3` isn't empty |
| a `V4` with an annotation called `zone` | its own `Zone` overwrites it | `V4` has no such annotation |
| annotations that are an empty map | they come back as `nil` | the map is `nil` or has something in it |

```go
pure type V4 struct {
	Replicas    int
	Zone        string
	Annotations map[string]string
} requires (Annotations == nil || len(Annotations) > 0) &&
	every(Annotations, func(key, value string) bool { return key != "zone" })
```

The proofs are one line each:

```go
proof V3Survives(old V3) V4ToV3(V3ToV4(old)) == old { return SameByLogic(V4ToV3(V3ToV4(old)), old) }
proof V4Survives(new V4) V3ToV4(V4ToV3(new)) == new { return SameByLogic(V3ToV4(V4ToV3(new)), new) }
```

`SameByLogic(x, y)` is new. It's a path from `x` to `y` if the prover can show that they're equal. In Lean that's `by grind`.

## Is that a quotient?

Almost. `nil` and an empty map mean the same to Kubernetes, and so do no `zone` and an empty one. A quotient would add a path between each two of them. Then every function on the type has to respect those paths.

A `requires` picks one of each group instead, and rules out the others. That's simpler, and Go can run it. You pay for it at the edge of your program: an object that comes from outside may break the `requires`, so something has to clean it up first. [Lesson 35](LESSON-35.md) does that.

## Beside it

Sometimes there's nowhere to put the field. Then keep the rest beside the old value:

```go
pure func Split(new New) Pair[Old, string] { return Pair[Old, string]{Old{new.Replicas}, new.Zone} }
pure func Merge(p Pair[Old, string]) New { return New{p.First.Replicas, p.Second} }
```

`New` and `Pair[Old, string]` are the same without loss, so that's a path too. This is a **lens**: `First` is the part that you look at, and `Second` is what you put back.

It's enough to use old code on new values. `Double` only knows `Old`:

```go
pure func DoubleFirst(p Pair[Old, string]) Pair[Old, string] {
	return Pair[Old, string]{Double(p.First), p.Second}
}
```

`Transport` moves that to `New`, and Go gets:

```go
func DoubleNew() func(New) New {
	return func(a New) New { return Merge(DoubleFirst(Split(a))) }
}
```

`ZoneStays` proves that the `Zone` is still there afterwards.

But if you save the `Old` and throw the rest away, the `Zone` is gone. No proof can change that.

## Which one?

| | In an annotation | Beside it |
|---|---|---|
| Survives saving and loading as the old version | yes | no |
| Conditions on the types | yes, as above | none |
| Old code runs on new values | yes | yes |
| Good for | versions of something that is stored | code that runs in between |

## What you have to trust

- **`SameByLogic` relies on the prover.** For numbers, bools, strings and maps of those, `==` in a contract is taken to be the same as a path. Structs go field by field. It refuses functions, slices and types that it knows nothing about.
- **`maps.Clone`**: the checker takes the copy to be equal to the original, and to belong to whoever made it. It only allows maps of numbers, bools and strings, because `Clone` doesn't copy what is inside.
- **Other people**: somebody can delete the annotation. Then the object has no `Zone`, and it's still a valid `V3`.

## Names

| Here | In papers | Lean | Closest in TypeScript |
|---|---|---|---|
| `Pair[Old, string]` and its path to `New` | lens with a constant complement | `New ≃ Old × String` | `{ ...old, zone }`, without the proofs |
| `requires` that picks one of each group | canonical representatives, a subset type | `{ x : V3 // p x }` | none |
| `SameByLogic` | an SMT tactic | `by grind` | none |
