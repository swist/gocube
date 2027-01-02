# Lesson 41: For each field

```sh
go test -run TestFields .
cd controllers
gocube build ./kube ./website
```

To prove that a controller gets there, you need a number that goes down ([lesson 33](LESSON-33.md)). Until now everybody wrote that number by hand, and for `website` it looked like this:

```go
one(!c.Deploy.Owned) + one(c.Deploy.Image != c.Site.Image) + one(!c.Deploy.Scaled || c.Deploy.Replicas != c.Site.Replicas)
```

That's the number of fields that are wrong: the Hamming distance between the Deployment that is there and the one that should be. Now you say what it should be, and the counting is shared:

```go
pure func goal(s Site) Deploy { return Deploy{Owned: true, Scaled: true, Replicas: s.Replicas, Image: s.Image} }

proof steps(c State) int { return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) }
```

`StepsTo` is 0 if nobody wants the object, all of its fields if it isn't there, and the distance if it is.

## SumFields

`Distance` has to work for every struct. So gocube has one new thing that isn't about Kubernetes at all:

```go
proof wrongField[A comparable](is, should A) int {
	if is == should {
		return 0
	}
	return 1
}

proof Distance[T struct](is, should T) int { return SumFields(wrongField, is, should) }
```

`SumFields(f, a, b)` is `f(a.Owned, b.Owned) + f(a.Image, b.Image) + ...`. The fields have different types, so `f` has to be generic. For a `Deploy`, gocube really writes the sum out like that, and Z3 never hears of a loop.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `SumFields(f, a, b)` | add up `f` for each field | `∑ i, f (a i) (b i)`, if a struct was a function from field names | `keys.reduce((n, k) => n + f(a[k], b[k]), 0)` |
| `Distance(a, b)` | how many fields differ | `hammingDist a b` in Mathlib | `keys.filter(k => a[k] !== b[k]).length` |
| `[T struct]` | `T` is a struct, and its fields are known | a type class that a `deriving` handler fills in | `T extends object`, and `keyof T` |

It only works in proofs. Go has no such loop, short of `reflect`.

## Why T can't be any

Here are two types:

```go
pure type Two struct { A, B bool }
pure type Nest struct { In Two }
```

You can convert between them and lose nothing, so there's a path from `Two` to `Nest` ([lesson 6](LESSON-6.md)). In cubical type theory that makes them equal. And what holds for one of two equal things holds for the other.

But `Two` has two fields, and `Nest` has one. Say that a func could count the fields of any type:

```go
proof FieldsOf[T any](a T) int // not possible
```

Follow it along that path. At one end it gives 2 and at the other 1, so you'd have a path from 2 to 1. That's a proof of `2 == 1`, and with that you can prove anything.

So the number of fields isn't a property of the type. It's a property of how somebody wrote it down. `[T struct]` says that this func looks at the declaration, and the types between `Two` and `Nest` have none:

```
PathFromConversion(Two, Nest, ...)(i) can't be used where this needs a struct: it isn't one. Nor is a type that is only equal to one
```

In Lean without univalence, you couldn't prove `2 == 1` like this. But you couldn't write `FieldsOf` for any type there either, because a func can't look inside of its type. You'd need a type class too.

## Only the fields that are yours

`Deploy` isn't a whole Deployment. It has the four fields that this controller sets, and `viewDeploy` takes them out of the real one. The distance is between two of those, so two different Deployments can be at distance 0. In mathematics that's a pseudometric.

It has to be like that. Put the `ResourceVersion` in, which the server sets, and it's refused: the cluster is settled, and the distance still isn't 0. Leave out the image, and it's refused as well: the distance is 0, and the cluster isn't settled. `Counts` in `model.cube` checks both, and that's why `settled` is still written out on its own:

```go
Counts: func(s State) kube.StepsFit(settled(s), steps(s)) == true { ... }
```

So you can't get the list of fields wrong without noticing, as long as `settled` is right.

## What fits, and what doesn't

Six of the eight controllers use it now. With a finalizer, the goal depends on whether somebody has deleted the Website. Then the goal is that nothing is left:

```go
pure type Mine struct { Finalizer, Bucket bool }

return kube.Distance(Mine{c.Site.Mine, c.Bucket}, Mine{!c.Site.Deleting, !c.Site.Deleting})
```

The distance doesn't say which of the two comes off first, and it doesn't have to. That the bucket goes before the finalizer is what `fine` is for.

- **`tenant` keeps its own count.** It deletes a Namespace, waits until it's gone, and makes a new one. That's stages, and not fields.
- **`roles` keeps its own count too**, but only because of the time. With the distance it also passes, and takes twice as long.
- **Deleting a child to make a new one is refused**, though it's correct and sometimes the only way, because Kubernetes doesn't let you change some fields. One wrong field becomes four missing ones, and the distance goes up. You need a count where that one field weighs more than all the others together, and [lesson 42](LESSON-42.md) has one.
- **Repairing one field and breaking another one is refused.** The distance stays the same. Usually that's a mistake.
- **A struct inside of the struct counts as one field.** So do two things that always change together, if you put them in one.
- **No slices, maps, funcs or floats** in such a struct, and no struct from a package that gocube only knows from outside, because it may have fields that nobody mentioned.

## What it costs

- **It's slower to check**, because Z3 gets a sum instead of a 1 or a 2. `bucket` and `grants` take about a third longer, and the others between a tenth and a quarter.
- **It saves thinking, and few lines.** The models are as long as before. You no longer have to come up with a number, or find out why the proof doesn't like it.
- **`goal` is one more thing to read.** But if it doesn't fit `settled`, it's refused.

## A mistake that this found

My first version of `[T struct]` was refused in `AllOf[Line()(i)]`, as it should be. But this went through:

```go
proof Count(i Interval) func(a Line()(i)) int { return AllOf }
```

Here nobody writes down the type argument. gocube works it out, and it forgot to ask whether that type is a struct. So there was a proof of `2 == 1`. The same gap was there for `comparable` before: a func that compares could be handed on as one for floats, where a value can differ from itself. Both are refused now, and there's a test for each.

## Does it work?

- `TestFields` has 32 small files. Ten of them are true and go through: for example, that the distance is 0 only if the two are the same, and that a detour is never shorter. The others are refused, such as three ways to count the fields of a type part of the way from `Two` to `Nest`.
- `TestDistance` breaks the model of `website`: a field that the server sets, a field that is missing, an object that counts as there when it isn't. All of them are refused.
- The other tests for the six controllers pass as they did before. So what was accepted before still is, and what was refused still is.
