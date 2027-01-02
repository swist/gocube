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

The short answer: a func for any type may only ask what stays the same when you convert the type, and the number of fields doesn't. Here it is step by step.

### Equal types have to give equal answers

If `x == y`, then `f(x) == f(y)`, whatever `f` is. In Lean that's `congrArg f h`. Without it, `==` wouldn't mean much.

Here are two types:

```go
pure type Two struct { A, B bool }
pure type Nest struct { In Two }
```

You can convert between them and lose nothing: `Nest{t}` one way, `n.In` the other. So there's a path from `Two` to `Nest` ([lesson 6](LESSON-6.md)), and in cubical type theory that makes them equal:

```go
pure func To(t Two) Nest { return Nest{t} }
pure func From(n Nest) Two { return n.In }

proof Line() Path(any, Two, Nest) {
	return PathFromConversion(Two, Nest, To, From, func(t Two) From(To(t)) == t { return Stay(t) }, func(n Nest) To(From(n)) == n { return Stay(n) })
}
```

Put the two together, and every `count` that works for any type gives the same number for both. You can prove that in gocube, without knowing what `count` does:

```go
proof SameCount(count func[T any](a T) int, t Two) count(t) == count(Nest{t}) {
	return func(i Interval) int {
		return count[Line()(i)](Transport(func(j Interval) any { return Line()(j) }, 0, i, t))
	}
}
```

At `i = 0` this is `count(t)`, at `i = 1` it's `count(Nest{t})`, and in between it's a path of ints.

Now say that you could count the fields of any type:

```go
proof FieldsOf[T any](a T) int // not possible
```

`Two` has two fields and `Nest` has one. So `SameCount(FieldsOf, t)` would be a proof of `2 == 1`, and with that you can prove anything. One of the three has to go: equal inputs give equal outputs, a conversion is a path, or `FieldsOf`. gocube gives up `FieldsOf`.

### It already goes wrong with one type

You don't need `Nest` for this. Here's a conversion from `Two` to itself. Do it twice and you're back:

```go
pure func Mix(t Two) Two { return Two{t.A, t.A != t.B} }
```

It changes how many fields differ:

| | first | second | fields that differ |
|---|---|---|---|
| before | `Two{false, false}` | `Two{true, true}` | 2 |
| after `Mix` | `Two{false, false}` | `Two{true, false}` | 1 |

`Mix` gives a path from `Two` to `Two`, and a distance for any type would have to be the same before and after it. So the Hamming distance can't be one. "Are these two the same?" does survive `Mix`. "How many fields are different?" doesn't.

### What [T struct] does about it

`[T struct]` says that this func looks at the declaration and not only at the type. `Two` and `Nest` are equal as types, but what somebody wrote down for them is different, and so the answers may be different too. It's like `len("1+1")` and `len("2")`. The two sums are equal, the two strings aren't, and nobody gets `3 == 1` out of that.

In Lean you'd make the declaration a value of its own:

```lean
structure Two where (A B : Bool)
structure Nest where (In : Two)

inductive Desc | two | nest        -- what somebody wrote down

def El : Desc → Type               -- the type that it stands for
  | .two => Two
  | .nest => Nest

def count : Desc → Nat             -- fine
  | .two => 2
  | .nest => 1
```

Even if you assume `El .two = El .nest`, you don't get `Desc.two = Desc.nest`. They're two different values, whatever their types are. So nothing says that the counts are equal.

gocube has no `Desc`. It has a rule in the checker instead: `T` has to be a struct that gocube can see the declaration of, or a type parameter that is a `[T struct]` itself. To get to `2 == 1` you have to go along the path, and the types between `Two` and `Nest` have no declaration:

```
PathFromConversion(Two, Nest, ...)(i) can't be used where this needs a struct: it isn't one. Nor is a type that is only equal to one
```

Nor can you give `Distance` to a proof like `SameCount`, which wants a func for any type.

What about Lean without `Desc`? It doesn't have univalence, so you can't prove `Two = Nest` there. With classical logic you can even write a func on all types that gives 2 for `Two` and 1 for every other type. But you can't prove that it gives 1 for `Nest`, because for that you'd need `Two ≠ Nest`.

### What's odd about it

Everywhere else a struct is an ordinary type. Only a `[T struct]` gets to see how it was written. That has consequences:

- **Results don't move along a path.** What you prove for every type, or for every `func[T any]`, holds for `Nest` if it holds for `Two`. With `Distance` in it, you have to prove it again.
- **The bound spreads.** A proof for any `T` that uses `Distance` needs `[T struct]` too.
- **Moving fields around changes the number.** Put two fields into a struct of their own, and they count as one. The distance is still 0 only if everything is the same.
- **You have to trust the rule.** It's code in the checker and nobody has proved it right. If there's a hole in it, gocube accepts proofs of things that are false. The first version had one: see [below](#a-mistake-that-this-found).

### Haskell had the same problem

There are two ways to say that two types are the same: they have the same name, or you can convert one to the other. Each is fine alone. It goes wrong if one part of a language uses the first and another part uses the second.

In Haskell, a `newtype` is a new name for a type that looks the same when the program runs. A type family can still tell them apart:

```haskell
{-# LANGUAGE TypeFamilies #-}

newtype Age = MkAge Int

type family F a where
  F Int = Bool
  F Age = String

newtype Box a = MkBox (F a)
```

`[Age]` to `[Int]` is safe, and `coerce` does it for free. `Box Age` to `Box Int` isn't: you'd read a `String` as a `Bool`. Older versions of GHC could be talked into that kind of conversion through `GeneralizedNewtypeDeriving`. Since 7.8 every type parameter has a *role*, which says what may be converted under it ([the paper](https://www.microsoft.com/en-us/research/publication/safe-coercions/)). The one of `Box` is `nominal`: only the same name will do. If you claim otherwise, GHC refuses:

```
Role mismatch on variable a:
  Annotation says representational but role nominal is required
```

`[T struct]` is a marker of that kind. But GHC works the role out from the code, and in gocube you write the bound yourself and get an error if it's missing.

Type theory has a tidier version of keeping the two apart: [two-level type theory](https://arxiv.org/abs/1705.03307). It has an inner level with univalence, an outer level with a stricter equality, and rules for what may go from one to the other.

### Another way: say what the parts are

*This is an idea. There's nothing for it in gocube, and `kube.Distance` doesn't work like this.*

The distance was never a property of the type. It depends on which questions you ask about two values. That's something extra, like an order: there are many ways to sort ints, and `int` doesn't come with one of them. So you could pass the questions along:

```go
pure type Part[T any] struct { Same func(a, b T) bool }

Distance(parts, have, want) // how many parts say no
```

Each part is one projection: the owner, the image, the number of replicas. Now `T` can be any type, and no rule is needed. Going along a path takes the parts with it:

| | parts | distance in the example |
|---|---|---|
| `Two` | `A`, `B` | 2 |
| `Nest` | `In.A`, `In.B` | 2 |
| `Two`, after `Mix` | `A`, `A != B` | 2 |

`Nest` could also have a single part, `In`. Then the distance is 1, and that's no contradiction, because it's a different list.

You still need to know that distance 0 means "the same". That takes two facts about the list. In Lean:

```lean
structure Part (T : Type) where
  Same : T → T → Bool

def Complete (parts : List (Part T)) : Prop :=
  ∀ a b, (∀ p ∈ parts, p.Same a b) → a = b

def Fair (parts : List (Part T)) : Prop :=
  ∀ p ∈ parts, ∀ a, p.Same a a
```

`Complete` finds a field that you forgot. `Fair` says that no part sees a difference between a value and itself. Without it, two equal values could be at distance 1.

| | `[T struct]` | a list of parts |
|---|---|---|
| You write | nothing | the list, and the proofs about it |
| You trust | a rule in the checker | nothing new |
| Works for | structs that gocube can see | any type |
| If you move fields around | the number changes | you decide |

A tool could write the list, by looking at the struct. That would be safe, because gocube would check what it wrote like anything else. What we don't know is how well gocube copes with such lists, and how much slower it gets.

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

- `TestFields` has 36 small files. Twelve of them are true and go through: for example, that the distance is 0 only if the two are the same, and that a detour is never shorter. The others are refused, such as three ways to count the fields of a type part of the way from `Two` to `Nest`.
- `TestDistance` breaks the model of `website`: a field that the server sets, a field that is missing, an object that counts as there when it isn't. All of them are refused.
- The other tests for the six controllers pass as they did before. So what was accepted before still is, and what was refused still is.
