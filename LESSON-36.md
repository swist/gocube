# Lesson 36: One proof for many packages

```sh
cd controllers
gocube build ./kube ./website ./bucket ./roles ./hosts ./rollout ./tenant
```

Each controller so far came with its own copy of everything: how the queue works, what a run is, and the proof that it gets there in the end. Two thirds of that was the same in all of them, 6,370 lines for six controllers.

Now there's one package for it, [`kube`](controllers/kube), and the controllers import it like any other Go package. All of it is 3,313 lines.

## Using what another package has proved

```go
package bucket

import "github.com/swist/gocube/controllers/kube"

proof neverLeftBehind(h ..., starts ..., fine ..., t kube.Moment) safe(h.At(t).State) == true {
	return kube.AlwaysSafe(controller(), guard(), h, starts, fine, t)
}
```

`kube.AlwaysSafe` is a proof in `controllers/kube/theorem.cube`. Everything in a `.cube` file whose name starts with a capital letter can be used like this: funcs, types, data and proofs. That's the same rule as in Go.

gocube reads the files of the other package and checks them again, every time. So a wrong proof there is noticed here, also if nobody has ever run gocube on that package:

```
a.cube:5:41: can't prove this by logic
    need  n == 3
    know  nothing
```

Two packages can't import each other. Go says so anyway, but here it matters more: each could prove its claim with the other one's.

If only proofs use an import, it isn't in the Go that comes out. Go would refuse it, because nothing uses it any more.

## A record with laws

How can one proof be about controllers that have nothing to do with each other? It's about any controller that fills in this form ([`cluster.cube`](controllers/kube/cluster.cube)). `S` is what the controller looks after, and `W` is a request that it can send:

```go
pure type Model[S, W any] struct {
	Takes   func(s S, w W) bool   // whether the server does what a request asks for
	Changed func(s S, w W) S      // and what there is then
	May     func(from, to S) bool // what somebody else can do
	Heard   func(from, to S) bool // whether a change puts it in the queue

	Settled func(s S) bool // what the controller is for
	Steps   func(s S) int  // how far there is to go

	// It's settled if there are no steps left, and only then.
	Counts proof(s S) StepsFit(Settled(s), Steps(s)) == true
	// If somebody else breaks it, then the controller hears of that.
	Quiet proof(from, to S) StaysSettled(Settled(from), May(from, to), Heard(from, to), Settled(to)) == true
}
```

The first six fields are funcs, like the methods of an interface. The last two are proofs, and their types talk about the fields above them. An interface in Go can say that there's a `Less`. It can't say that `Less(a, b)` and `Less(b, c)` give `Less(a, c)`. That's in a comment, and `sort` believes it. Here it's a field, and you can't make the value without it.

In Lean it's nearly the same:

```lean
structure Model (S W : Type) where
  takes   : S → W → Prop
  changed : S → W → S
  may     : S → S → Prop
  heard   : S → S → Prop
  settled : S → Prop
  steps   : S → Nat
  counts  : ∀ s, settled s ↔ steps s = 0
  quiet   : ∀ a b, settled a → may a b → ¬ heard a b → settled b

theorem gets_there (m : Model S W) (h : History m) ... :
    ∃ t, ∀ u, t ≤ u → m.settled (h.at u)
```

A record where later types depend on earlier values is what type theory calls a Σ-type. The theorem is a func: it takes any such record, and gives a proof about that one. That's a Π-type, a func whose result type depends on its argument. You've used both since lesson 3, one field or one argument at a time. Lean's own library is built like this: a group is a record with a multiplication and its laws, and each theorem about groups takes one as an argument.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `Settled func(s S) bool` in a struct | each controller has its own | a field of a `structure` | a method in an `interface` |
| `Counts proof(s S) ...` in a struct | a law that each one has to prove | a field whose type is a `Prop` | none |
| `controller()` | the record for one controller | `def controller : Model State Write := { ... }` | an object that has the interface |
| `kube.GetsThere(controller(), ...)` | the theorem, for this controller | `gets_there controller ...` | none |

## Why two laws are enough

The proof of `GetsThere` never sees a Deployment or a bucket. It can only use the two laws, and what the contracts of `Reconcile` promise:

1. **It never falls asleep too early.** At every time it's settled, or a run is going on, or one is due. That's induction over time. When `Reconcile` returns, that's what `kube.Wakes` promises. When somebody else changes something, it's `Quiet`: either it's still settled, or the controller hears of it.
2. **It only gets closer.** `kube.Kept` says that no request takes it further away, and that a good run ends settled.
3. **So the countdown gets to zero**, by [lesson 33](LESSON-33.md).
4. **Zero means settled.** That's `Counts`.

When I looked for the shared part, I started with the six proofs and asked for each line why it was true. Whatever wasn't about time ended up in one of these two laws.

## What a controller still has to say

This is the end of the model of [`website`](controllers/website/model.cube). `takes`, `changed` and the others are the funcs that it had before:

```go
proof controller() kube.Model[State, Write] {
	return kube.Model[State, Write]{
		Takes: takes, Changed: changed, May: anything, Heard: heard, Settled: settled, Steps: steps,
		Counts: func(s State) kube.StepsFit(settled(s), steps(s)) == true { return ByLogic(kube.StepsFit(settled(s), steps(s))) },
		Quiet: func(from, to State) kube.StaysSettled(settled(from), true, heard(from, to), settled(to)) == true {
			return ByLogic(kube.StaysSettled(settled(from), true, heard(from, to), settled(to)))
		},
	}
}
```

If `heard` forgets the owner, then `Quiet` can't be proved. Nothing about time has to be read to find that.

`bucket` and `roles` also have a `guard()`, for what must never happen: a bucket that nobody deletes any more. That's a second record, with three laws, and `kube.AlwaysSafe` is the theorem.

| | Model and proof about time before | Now |
|---|---|---|
| website | 637 | 327 |
| bucket | 645 | 297 |
| roles | 813 | 464 |
| hosts | 684 | 362 |
| rollout | 629 | 316 |
| tenant | 748 | 741 |
| copied into each | 369 | 0 |
| shared, once | | 806 |

It takes as long as before, between 2 and 50 seconds.

## What doesn't fit

**A controller that does one step in each run.** This is fine in Kubernetes, because the update wakes it up again:

```go
if controllerutil.AddFinalizer(&site, finalizer) {
	return ctrl.Result{}, r.Update(ctx, &site) // and the rest in the next run
}
```

`kube.Kept` wanted a good run to end settled, so this was refused. Since [lesson 40](LESSON-40.md) it goes through. `tenant` really has to work in steps, because it waits until a Namespace is gone. So it only uses the part about counting down, and still has its own proof for the rest.

**What a request does to an object isn't shared.** `website`, `hosts` and `rollout` all say what happens to the owner and the image of a Deployment, each for the fields that it needs. That's most of the lines that are left. To share it, there would have to be a way to say "for each field of `T`".

**A package from another module.** gocube only looks in the module that it's in. So [`pool`](pool) still has a copy of the countdown, because it isn't in the same module as the controllers.

**A `switch` on another package's data in Go that runs.** In proofs it works, with `case kube.Next(before):`. In a `pure func` it's refused, because the Go that comes out would need a field that only its own package can see. A func with an `F[_]` parameter from another package only works in proofs too.

**In VS Code**, a change to the other package counts once it's saved.

## What isn't proved, and what is trusted

- **The claims are the same as before**, and so is what they assume: see [lesson 33](LESSON-33.md). Nothing about Kubernetes went into the checker.
- **`kube/cluster.cube` is believed for all of them now**: what a queue does, and that a crash puts everything in it. A mistake there is a mistake in five proofs. But there's only one place to look.
- **The first six fields of the `Model` are believed.** The laws only say that they fit together. If `Takes` says that the server accepts everything, nobody complains.
- **What another package trusts, you trust too.** If two packages say something about the same func, then a package that uses both is refused.
- **The checker**: about 400 new lines, for putting packages together.

## Does it work?

- 24 small packages use the proofs, types and funcs of another one, rightly or wrongly. Another seven are wrong together: two packages that import each other, a wrong proof that nobody has checked, or two that trust different things about the same func.
- `kube` is broken in 16 places, such as a crash that empties the queue, a law that says nothing, or requests that come from anywhere. All 16 are refused.
- The controllers are accepted as before, and the other tests that break them and their models are refused as before. The simulated cluster of [lesson 26](LESSON-26.md) agrees with the same ones.
