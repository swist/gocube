# Lesson 29: The cluster as a file that you can read

```sh
gocube check examples/lesson29.cube
gocube check examples/lesson29-hosts.cube
```

In [lesson 26](LESSON-26.md), gocube knows nothing about Kubernetes, and still proves that a controller gets there and stays there. The cluster is a model that you can read, and the way from there to "it gets there" is a proof. [Anvil](https://github.com/anvil-verifier/anvil) does it like that too.

This lesson builds such a model from nothing, for a small cluster with one object. The [next one](LESSON-30.md) has the real client.

## The last step

This was the Lean theorem in [lesson 26](LESSON-26.md):

```lean
theorem settles (good ok : Nat → Prop)
    (gets  : ∀ t, good t → ok (t+1))
    (stays : ∀ t, ok t → ok (t+1))
    (some  : ∃ t, good t) :
    ∃ t₀, ∀ t ≥ t₀, ok t
```

And this is the same in gocube:

```go
pure type Settled[Ok func(t Time) any] struct {
	From  Time
	After proof(wait Time) Ok(Later(wait, From))
}

proof Settles[Good, Ok func(t Time) any](
	gets func(t Time, good Good(t)) Ok(Next(t)),
	stays func(t Time, before Ok(t)) Ok(Next(t)),
	t Time, good Good(t)) Settled[Ok] {
	return Settled[Ok]{
		From:  Next(t),
		After: func(wait Time) Ok(Later(wait, Next(t))) {
			return StaysFrom[Ok](stays, Next(t), gets(t, good), wait)
		},
	}
}
```

A claim about time is a func from `Time` to a type. "There is a time from which it holds" is a pair: the time, and a proof that is about this time. So a proof of it has to say *which* time. Here it's right after the good run. `StaysFrom` does the induction, as in lesson 5.

`ByLogic` is how a proof asks the prover:

```go
	case Arrives(w):
		return ByLogic(matches(apply(s, w)), held, now)
```

It gives a path from its first argument to `true`, if that follows from the other ones. The prover that checks your contracts does the work. If the goal is itself a comparison of bools, it's enough that both sides are always the same.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `Settled[Ok]` | from some time on, always | `∃ t₀, ∀ t ≥ t₀, Ok t` | none |
| `Settled[Ok]{From: t, After: p}` | it's this time, and here's why | `⟨t, p⟩` | none |
| `s.From`, `s.After` | which time, and why | `obtain ⟨from, after⟩ := s` | none |
| `ByLogic(goal, h1, h2)` | it follows from these | `by grind [h1, h2]` | none |

## The cluster

The server is a struct, and what it does with a request is a func:

```go
	case Update(v, n):
		if !s.There || s.Version != v {
			return s // somebody was faster
		}
		return Server{Wanted: s.Wanted, There: true, Replicas: n, Version: s.Version + 1}
```

If you think that Kubernetes does something else, then this is the line to look at.

Four things can happen, one at a time:

```go
data Event {
	Nothing()        // also a crash, or a request that failed
	Arrives(w Write) // a request of the controller
	Finishes()       // the end of a good run: nothing failed, and it read what there was
	Others(s Server) // somebody else changes something
}
```

A `History` says for each time what the server has and what happens. The theorem is about every history:

```go
proof GetsThere[H History, from Time](
	calm func(wait Time) isCalm(H.What(Later(wait, from))) == true,
	good GoodRunAfter[H, from],
	does func(wait Time) kept(H.At(Later(wait, from)), H.What(Later(wait, from))) == true,
) Settled[func(t Time) any { return matches(H.At(t)) == true }]
```

- **`calm`** says that nobody else changes anything after `from`, and that the caches have seen what they did before. That's assumed.
- **`good`** says that some good run ends after that. That's assumed too.
- **`does`** says that the controller did what its contract says.

## The code

Two contracts say what the controller has to do, and each is one case of `kept`:

```go
trusted func (a *API) Send(w Write) (err error)
	requires careful(a.Now, w)          // it doesn't break a match
	...

checked func Reconcile(a *API) error
	ensures !a.Good || matches(a.Now)   // a good run ends in a match
	...
```

`Reconcile` is ordinary Go, and the usual mistakes are found. Delete the object before you create it again, and `Send` complains, because `Get` may have shown you something old:

```
can't prove what API.Send requires
    need  !(((a after API.Get).Now.There && (a after API.Get).Now.Replicas == (a after API.Get).Now.Wanted))
```

[`lesson29-hosts.cube`](examples/lesson29-hosts.cube) has a map of objects, and a loop that makes one for each host. That goes through as well, with two invariants.

## What it doesn't do

- **It's a small cluster.** The objects have a number of replicas and a version. There are no owners, labels, statuses or finalizers.
- **The code uses `API` and not the real client.** [Lesson 30](LESSON-30.md) does it with the real one.
- **`does` isn't tied to the code yet.** The checker proves the contracts of `Send` and `Reconcile`, and you have to see for yourself that they say the same as `kept`. If you change one and forget the other, nothing complains. In lesson 30 they use the same words, and one that is left out is noticed.
- **That there will be a good run is assumed.** Lesson 30 proves that something calls the controller again, and [lesson 33](LESSON-33.md) that a good run comes.
- **The hosts have no proof about time.** `GetsThere` is written for the server with one object.

## What is trusted

- **`Server`, `apply`, `Event`, and the contracts of `Get` and `Send`**: about 100 lines that you can read.
- **The checker.** It has pairs in proofs and `ByLogic`, about 80 lines, and knows nothing about Kubernetes. One rule goes a bit further: in `case Finishes():`, everything that is known about the event is known about `Finishes()`.

## What the checker has for this

All of it is about Go in general:

| In gocube | What a model uses it for | Where |
|---|---|---|
| pairs in proofs, and `ByLogic` | "there's a time from which", and single events | this lesson |
| `proof var` | the state of the cluster during a run | [lesson 30](LESSON-30.md) |
| `whenIs(x, func(p *T) bool { ... })` | what `Update` does to a `client.Object` | lesson 30 |
| a package's own `trusted type client.Writer` | what the client does, in this model | lesson 30 |
| an interface whose methods have contracts | that `Reconcile` promises what the proof needs | lesson 30 |
| a `trusted func` with a body | `CreateOrUpdate` | [lesson 28](LESSON-28.md) |
| the `.cube` files of another package | one proof about time for all controllers | [lesson 36](LESSON-36.md) |
| `keeps(f, before, after)` | what a func that you hand over has to give | below |

This is `keeps`, from the contract of `EnqueueRequestsFromMapFunc` in the model of `roles`. The first func says what holds before a call. The second gets the parameters and then the results, and says what has to be true of them:

```go
	requires keeps(fn, func(ctx context.Context, obj client.Object) bool { return obj != nil && frozen(obj) },
		func(ctx context.Context, obj client.Object, result []reconcile.Request) bool {
			return asksFor(result, namedBy(obj))
		})
```

One thing is missing: "for each field of `T`". With that, there could be one model for all types of objects. Today each model lists the fields that it's about.

## Does it work?

The tests break the file in 13 places, such as a controller that only scales up, a server that ignores an update, or a proof that uses the wrong time. All 13 are refused. Another 21 try to get something wrong through pairs and `ByLogic`.
