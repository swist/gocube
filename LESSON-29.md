# Lesson 29: The cluster as a file that you can read

```sh
gocube check examples/lesson29.cube
gocube check examples/lesson29-hosts.cube
```

`settles` proves that a controller gets there and stays there. But the rules for that are Go code inside the checker. If one of them is wrong, then the checker accepts wrong controllers, and only tests can find that.

[Anvil](https://github.com/anvil-verifier/anvil) does it differently. The cluster is a model that you can read, and the way from there to "it gets there" is a proof. This lesson does that in gocube, for a small cluster with one object. `settles` still works as before, and none of its rules has moved yet. The end says what that would take.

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

A proof couldn't make such a pair until now. That's new in the checker, and so is `ByLogic`:

```go
	case Arrives(w):
		return ByLogic(matches(apply(s, w)), held, now)
```

It gives a path from its first argument to `true`, if that follows from the other ones. The prover that checks your contracts does the work.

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

If you think that Kubernetes does something else, then this is the line to look at. Before, you'd have had to find it in `settles.go`.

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

`Reconcile` is ordinary Go, and the checker needs no rule about controllers for it. It finds the usual mistakes all the same. Delete the object before you create it again, and `Send` complains, because `Get` may have shown you something old:

```
can't prove what API.Send requires
    need  !(((a after API.Get).Now.There && (a after API.Get).Now.Replicas == (a after API.Get).Now.Wanted))
```

[`lesson29-hosts.cube`](examples/lesson29-hosts.cube) has a map of objects, and a loop that makes one for each host. That goes through as well. It needs two invariants, which `settles` finds by itself.

## What it doesn't do

- **It's a small cluster.** The objects have a number of replicas and a version. There are no owners, labels, statuses or finalizers.
- **The code uses `API` and not the real client.** [Lesson 30](LESSON-30.md) does it with the real one.
- **`does` isn't tied to the code yet.** The checker proves the contracts of `Send` and `Reconcile`, and you have to see for yourself that they say the same as `kept`. If you change one and forget the other, nothing complains. In lesson 30 they use the same words.
- **That there will be a good run is assumed.** `settles` at least checks that something wakes the controller.
- **The hosts have no proof about time.** `GetsThere` is written for the server with one object.

## What is trusted

- **`Server`, `apply`, `Event`, and the contracts of `Get` and `Send`**: about 100 lines that you can read.
- **The checker.** Pairs in proofs and `ByLogic` are new there, about 80 lines, and they know nothing about Kubernetes. One rule goes a bit further: in `case Finishes():`, everything that is known about the event is known about `Finishes()`.

## Moving the rest

| Now in the checker | As a `.cube` file | What's missing |
|---|---|---|
| from single runs to "from then on" | done. In [lesson 32](LESSON-32.md) it takes several runs | a number of runs that depends on the cluster, as with `decreases` |
| what the server does | works in small | one model for all types of objects. The checker has no way to say "for each field of `T`", and a merge patch needs that |
| what a cache may show | works in small | nothing that I know of |
| that others change nothing | works in small, and could say more: a rule for what they *may* do, such as making Pods at any time, but none for a claim that is being deleted | nothing that I know of |
| the state of the cluster during a run | works with the real client, see [lesson 30](LESSON-30.md) | nothing |
| that the contracts are what the theorem needs | both use `kept` and `after`, see lesson 30 | a rule that turns the contract of a checked func into a `proof`. Until then you have to see for yourself that no contract was left out |
| what loops keep | you write it | nothing, but it's more to write |
| what wakes the controller | works for `For` and `Owns`, see lesson 30 | options, and handlers of your own |

The contract as a proof would be new in the checker. It's about Go in general and not about Kubernetes.

## Does it work?

The tests break the file in 13 places, such as a controller that only scales up, a server that ignores an update, or a proof that uses the wrong time. All 13 are refused. Another 21 try to get something wrong through pairs and `ByLogic`.
