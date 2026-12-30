# Lesson 33: Liveness once, for every controller

```sh
gocube build ./pool
cd controllers
gocube build ./website ./tenant ./bucket ./roles
```

"It gets there in the end" is a claim about time, and so far each controller had its own proof of it. The one for the Tenant in [lesson 32](LESSON-32.md) had 365 lines about getting there: one proof for each stage, and one that each stage isn't undone.

Now there's one proof, about a machine so small that it has nothing to do with Kubernetes. A controller only has to show that it follows that machine.

## The machine

It's a number that counts down:

```go
// n is where the countdown is, next is where it's one event later. acted says whether this event was
// what the countdown was waiting for.
pure func follows(n int, acted bool, next int) bool {
	return 0 <= n && 0 <= next && next <= n && (n == 0 || !acted || next < n)
}
```

It never goes up. It may stand still, and most events do nothing. But if what it waits for happens, it goes down. And if that keeps happening, then it gets to zero and stays there:

```lean
theorem counts_down (left : Nat → Nat) (acts : Nat → Prop)
    (down  : ∀ t, left (t+1) ≤ left t)
    (moves : ∀ t, acts t → left t ≠ 0 → left (t+1) < left t)
    (fair  : ∀ t, ∃ u, t ≤ u ∧ acts u) :
    ∃ t₀, ∀ t, t₀ ≤ t → left t = 0
```

Its proof is induction on how far there is to go. It's in [`countdown.cube`](pool/countdown.cube), about 230 lines with everything that belongs to it, and it's the same file in every package that uses it.

## What a controller says

How far there is to go. This is all of it for the Tenant:

```go
pure func steps(c Cluster) int {
	if settled(c) {
		return 0
	}
	if c.Space.Leaving {
		return 4 // the only one that waits for the Namespace, and not for a run
	}
	if c.Tenant.Deleting {
		if c.Space.There {
			return 5 // it has to be deleted
		}
		return 1 // the finalizer has to come off
	}
	if !c.Tenant.Held {
		return 3 // the finalizer has to go on
	}
	if c.Added {
		return 2 // the run that did it has to end
	}
	return 1 // the Namespace is missing
}
```

And one proof, `CountsOn`: whatever happens, if the controller keeps its contract and the others are calm, then the step from `steps(c)` to `steps(after(c, e))` follows the machine. There's a line for each kind of event, and the prover does the work. It's about one event, so nothing in it is about time.

If you get `steps` wrong, then the event where it goes wrong is refused. Say 3 instead of 5 for a Namespace that has to be deleted, and the case for `Delete()` fails, because the number would go up from 3 to 4.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `steps(c)` | how far there is to go | what you give to `termination_by` | none |
| `follows(n, acted, next)` | one event is right for the countdown | `next ≤ n ∧ (n = 0 ∨ ¬acted ∨ next < n)` | none |
| `Sometime[Yes, t]` | it happens at some time after `t` | `∃ u, t ≤ u ∧ Yes u` | none |
| `GetsToZero` | the theorem above, for a cluster | `counts_down` | none |

## Why what it waits for comes

`fair` is a lot to ask. It says that good runs keep coming: nothing fails in them, and they read what there really is. The first version of this lesson assumed that. Now it's proved, from smaller things:

```lean
theorem good_run_comes (due busy starts stops good : Nat → Prop) (steps : Nat → Nat) (same : Nat → Nat → Prop)
    (begins : ∀ t, starts t → busy (t+1))
    (closer : ∀ t u, t ≤ u → steps t = 0 ∨ same t u ∨ steps u < steps t)
    (turn   : ∀ t, due t → ¬ busy t → ∃ u, t ≤ u ∧ starts u)
    (ends   : ∀ t, busy t → ∃ u, t ≤ u ∧ stops u)
    (works  : ∀ t, ∃ u, t ≤ u ∧ ∀ v, u ≤ v → stops v → same t v → good v) :
    ∀ t, ∃ u, t ≤ u ∧ (steps t = 0 ∨ steps u < steps t ∨ good u ∨ (¬ due u ∧ ¬ busy u))
```

That's [`turns.cube`](controllers/tenant/turns.cube), another 142 lines that are shared. These three are assumed:

- **`turn`**: a run that is due starts some time.
- **`ends`**: a run that goes on ends some time, or the program crashes.
- **`works`**: failures stop some time. And as long as nothing changes, the caches catch up. So from some time on, a run that ends is a good one, unless something has changed.

`closer` is what the controller has to do for it, and it's why `works` is fair to assume. Think of a controller that writes its object in every run, for no reason. Then something always changes, the cache may never catch up, and it may always read something old. So there's a new rule: **a request that changes something before it's settled has to bring it closer.** It's in the model, in `kept`:

```go
	case Arrives(w):
		return near(steps(c), steps(apply(c, w)), same(c, apply(c, w)))
```

There can only be so many of those, because `steps` goes down each time. So at some point nothing changes any more, or it's done.

The rule also needed one more fact about Kubernetes, which the contract of `Get` now says: a `resourceVersion` is never used twice for one object. So if your request has the current version, then what you read was current too.

## When the number of runs isn't fixed

[`pool`](pool) adds or removes one machine in each run:

```go
	if seen.Have < seen.Want {
		return a.Scale(seen.Have, seen.Have+1)
	}
```

So how many runs it takes depends on the cluster. A proof with one part for each stage can't do that, and here `steps` is the number of machines that are missing or too many. If a run has changed the number and hasn't ended yet, it's one more.

## Do we need univalence for this?

No. Univalence ([lesson 6](LESSON-6.md)) turns two types into the same one if you can convert back and forth and lose nothing. `steps` loses nearly everything: thousands of clusters are "2 to go". That's what makes the small machine small. A func in one direction, and a proof that each event fits, is all it takes. This is called a refinement map.

A quotient doesn't help either. "All clusters with the same number of steps" as a type is a more complicated way to say the number.

## The countdown in a running program

`steps` and `follows` are ordinary Go after `gocube build`, so a program can use them on what really happens. [`Watch`](pool/watch.go) replays a log:

```
event 1: there were 2 steps left, and then 3
```

The proof says that this can't be. So something that it assumes isn't true here: in this log, a machine went away by itself. That's worth an alert, and it says which event.

It can't find everything. If no good run ever comes, no single event is wrong. `Watch` only says how long the number has stood still, and you have to choose how long is too long. It's a small example on logs that I wrote by hand, and not something that runs in a cluster.

## What it costs and saves

| | Own lines about time before | After |
|---|---|---|
| Tenant, up to five steps | 535 | 214 |
| bucket | 253 | 174 |
| Website | 202 | 127 |
| roles | | 180 |
| pool, any number of steps | | 46 |
| shared: the countdown | | 227 |
| shared: why a good run comes | | 142 |

The lines after also prove more, because the ones before assumed that a good run comes.

- **`model.cube` got 40 to 60 lines longer**, and has 400 or more. What the server does, and what the controller has to keep, has to be said for each controller. That's now the largest part.
- **It isn't faster.** `tenant` and `bucket` take 3 to 6 seconds, `website` 15, and `roles` more than a minute. The prover gave up on two correct versions of the Website's controller, until I wrote its `kept` in a shorter way.
- **Some correct code is refused now.** This one writes the Tenant in every run, also if the finalizer is on already. The real server sees that nothing is different and does nothing, but the model doesn't know that:

  ```go
  controllerutil.AddFinalizer(&tenant, finalizer)
  if err := r.Update(ctx, &tenant); err != nil {
  ```

  Put the `Update` in `if controllerutil.AddFinalizer(...)`, and it goes through.
- **You have to find `steps`.** With the wrong one, correct code is refused. If something can go back by itself, such as a Pod that others may delete at any time, then there's no such number, and it has to be under "the others are calm".
- **Each package has its own copy** of `countdown.cube` and `turns.cube`, because a package can't use proofs from another one yet. A test makes sure that they are the same.

## What's assumed, and what Anvil does

- **`turn`, `ends` and `works`**, as above. Anvil also assumes that failures stop and that everybody gets a turn. But it doesn't assume `ends`. Its model has each step of a run, so it proves that a run comes to an end. gocube checks that the loops in `Reconcile` end, but not that a request always gets an answer.
- **The caches catch up.** Anvil's controllers don't have that problem, because they ask the server and not a cache.
- **The others are calm**: after some time, nobody else changes the objects.
- **For `roles`, that the other child is done changing.** Each proof is about one of the two children, and `works` is only about that one. The other child's changes are limited in the same way, but that both together come to rest isn't checked.
- **`pool` still assumes `fair`**, because its small server has no queue.

## Who had this idea before

Nearly all of it is old:

- **A number that goes down, checked one event at a time**, with other events allowed in between: [Namjoshi](https://kedar-namjoshi.github.io/papers/Namjoshi-FSTTCS-1997.pdf) in 1997, and [Manolios](https://khoury.northeastern.edu/~pete/pub/charme-refinement-branching-time.pdf) a few years later, who uses it to carry liveness from a small system to a large one.
- **Liveness proved on a model, for code that follows it**: [IronFleet](https://www.andrew.cmu.edu/user/bparno/papers/ironfleet.pdf) in 2015. It proves liveness of the protocol, and the code has it because its main loop does the protocol's steps.
- **Both together**: [Shipwright](https://arxiv.org/html/2507.14080v1) in 2025, for protocols with signatures. Each event has to do what a task waits for, or make its measure smaller.
- **For controllers**: [Welder](https://cathy-cai.page/pubs/welder26.pdf) in 2026, which builds on Anvil. Its rule `Iter-ESR` is a countdown for a controller that waits for another one, and it proves whole sets of controllers together. gocube can't do that.
- **Replaying logs against a model**: done for [TLA+](https://arxiv.org/pdf/2404.16075), and used for [Microsoft's CCF](https://arxiv.org/html/2406.17455v1).

What's different here is where the proof meets the code. In Anvil, `Reconcile` is written as a state machine that sends at most one request per step, there's a second version of it as a model, and a proof that they agree. Here `Reconcile` is ordinary Go, and its contracts use the same `kept` as the countdown.

## Does it work?

`pool` or the countdown itself is broken in 19 places, such as a countdown that may stand still for ever, a `steps` that is always zero, or a controller that only adds machines. `turns.cube` is broken in 10, such as changes that needn't bring it closer. All 29 are refused. The tests that break the four controllers and their models pass as well, with new ones for `steps` and the new rule.
