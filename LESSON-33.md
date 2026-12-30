# Lesson 33: Liveness once, for every controller

```sh
gocube build ./pool
cd controllers
gocube build ./website ./tenant ./bucket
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

Its proof is induction on how far there is to go. It's in [`countdown.cube`](pool/countdown.cube), about 230 lines with everything that belongs to it, and it's the same file for all four packages.

## What a controller says

How far there is to go. This is all of it for the Tenant:

```go
pure func steps(c Cluster) int {
	if settled(c) {
		return 0
	}
	if c.Space.Leaving {
		return 3 // the only one that waits for the Namespace, and not for a run
	}
	if c.Tenant.Deleting {
		if c.Space.There {
			return 4 // it has to be deleted
		}
		return 1 // the finalizer has to come off
	}
	if c.Tenant.Held && !c.Added {
		return 1 // the Namespace is missing
	}
	return 2 // so is the finalizer
}
```

And one proof, `CountsOn`: whatever happens, if the controller keeps its contract and the others are calm, then `follows(steps(c), acts(c, e), steps(after(c, e)))`. There's a line for each kind of event, and the prover does the work. It's about one event, so nothing in it is about time.

If you get `steps` wrong, then the event where it goes wrong is refused. Say 2 instead of 4 for a Namespace that has to be deleted, and the case for `Delete()` fails, because the number would go up from 2 to 3.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `steps(c)` | how far there is to go | what you give to `termination_by` | none |
| `follows(n, acted, next)` | one event is right for the countdown | `next ≤ n ∧ (n = 0 ∨ ¬acted ∨ next < n)` | none |
| `Sometime[Yes, t]` | it happens at some time after `t` | `∃ u, t ≤ u ∧ Yes u` | none |
| `GetsToZero` | the theorem above, for a cluster | `counts_down` | none |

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
| Tenant, up to four steps | 535 | 196 |
| bucket, one step | 253 | 149 |
| Website, one step | 202 | 102 |
| pool, any number of steps | | 46 |
| shared by all | | 227 |

- **`model.cube` stays as long as it was**, 400 lines or more. What the server does, and what the controller has to keep, has to be said for each controller. That's now the largest part.
- **It isn't faster.** Each package takes 1 to 6 seconds, as before.
- **You have to find `steps`.** With the wrong one, correct code is refused. If something can go back by itself, such as a Pod that others may delete at any time, then there's no such number, and it has to be under "the others are calm".
- **Each package has its own copy** of `countdown.cube`, because a package can't use proofs from another one yet. A test makes sure that they are the same.
- **The Website and the bucket assume a bit more than before.** Their old proof needed one good run after the others have stopped. This one needs that there's always another good run to come. For the Tenant, claims and assumptions are the same as in lesson 32.

## What's assumed

This is the part to be careful with: **a good run comes**, again and again. Nothing fails in it, and it reads what there is. Anvil doesn't assume that. It assumes that failures stop at some time and that everybody gets a turn, and proves from there that a run starts, ends, and works. Much of its length is for that. So a comparison of lines with Anvil says little.

## Who had this idea before

Nearly all of it is old:

- **A number that goes down, checked one event at a time**, with other events allowed in between: [Namjoshi](https://kedar-namjoshi.github.io/papers/Namjoshi-FSTTCS-1997.pdf) in 1997, and [Manolios](https://khoury.northeastern.edu/~pete/pub/charme-refinement-branching-time.pdf) a few years later, who uses it to carry liveness from a small system to a large one.
- **Liveness proved on a model, for code that follows it**: [IronFleet](https://www.andrew.cmu.edu/user/bparno/papers/ironfleet.pdf) in 2015. It proves liveness of the protocol, and the code has it because its main loop does the protocol's steps.
- **Both together**: [Shipwright](https://arxiv.org/html/2507.14080v1) in 2025, for protocols with signatures. Each event has to do what a task waits for, or make its measure smaller.
- **For controllers**: [Welder](https://cathy-cai.page/pubs/welder26.pdf) in 2026, which builds on Anvil. Its rule `Iter-ESR` is a countdown for a controller that waits for another one, and it proves whole sets of controllers together. gocube can't do that.
- **Replaying logs against a model**: done for [TLA+](https://arxiv.org/pdf/2404.16075), and used for [Microsoft's CCF](https://arxiv.org/html/2406.17455v1).

What's different here is where the proof meets the code. In Anvil, `Reconcile` is written as a state machine that sends at most one request per step, there's a second version of it as a model, and a proof that they agree. Here `Reconcile` is ordinary Go, and its contracts use the same `kept` as the countdown.

## Does it work?

`pool` or the countdown itself is broken in 19 places, such as a countdown that may stand still for ever, a `steps` that is always zero, or a controller that only adds machines. All 19 are refused. The tests that break the Tenant and the Website still pass, with new ones for their `steps`.
