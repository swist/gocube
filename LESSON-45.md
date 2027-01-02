# Lesson 45: Remember what you've read

```sh
cd controllers
gocube build ./kube ./bucket ./roles ./tenant
```

Most people add a finalizer like this, so that there's no request if it's on already:

```go
err := retry.RetryOnConflict(retry.DefaultRetry, func() error {
	if err := r.Get(ctx, req.NamespacedName, &site); err != nil {
		return err
	}
	if controllerutil.AddFinalizer(&site, finalizer) {
		return r.Update(ctx, &site)
	}
	return nil
})
```

[Lesson 44](LESSON-44.md) had to refuse this. Now it goes through, and so do two more things:

- An `Update` of the parent in every run in [`roles`](controllers/roles) and [`tenant`](controllers/tenant), also if nothing is different.
- `retry.RetryOnConflict` in `tenant`. All models have it now.

## Why it was refused

After this, the controller makes the bucket. That's only safe if the finalizer is on. If `AddFinalizer` returns false, then the copy in the cache has it. But the cache can be late. Is it still on at the server?

Only the controller itself takes it off, and only if somebody has deleted the Website. So there's one bad case: an earlier run took it off, and the cache still has the copy from before. That copy is of a deleted Website.

It can't happen here, because `Reconcile` has read the Website once before, at the top, and there it wasn't deleted:

1. The earlier run has read that the Website is deleted.
2. What a controller reads is never older than what it has read before.
3. This run has read that the Website isn't deleted. An object can't come back to life, so this is a new one with the same name.
4. The second `Get` isn't older than that. So it's about the new one too, and nobody has taken its finalizer off.

The contract of `Get` only talked about one call. Nothing in it could say "this run has read before that …".

## The theory: a variable that only the proof has

The way out is a field that remembers it:

```go
pure type Run[S, K any] struct {
	…
	Alive bool // it has read that its object isn't deleted, and hasn't tried to take a finalizer off since
}
```

`run` is a `proof var`, so none of this is in the program. `Get` sets the field, and uses what it was before:

```go
ensures … s.DeletionTimestamp != nil || run.Alive
ensures … !old(run.Alive) || !has(s.Finalizers, finalizer) || run.Now.State.Site.Mine
```

And an `Update` without the finalizer clears it, or else this would be wrong: if the run takes the finalizer off and reads again, then the cache may still have it.

Martín Abadi and Leslie Lamport call this a **history variable**. They showed in 1988 that you sometimes need one to prove that one program does what another one says, though the program is right. The state just doesn't remember enough.

Why can't such a variable break anything? Because you can take it away again. Say that `step` is what the program does, and `both` does the same with a history next to it. If the first part of `both` is always `step`, then forgetting the history at the end is the same as never having had it:

| | gocube | Lean | TypeScript |
|---|---|---|---|
| a state with a history | a field in a `proof var` | `S × H` | none |
| take it away | erasing the proofs | `Prod.fst` | erasing the types |

```lean
theorem forget {S H : Type} (step : S → S) (both : S × H → S × H)
    (same : ∀ x, (both x).1 = step x.1) :
    ∀ (n : Nat) (x : S × H), (Nat.repeat both n x).1 = Nat.repeat step n x.1
  | 0, _ => rfl
  | n + 1, x => by
    show (both (Nat.repeat both n x)).1 = step (Nat.repeat step n x.1)
    rw [same, forget step both same n x]
```

gocube sees to the `same` part: code can't look at a `proof var`, so the program can't depend on it.

## An Update that changes nothing

`roles` and `tenant` said that each `Update` gives the Website a new version. That starts another run, which does the same again, and it never ends. But if nothing is different, then the server does nothing:

```go
case Update(held, seen, rest, version, last):
	if !rest && held == c.Site.Held {
		return c // nothing is different, so the server does nothing, and nobody hears of it
	}
```

`rest` says whether something else is different that the model doesn't have, such as a label. As in [`rollout`](controllers/rollout), a request has to get closer as if there was nothing like that. So if your code writes a new label in each run, then it does go on forever, and gocube doesn't notice.

## What isn't proved, and what is trusted

- **That reads never go back.** It's true for a controller that reads from one cache. After a restart, a new cache could begin with an older copy, if it comes from an API server that is behind. The models believed this before, and now they use it once more.
- **That only this controller takes its finalizer off**, as before.
- `tenant` believes one thing less: that a version is never used twice. Its proof doesn't need that any more.
- **The rest of the parent** in `roles` and `tenant`, see above.

Still refused, though correct: `retry.OnError`, and two requests in one retry if the first one changes something.

## Does it work?

There are 23 variants of `bucket`, `roles` and `tenant` that add the finalizer or take it off, with a retry and without. The right ones go through. The ones that ignore an error are refused. So is a proof that believes the cache after the run has taken the finalizer off itself.

The simulated cluster from [lesson 26](LESSON-26.md) has `bucket` now, with a service for the buckets, somebody who deletes the Website and makes a new one, and finalizers of others. At no time may there be a bucket without a finalizer that says so. 30 variants ran there, each up to 6,000 times with failures, crashes and late caches:

| | gets there, leaves nothing behind | goes wrong |
|---|---|---|
| gocube accepts it | 12 | 0 |
| gocube refuses it | 3 | 15 |

The three are harmless: the same label in every run, and two retries that don't read the object again. `roles` and `tenant` aren't in that cluster yet, and neither are `publish` and `grants`.
