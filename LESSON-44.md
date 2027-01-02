# Lesson 44: Try again after a conflict

```sh
cd controllers
gocube build ./kube ./rollout ./bucket ./roles ./website
```

An `Update` with an old version gives a conflict. You can return that error, and then `Reconcile` runs again. Many controllers read the object again and retry on the spot:

```go
err := retry.RetryOnConflict(retry.DefaultRetry, func() error {
	if err := r.Get(ctx, req.NamespacedName, &site); err != nil {
		return err
	}
	site.Status.ReadyReplicas = deploy.Status.ReadyReplicas
	return r.Status().Update(ctx, &site)
})
return ctrl.Result{}, client.IgnoreNotFound(err)
```

gocube refused this, because no model said what `RetryOnConflict` does. Now all of them do, but for [`tenant`](controllers/tenant). It works for a status, for a finalizer and for a child.

## What the model says

The real one is a loop with a pause in it. So is the one in `model.cube`. gocube puts this in the place of each call, with your func in it, as it does for `CreateOrUpdate` ([lesson 28](LESSON-28.md)):

```go
trusted func retry.RetryOnConflict(backoff wait.Backoff, fn func() error) error {
	assert backoff.Steps > 0
	was := run
	for i := 1; i < backoff.Steps; i++
		invariant 1 <= i && (i == 1 || !run.Good) && kube.GoneOn(controller(), was, run)
	{
		if err := fn(); !apierrors.IsConflict(err) {
			return err
		}
	}
	return fn()
}
```

You don't have to write an invariant. This one says three things:

- **There is a first try**, also if `fn` is never called in the loop. If `Steps` is 0, then the real one gives up without calling `fn` at all. So gocube refuses `wait.Backoff{}`. For `DefaultRetry` and `DefaultBackoff`, the model says that there is at least one.
- **In a good run, there's no second try.** A good run reads what there is, and nobody is faster. So it gets no conflict.
- **A conflict has changed nothing.** With other errors, the request may have worked, and only the answer got lost. A conflict is an answer: the server says that it did nothing. `kube.Did` has that now.

## The theory: an invariant is a preorder

`kube.GoneOn(m, was, now)` was made for one call of `Get`. It says what others may have done in the meantime. Here it stands for any number of rounds. Why is that allowed?

Take any relation `R` between the state before a round and the state after it. For a loop, you need two things from it:

| | gocube proves | Lean | TypeScript |
|---|---|---|---|
| no round at all: `R(a, a)` | the invariant is true when the loop starts | `refl` | none |
| one more round: from `R(a, b)` and `R(b, c)` get `R(a, c)` | a round keeps the invariant | `trans` | none |

A relation with both is a **preorder**. If each round is in `R`, then so are all of them together:

```lean
theorem stays {S : Type} (R : S → S → Prop)
    (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (round : S → S) (step : ∀ s, R s (round s)) :
    ∀ (n : Nat) (s : S), R s (Nat.repeat round n s)
  | 0, s => refl s
  | n + 1, s => trans (stays R refl trans round step n s) (step _)
```

So "what others may do" has to be a preorder. That's easy to get wrong, and the first version for `rollout` was. With a `GenerationChangedPredicate`, its model says that others don't change the status unless they also change something that the controller hears of ([lesson 43](LESSON-43.md)):

1. Somebody changes the image, and the status is different too. That's allowed.
2. Somebody changes the image back. That's allowed.
3. Both together: only the status is different. That isn't allowed.

`R(a, b)` and `R(b, c)`, but not `R(a, c)`. gocube said that a round doesn't keep the invariant.

The way out is to remember that somebody heard. After step 1, the controller is in the queue, and it stays there. So `kube.Meanwhile` only asks for the rule about others as long as nothing is in the queue. That is a preorder, and `rollout` uses it. It's a common trick: if a relation isn't transitive, then something was forgotten on the way. Put that in the state.

## Which ones are refused

```go
// Ignores the error. After five conflicts the status is old, and nobody starts another run.
_ = retry.RetryOnConflict(retry.DefaultRetry, func() error { … })
return ctrl.Result{}, nil
```

```go
// Doesn't read it again, so the second try has the same old version as the first one.
return ctrl.Result{}, retry.RetryOnConflict(retry.DefaultRetry, func() error {
	return r.Update(ctx, &site)
})
```

The second one does no harm, because in the end there's another run. But the retry does nothing. gocube refuses it because nothing says what is in `site` after an error.

## One change in the checker

This was refused, in any loop:

```go
for i := 0; i < 3; i++ {
	var v any = p // can't prove that the next round of this loop still holds p
	fmt.Println(v)
}
```

After the first round, `p` is in an interface, so nobody may write to it any more. The next round was supposed to begin with the right to write, and that was gone. A retry has the same problem with `deploy.Spec.Replicas = &replicas`. Now gocube starts the loop again, as if `p` had been put in an interface right before it. That's fine if no round writes to `p`. If one does, or if you write to it after the loop, it's still refused.

## What isn't proved, and what is trusted

- **The body of `RetryOnConflict`** is believed, like the rest of `model.cube`. It's short, and you can compare it with the real one.
- **That a conflict has changed nothing.** This also goes for your own clients, such as `Buckets` in [`bucket`](controllers/bucket): if one of those changes something and then returns a conflict from the API server, the model is wrong.

Still refused, though correct:

- **Two requests in one retry**, if the first one changes something. The invariant says that a conflict has changed nothing, so each request needs its own retry.
- **`retry.OnError`**, and your own `Backoff` if gocube can't see that `Steps` is positive.
- **Adding a finalizer only if it's missing**, without looking whether the object is being deleted:

  ```go
  if controllerutil.AddFinalizer(&site, finalizer) {
  	return r.Update(ctx, &site)
  }
  return nil
  ```

  The model doesn't know that a second `Get` is never older than the first one. In `bucket`, leave the `if` out. In `roles`, which wants an `Update` to change something, return an error if `site.DeletionTimestamp != nil`.

It's slower, because your func is checked twice, in the loop and after it. `roles` with one retry took up to three and a half minutes in the tests, where several run at once. The others took about half a minute.

## Does it work?

There are 34 new variants: for a status, a finalizer and a Deployment. The simulated cluster ran three of `rollout`. The two that gocube accepts got there. The third has the predicate and an early return in its retry, and went wrong.
