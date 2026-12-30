# Lesson 32: Finalizers, in the model

```sh
cd controllers
gocube build ./tenant
```

[Lesson 28](LESSON-28.md) proves things about finalizers with rules inside the checker. This lesson does it with a file that you can read, as in [lesson 30](LESSON-30.md). The checker still knows nothing about Kubernetes for it.

A Tenant gets a Namespace with the same name. If somebody deletes the Tenant, the controller deletes the Namespace, waits until it's really gone, and only then takes its finalizer off:

```go
	if !tenant.DeletionTimestamp.IsZero() {
		if !controllerutil.ContainsFinalizer(&tenant, finalizer) {
			return ctrl.Result{}, nil
		}
		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err // the watch says when it's gone
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
	}
```

| File | What's in it |
|---|---|
| [`controller.cube`](controllers/tenant/controller.cube) | the controller |
| [`model.cube`](controllers/tenant/model.cube) | what we believe about Kubernetes and the manager |
| [`time.cube`](controllers/tenant/time.cube) | the two proofs about time |

## The two claims

**Nothing is left behind.** At every time, if there's a Namespace, then the finalizer is on:

```go
pure func safe(c Cluster) bool { return c.Tenant.Held || !c.Space.There }
```

This holds whatever goes wrong. Requests can fail, the cache can be old, the program can crash, and somebody can delete the Tenant at the worst moment.

**It goes away.** From some time on, a Tenant has its Namespace, or it's deleted and the finalizer is off:

```go
pure func settled(c Cluster) bool {
	if !c.Tenant.There {
		return true
	}
	if c.Tenant.Deleting {
		return !c.Tenant.Held
	}
	return c.Tenant.Held && c.Space.There && !c.Space.Leaving
}
```

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `AlwaysSafe` | nothing is ever left behind | `∀ t, safe (at t)` | none |
| `GetsThere` | it's done at some time, and stays like that | `∃ t₀, ∀ t ≥ t₀, settled (at t)` | none |
| `ByCase(b, yes, no)` | look at a bool, and remember what it was | `if h : b then yes h else no h` | `b ? yes() : no()`, but it doesn't remember why |

## What each request has to keep

`AlwaysSafe` needs one thing from the controller, and that's what the contracts of the client ask for:

```go
pure func guarded(c Cluster, w Write) bool {
	switch w {
	case Update(held, seen, version, last):
		return held || !c.Space.There && (c.Tenant.Deleting || !c.Tenant.Held)
	case Create():
		return c.Tenant.Held
	case Delete():
		return true
	}
}
```

So the finalizer has to be on before there's a Namespace, and the Namespace has to be gone before the finalizer comes off.

The hard part is knowing that it's gone. This looks fine, and it's wrong:

```go
	err := r.Get(ctx, req.NamespacedName, &old) // reads from the cache
	if apierrors.IsNotFound(err) {
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant) // refused
	}
```

The controller may have made that Namespace a moment ago, and the cache doesn't know yet. `Delete` always asks the server. So if that says `IsNotFound`, it's really gone.

## It takes several runs

In lesson 30, one good run was enough. Here it isn't:

```
deleted:   the Namespace is there  →  it's on its way  →  it's gone  →  the finalizer is off
wanted:    an old one is on its way  →  the finalizer is on  →  the Namespace is there
```

`time.cube` has a proof for each arrow, and `ByCase` puts them together. Each arrow needs a good run, or the Namespace to go. No event goes back along one of them.

That also allows a controller to do one thing and come back later, which many do:

```go
	if controllerutil.AddFinalizer(&tenant, finalizer) {
		return ctrl.Result{}, r.Update(ctx, &tenant) // the change to the Tenant causes another run
	}
```

## Compared with `settles` and `finalizes`

I gave 19 versions of this controller to both. They agree on all of them: 5 correct ones are accepted, and 14 wrong ones are refused.

This is one of the wrong ones. `finalizes` used to accept it, and this comparison is how that came out:

```go
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		_ = r.Update(ctx, &tenant)
		return ctrl.Result{}, nil
```

If that `Update` fails, then nothing calls `Reconcile` again, and the Tenant stays there for ever. The model says so, because `Reconcile` has to end with the finalizer off, or with another run on its way.

## What it doesn't do

- **It covers one Tenant and one Namespace of the same name.** What's in the Namespace doesn't matter, and neither do labels.
- **It leaves out** `Patch`, `CreateOrUpdate`, `DeleteAllOf`, `List`, statuses and things outside of the cluster. `finalizes` can do these.
- **It only knows `For(&api.Tenant{})` and `Watches(&corev1.Namespace{}, &handler.EnqueueRequestForObject{})`** without options.
- **Helpers that get a client need a contract of their own.** `controllerutil.CreateOrUpdate` is refused until the model says what it does. While I wrote this lesson, I found that lesson 30 let such a call through as if it did nothing. That's fixed for both.

## What is assumed

- **Others leave your finalizer alone, and don't make a Namespace with this name.** They may delete it, and the controller makes it again.
- **A Namespace that is on its way goes in the end.** In real clusters one can hang for ever, because something in it has a finalizer that nobody takes off. Then the Tenant stays as well.
- **A good run comes** if the controller is called again and again: nothing fails, it reads what there is, and no Namespace goes while it runs.
- **A request doesn't arrive long after the run that sent it**, and a cache never goes back to something older.
- **What the proof asks for is what the contracts say.** `guards`, `kept` and `wakes` are used in both, but if you delete a line from a contract in the model, nothing complains.

## Does it work?

The model, the proofs or the controller is broken in 23 places, such as a cache that can forget the finalizer, or a server that says a Namespace is gone while it's still there. All 23 are refused.
