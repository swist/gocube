# Lesson 28: Finalizers, and controllers that delete

```sh
cd controllers && gocube build ./bucket ./roles
```

Somebody deletes a `Website`. If it has a finalizer, then it doesn't go yet. The server gives it a `DeletionTimestamp` and waits until your controller takes the finalizer off. That's the time for cleaning up what Kubernetes doesn't clean up by itself: children in another namespace or without one, and things outside of the cluster.

This lesson has one controller of each kind. [`bucket`](controllers/bucket/controller.cube) keeps a storage bucket for each `Website`, which isn't in the cluster at all:

```go
	bucket := bucketOf(req.NamespacedName)

	if !site.DeletionTimestamp.IsZero() {
		if !controllerutil.ContainsFinalizer(&site, finalizer) {
			return ctrl.Result{}, nil
		}
		if err := r.Buckets.Delete(ctx, bucket); err != nil {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&site, finalizer)
		return ctrl.Result{}, r.Update(ctx, &site)
	}

	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
	return ctrl.Result{}, r.Buckets.Create(ctx, bucket)
```

## Two claims

**Nothing is left behind.** At every time, if there's a bucket, then the finalizer is on:

```go
pure func safe(c World) bool { return c.Site.Held || !c.Bucket }
```

This has to hold whatever goes wrong: requests fail, the cache is old, the program crashes, and somebody deletes the `Website` at the worst moment.

**It gets there.** From some time on, a `Website` has its bucket, or it's deleted and the finalizer is off:

```go
pure func settled(c World) bool {
	if !c.Site.There {
		return true
	}
	if c.Site.Deleting {
		return !c.Site.Held
	}
	return c.Site.Held && c.Bucket
}
```

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `AlwaysSafe` | nothing is ever left behind | `∀ t, safe (at t)` | none |
| `GetsThere` | it's done at some time, and stays like that | `∃ t₀, ∀ t ≥ t₀, settled (at t)` | none |
| `trusted proof ownerOf(bucket string) types.NamespacedName` | a fact that only contracts talk about | `axiom ownerOf : String → Name` | `declare function`, but only for types |

Read the first claim backwards in time. Before the finalizer is on, it's off as well. So there may be no bucket then either, and **the finalizer has to be on before the first bucket is made**. The claim doesn't mention any order, and still the order follows from it.

## What it catches

**Making something before the finalizer is on.** If somebody deletes the `Website` between the two, the bucket stays for ever:

```
controller.cube:44:22: can't prove what Buckets.Create requires
    line  model.cube:432  requires ownerOf(name) != run.Key || allowed(run, Make())
```

**Taking it off too early**: without `Delete`, or if you ignore its error.

**Looking in the cache whether there's anything left.** This one is in many controllers, and it looks fine:

```go
err := r.Get(ctx, key, &role)
if apierrors.IsNotFound(err) {
	// nothing left, so take the finalizer off
}
```

`r.Get` reads from a cache. The controller may have made that role a moment ago, and the cache doesn't know yet. Call `Delete` without looking, which always asks the server.

**An ignored error** in the last `Update`. If it fails, nothing calls `Reconcile` again, and the `Website` hangs there for ever.

**A name that says too little.** With `req.Name` as the name of the bucket, `a/web` and `b/web` would share it. So a contract for `bucketOf` says that the name leads back to one `Website`. That's believed, and [`name.go`](controllers/bucket/name.go) says why it's true: `namespace + "." + name`, and a namespace can't have a dot. With a dash it would be wrong, because `a-b` + `c` and `a` + `b-c` give the same.

## Outside of the cluster

gocube knows nothing about buckets, and nothing about Kubernetes either. So there's no difference. You say what a call does to the world, in the same words as for a Deployment:

```go
	Create(ctx context.Context, name string) error // it's fine if it's there already
		requires reads(self)
		preserves owns(&run)
		requires ownerOf(name) != run.Key || allowed(run, Make())
		ensures ownerOf(name) == run.Key || run == old(run)
		ensures ownerOf(name) != run.Key || kube.Reached(controller(), old(run), run)
		ensures ownerOf(name) != run.Key || kube.Did(controller(), run, Make(), err)
```

From top to bottom: if this is our bucket, then the request has to be allowed. If it isn't ours, nothing changes for us. If it is, then others may have been faster, and then the request did what `Make()` does, or it failed.

One thing is different. Nobody tells the controller if the bucket goes away. So the model says that others leave it alone, and that's assumed.

## Two children that have no owner

[`roles`](controllers/roles/controller.cube) makes a `ClusterRole` and a `ClusterRoleBinding`. These have no namespace, so a `Website` can't be their owner. Labels say whose they are, and a func finds the `Website` for an event:

```go
checked func website(ctx context.Context, obj client.Object) []reconcile.Request
	requires obj != nil && frozen(obj)
	ensures asksFor(result, namedBy(obj))
{
	labels := obj.GetLabels()
	return []reconcile.Request{{NamespacedName: types.NamespacedName{Namespace: labels["website-namespace"], Name: labels["website"]}}}
}
...
		Watches(&rbacv1.ClusterRole{}, handler.EnqueueRequestsFromMapFunc(website)).
```

If it reads the wrong label, or returns nothing, that's refused. The old rules believed whatever such a func did. `Watches` with `EnqueueRequestForObject` is refused as well, because that would ask for a `Website` with the name of the role.

As with the hosts in [lesson 27](LESSON-27.md), the proof is about one child and doesn't say which of the two.

## `CreateOrUpdate`, without a rule for it

That is ordinary Go: a `Get`, your func, and then a `Create` or an `Update`. So the model says just that:

```go
trusted func controllerutil.CreateOrUpdate(ctx context.Context, c client.Client, obj client.Object, f controllerutil.MutateFn) (controllerutil.OperationResult, error) {
	key := client.ObjectKeyFromObject(obj)
	if err := c.Get(ctx, key, obj); err != nil {
		if !apierrors.IsNotFound(err) {
			return "unchanged", err
		}
		if err := f(); err != nil {
			return "unchanged", err
		}
		err := c.Create(ctx, obj)
		return "created", err
	}
	...
```

A `trusted func` with a body is new. Where you call it, gocube checks as if the body stood there, with your func in it. It's trusted because nobody compares it with the real one. The body is erased, and the program calls the real one.

## Correct code that is refused

- **A finalizer that somebody else adds**, such as a webhook.
- **More than one finalizer of your own** in a controller.
- **Finalizers without `controllerutil`**, as in `append(site.Finalizers, finalizer)`.
- **`Patch` for the finalizer.** The models only have `Update` with a version.
- **A cached read that's safe for another reason**, for example because the controller waits until its cache has caught up.
- **`DeleteAllOf`, and a `List` with a `Delete` for each item** while cleaning up. [Lesson 27](LESSON-27.md) has the loop, but no model has both.

The first version of this lesson had rules for some of these in the checker. They are gone, see [lesson 26](LESSON-26.md).

## What isn't proved, and what is believed

- **How long it takes.**
- **That others leave your finalizer alone**, and don't make things with your names. They may delete a role or change it, and the controller puts it back.
- **That a role that is deleted is gone at once.** `tenant` in [lesson 32](LESSON-32.md) waits until its child is really gone, and has a model for that.
- **That a request doesn't arrive long after the run that sent it.**
- **That the real buckets do what the contract says.** If the storage says no for ever, for example because a name isn't allowed, then the `Website` stays for ever.
- **For `roles`, that the two children come to rest together.** Each proof is about one, see [lesson 33](LESSON-33.md).

## Does it work?

The tests change `bucket` in 10 ways and its model in 12, and `roles` in 12 ways. All of these are refused, except for the one that is correct: `bucket` with its last step in a helper.

`bucket` takes about 3 seconds to check. `roles` takes 45, because `CreateOrUpdate` has several ways through it, and it's called twice.
