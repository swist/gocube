# Lesson 28: Finalizers, and controllers that delete

```sh
cd controllers && gocube check patterns/41-cluster-scoped.cube patterns/42-bucket.cube
```

Somebody deletes a `Website`. If it has a finalizer, then it doesn't go yet. The server gives it a `DeletionTimestamp` and waits until your controller takes the finalizer off. That's the time for cleaning up what Kubernetes doesn't clean up by itself: children in another namespace or without one, and things outside the cluster.

Two lines in the contract say what should come out:

```go
	settles upToDate
	finalizes cleanedUp
```

`cleanedUp` has the same parameters as `upToDate`:

```go
pure func cleanedUp(site api.Website, c Cluster) bool {
	b, ok := c.Bindings[types.NamespacedName{Name: nameOf(site)}]
	r, ok2 := c.Roles[types.NamespacedName{Name: nameOf(site)}]
	return (!ok || b.DeletionTimestamp != nil) && (!ok2 || r.DeletionTimestamp != nil)
}
```

The controller is the usual one:

```go
	if !site.DeletionTimestamp.IsZero() {
		return r.reconcileDelete(ctx, &site) // deletes both, then takes the finalizer off
	}
	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
	... // makes both
```

## What it says

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `finalizes cleanedUp`, first half | if the finalizer is off, everything is clean | `∀ t, ¬ hasFinalizer (site t) → cleanedUp (site t) (cluster t)` | none |
| `finalizes cleanedUp`, second half | once somebody deletes it, the finalizer comes off | `deleted (site t) → ∃ t₁ ≥ t, ¬ hasFinalizer (site t₁)` | `await deleted(site)`, if that surely ends |
| `trusted proof bucketGone(name string) bool` | a fact that only contracts talk about | `axiom bucketGone : String → Prop` | `declare function`, but only for types |

Read the first half backwards in time. Before the finalizer is on, it's off as well. So everything has to be clean then too, and **the finalizer has to be on before the first child is made**. You don't have to say that anywhere.

## How it works

The second half is about a good run, as in lesson 26. It starts with a `DeletionTimestamp` and any state of the cluster, and nothing fails. It has to end clean and without the finalizer.

The first half must hold whatever goes wrong. So there's a third kind of run, a careful one. It keeps two things apart:

```
                      what the run has read      what is on the server
r.Get(..., &site)     maybe old                  ?
r.Delete(ctx, role)   it failed                  maybe it worked anyway
r.Delete(ctx, role)   it worked                  gone, or still there with a DeletionTimestamp
r.Update(ctx, &site)  it worked                  the finalizer is off  ←  clean here?
```

At each write, the checker proves `finalizer on ∨ clean` for the right column.

## What it catches

**Making something before the finalizer is on.** If somebody deletes the `Website` between the two, then the child stays for ever:

```
the finalizer may not be on here. If somebody deletes the api.Website now, then nobody cleans up. Add it with an Update that works before this
```

**Looking in the cache whether there's anything left.** This one is in many controllers, and it looks fine:

```go
err := r.Get(ctx, key, &role)
if apierrors.IsNotFound(err) {
	// nothing left, so take the finalizer off
}
```

`r.Get` reads from a cache. The controller may have made that role a moment ago, and the cache doesn't know yet. Call `Delete` without looking, which always asks the server, or read with `mgr.GetAPIReader()`. The checker knows that a field is such a reader if it's only ever set to that.

**Gone, or on its way.** With `return !ok && !ok2` in `cleanedUp`, you get this:

```
cleanedUp may not hold yet when this takes the finalizer off. The ClusterRole that was deleted can have a finalizer of its own, and then it's still there, with a DeletionTimestamp. ...
```

If being on its way is good enough, say so as above. Otherwise wait: `Delete`, ask the server, and return a `RequeueAfter` while it's still there.

It also finds a finalizer that never comes off, an ignored error, a wrong label, and a controller that deletes only some of its children.

## Many children

`DeleteAllOf` works, and so does a `List` with a `Delete` for each item. So does one `Delete` per run:

```go
	for i := range all.Items {
		d := &all.Items[i]
		if !metav1.IsControlledBy(d, &site) || hasHost(site, d.Name) {
			continue
		}
		return ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, d))
	}
```

No single run gets to a match here. But each one makes one thing right that wasn't, and no write breaks one that was. There are only finitely many things, so it can't go on for ever. You don't write a `decreases` for that. In Lean it would be `Finset.card_lt_card`: a set that loses an element gets smaller.

The same goes for a loop over new objects, such as `for _, obj := range []client.Object{&a, &b}`. The checker takes them one by one, because they have different types.

## Outside of the cluster

The checker knows nothing about a bucket. So you say what the calls do, and that's believed:

```go
trusted proof bucketGone(name string) bool

pure type Buckets interface {
	Create(ctx context.Context, name string) error
		requires reads(self)
		ensures err != nil || !bucketGone(name)
	Delete(ctx context.Context, name string) error
		requires reads(self)
		ensures err != nil || bucketGone(name)
}

proof cleanedUp(site api.Website, c Cluster) bool { return bucketGone(bucketOf(site)) }
```

`!bucketGone(name)` marks a func that makes something. It's refused wherever the finalizer may not be on, also inside of helpers, and it makes the checker forget what it knew about buckets.

## The price

### 1. What you have to write

- **`cleanedUp`.** As with `upToDate`, people should read it, because only that is proved.
- **`GetAPIReader`**, or `Delete` without looking, where you had a cached read. That's one more request to the server.
- **A contract for each call that goes outside.**

### 2. Correct code is refused

- **Finalizers without `controllerutil`**, as in `append(site.Finalizers, finalizer)`, and more than one finalizer in a controller.
- **A finalizer that somebody else adds**, such as a webhook. The checker wants to see that it's on.
- **`client.RawPatch` and the typed `Apply`.** Use `Update`, or `Patch` with `client.MergeFrom`.
- **Names without the namespace.** `Name: site.Name` for a `ClusterRole` or a child in another namespace is refused, because `a/web` and `b/web` would share it. This is right if you know that no two are called the same, but the checker doesn't. It's fine if the type has `// +kubebuilder:resource:scope=Cluster`.
- **A cached read that's safe for another reason**, for example because the controller waits until its cache has caught up.
- **A list of new objects in a variable**, if they have different types. The list has to be in the `for` line itself.
- **Scaling by a number**, as a ReplicaSet does. That needs a count of the objects, and not only that there are fewer.

- **An error that you ignore while the object is being deleted.** With `_ = r.Update(ctx, &site)` for the last Update, the object can stay for ever if that fails, because nothing calls Reconcile again. The same goes for `return ctrl.Result{}, nil` after a failed cleanup. Return the error, or a `RequeueAfter`. The first version of this lesson accepted both.

### 3. What isn't proved

- **That it deletes nothing that belongs to somebody else.** Suppose the cache says that a child has your label, and somebody has taken it off since. Then `Delete` still deletes it. A `client.Preconditions` with the `ResourceVersion` prevents that. The checker accepts it, but doesn't ask for it.
- **That two names never meet.** `"a-b" + "-" + "c"` is the same as `"a" + "-" + "b-c"`. The checker only looks whether the namespace is in there.
- **That the Spec stays the same while it cleans up.** If `cleanedUp` only looks at the hosts that are in the Spec now, then a host that was removed before isn't in it. Labels are safer.
- **How long it takes**, as before.

### 4. What is trusted

- **`finalizes.go`, about 700 lines**: what the server does with finalizers, and that the claim follows from the three kinds of runs.
- **That what is on its way goes in the end.** A child whose own finalizer never comes off keeps your object there for ever, if you wait for it.
- **That others leave your finalizer alone**, and don't make things with your labels.
- **That caches don't go back**, and that a request doesn't arrive long after the run that sent it.
- **That calls outside work in the end.** In a good run, a trusted func that takes a `ctx` returns no error. If yours says no for ever, for example because a name isn't allowed, then the proof doesn't know.

## Does it work?

`TestSettlesRandom` writes deleting controllers too now, right and wrong ones. The simulated cluster has finalizers, on your object and sometimes on a child. It looks after each write whether something is left that nobody would clean up, and half of the time somebody deletes the object.

In the last run, the checker accepted 66 of 100 such controllers, and all 66 cleaned up in 2,000 simulated clusters each. Of the 34 that it refused, 32 went wrong in the simulation, and 2 didn't. While I was working on this, 82 others were accepted and held as well.

I also broke twelve of the new rules on purpose, and the tests noticed seven. For the other five I found no controller that only that rule refuses, so they may not be needed.

Another mistake was in `41-cluster-scoped` itself until later. It watched its roles with `EnqueueRequestForObject`, which asks for a Website that is called `website-shop-web`. There is none, so nobody would have put a deleted role back. That's refused now, and the pattern uses labels to find the Website.

While I was working on this, a real controller showed that lesson 26 had accepted wrong ones: with `Name: req.Name` and no namespace, two objects can fight over one child for ever. That's refused now.
