# Lesson 30: The same, with the real client

```sh
cd controllers
gocube build ./website
```

[Lesson 29](LESSON-29.md) had the cluster in a file that you can read, but its controller used a small `API` that I made up. This one is an ordinary controller. It uses `client.Client` from controller-runtime, and makes one Deployment for each Website:

| File | What's in it |
|---|---|
| [`controller.cube`](controllers/website/controller.cube) | the controller |
| [`model.cube`](controllers/website/model.cube) | what we believe about Kubernetes for this controller, about 330 lines |
| [`kube`](controllers/kube) | what all controllers share: the queue, the runs, and the proof that it gets there and stays there. See [lesson 36](LESSON-36.md) |

gocube has no rule about Kubernetes for any of this.

## What you write in the controller

Five lines, between the signature and the body of `Reconcile`. The body is Go as you know it.

```go
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	preserves owns(&run)
	requires run.Key == req.NamespacedName
	ensures kube.Kept(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
```

The first one of these says that this run is for the Website that the proof is about. `controller()` is the model of this controller, in `model.cube`. The last two lines say:

- **`Kept`**: if nothing failed and it read what there really is, then the cluster matches at the end.
- **`Wakes`**: however the run went, the cluster matches at the end, or `Reconcile` will be called again.

## A variable that only proofs see

`run` is new:

```go
// in kube
pure type Run[S, K any] struct {
	Now    World[S] // what there is at this moment, and whether another run is due
	Before World[S] // right before the last request arrived
	Key    K        // what this is about
	Calm   bool     // nobody else changes anything, and the caches know what others did before
	Good   bool     // also nothing fails, and what it reads is what there is
}

// in website
proof var run kube.Run[State, types.NamespacedName]
```

No Go code can know what the server has right now, but a contract has to talk about it. A `proof var` is for that. It's gone when the program runs, so code that uses it is refused:

```
run is a proof var, so it isn't there when the program runs. Only contracts can use it
```

It's memory like any other. A func that needs it says `owns(&run)`, and whatever is known about it comes from the contracts of the client.

## What the client does

These contracts are in `model.cube` and take the place of the ones that come with gocube. `Update` takes any object, and what it does to the cluster depends on which type that has. That's what `whenIs` is for:

```go
Update(ctx context.Context, obj client.Object, opts ...client.UpdateOption) error
	requires whenIs(obj, func(d *appsv1.Deployment) bool {
		return !isIt(*d, run.Key) || kube.Allowed(controller(), run, Update(viewDeploy(*d, ...), d.ResourceVersion, ...))
	})
```

Read it as: if this is our Deployment, and nobody else is changing things, then this request must not break a match. Another contract says what the server makes of it, with the same words as the proof.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `proof var run kube.Run[...]` | a value that only proofs see | none in plain Lean, ghost state in Verus | `declare const run: Run`, but code could use that |
| `whenIs(x, func(p *T) bool { return P })` | if there's a `*T` in `x`, then `P` | `∀ p, x = .t p → P p` | `x instanceof T ? P : true` |
| `kube.Kept(m, s, e)` | the controller did what it has to do | a `Prop` about one step | none |

## Who calls Reconcile again

`World` is the state of the cluster, with a field for the queue:

```go
	Due bool // whether another run will start
```

It becomes true if the program starts, if `Reconcile` returns an error or a `RequeueAfter`, if somebody changes the Website, and if somebody changes a Deployment that has the Website as its owner. It also counts a change that the watch hasn't told the controller about yet.

The last one is where controllers go wrong. This is a run that reads something old and stops, because everything looks fine:

```go
if *deploy.Spec.Replicas == replicas {
	return ctrl.Result{}, nil
}
```

If the Deployment has our owner, then that's fine: it has changed since, so the controller will hear of it. If it hasn't, then nobody calls. So this is refused, and it goes through if the condition also has `metav1.IsControlledBy(&deploy, &site)`.

The proof in `kube` goes like this:

1. At every time, the cluster matches, or a run is going on, or one is due. In Lean that's an induction for `∀ t, goingOn (at t)`.
2. So as long as it doesn't match, there's always another run.
3. If that goes on for long enough, then one of them is a good one, and a good one ends in a match. That one of them is good is assumed.
4. Nothing breaks the match after that.

The model listens to what your code really asks for. `Complete` needs both lines here:

```go
	return ctrl.NewControllerManagedBy(mgr).
		For(&api.Website{}).
		Owns(&appsv1.Deployment{}).
		Complete(r)
```

Without `Owns`, or with a predicate that could leave something out, you get:

```
can't prove what builder.Builder.Complete requires
    need  hearsDeployments(...)
```

## The contracts and the proof use the same words

In lesson 29 you had to compare the contracts with the theorem yourself. Now both use the same words: `Kept` and `Wakes` are what the controller has to do, and `takes` and `changed` are what the server does. If you change one of them, the code and the proof about time are both checked again.

If you forget one of the contracts of `Reconcile`, that's noticed as well. The manager only takes a `Reconciler`, and the model says what one has to promise:

```go
trusted type reconcile.Reconciler interface {
	Reconcile(ctx context.Context, req reconcile.Request) (reconcile.Result, error)
		preserves owns(&run)
		requires run.Key == req.NamespacedName
		ensures kube.Kept(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
		ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
}
```

Leave out `Wakes` in the controller, and `Complete(r)` is refused:

```
controller.cube:82:12: *Reconciler can't be used as reconcile.Reconciler, because its method Reconcile doesn't do without the right to change memory, as in reconcile.Reconciler.Reconcile: can't prove what is ensured here
```

One thing is still up to the reader: that each contract for a request in `model.cube` really asks for `Allowed`. If you delete one of those lines, nothing complains.

## What it doesn't do

- **It covers one Website with one Deployment**, and of these only the replicas and the image. Labels or ports could be wrong and it wouldn't say so.
- **It leaves out** `List`, statuses, server-side apply and several children. Lessons [27](LESSON-27.md) and [28](LESSON-28.md) have those, each in a model of its own. `Patch` and `DeleteAllOf` are refused, and so is a change to the Website itself.
- **It assumes that failures stop.** [Lesson 33](LESSON-33.md) says exactly what is assumed. A request that always fails, such as an image name that a webhook refuses, isn't something that a proof can help with.
- **The match only stays if the others have stopped**, and the caches have seen what they did. Being called again doesn't need that.
- **It only knows `For` and `Owns` without options.** A handler of your own with `Watches` doesn't count, and `WithEventFilter` and `TerminalError` are refused.
- **It takes a while.** The package needs about 5 seconds, and some of the others up to 45.
- **It knows Websites and Deployments.** After a `Create` or `Update` of any other type, such as a ConfigMap, nothing is known about the cluster any more. So correct code that writes one of those last is refused.
- **The model stays in the Go that comes out.** Its types and `pure func`s are ordinary Go, so `model.go` has them, and nothing calls them. The contracts and proofs are erased.

## What is trusted

- **The contracts in `model.cube`**, and what it says that the server, the caches and the queue do. If you think that Kubernetes does something else, change it there and run it again.
- **The checker**, with about 200 new lines for `proof var` and `whenIs`. They know nothing about Kubernetes.

One rule there is worth knowing. An interface can hide that a method uses a `proof var`:

```go
pure type Job interface { Run() }      // says nothing of run
var j Job = &Deleter{client}           // whose Run does use it
j.Run()                                // refused: this would change run, and nobody would know
```

The manager calls `Reconcile` through such an interface, and that's fine, because no proof here goes through the manager.

## Does it work?

- The model or the contract of `Reconcile` is broken in 16 places, such as a server that ignores an update, or a `SetupWithManager` without `Owns`. All 16 are refused. What is shared is broken in another 16, such as a crash that empties the queue.
- Another 18 tests try to get something wrong through `proof var` and `whenIs`. Two of the things that I tried first went through: the interface above, and a `DeleteAllOf` after the last `Update`. Both are refused now.
