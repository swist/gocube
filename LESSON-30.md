# Lesson 30: The same, with the real client

```sh
cd controllers
gocube build ./website
```

[Lesson 29](LESSON-29.md) had the cluster in a file that you can read, but its controller used a small `API` that I made up. This one is an ordinary controller. It uses `client.Client` from controller-runtime, and makes one Deployment for each Website:

| File | What's in it |
|---|---|
| [`controller.cube`](controllers/website/controller.cube) | the controller |
| [`model.cube`](controllers/website/model.cube) | what we believe about Kubernetes, about 250 lines |
| [`time.cube`](controllers/website/time.cube) | the proof that it gets there and stays there |

`settles` isn't used, and the checker has no rule about Kubernetes for any of this.

## What you write in the controller

Three lines, between the signature and the body of `Reconcile`. The body is Go as you know it.

```go
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	preserves owns(&run)
	ensures !run.Good || run.Key != req.NamespacedName || kept(run.Now, Finishes())
```

The last one says: if this was a good run, and it was about our Website, then the cluster matches at the end. A run is good if nothing fails and it reads what there really is.

## A variable that only proofs see

`run` is new:

```go
pure type Run struct {
	Now  Server               // what the server has at this moment
	Key  types.NamespacedName // the Website that this is about
	Good bool                 // nothing fails, and what it reads is what there is
}

proof var run Run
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
		return !isIt(*d, run.Key) || kept(run.Now, Arrives(Update(viewDeploy(*d), d.ResourceVersion, ...)))
	})
```

Read it as: if this is our Deployment, then this request must not break a match. Afterwards `run.Now` is either what it was, or `after(..., Arrives(Update(...)))`, which is what the server makes of it.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `proof var run Run` | a value that only proofs see | none in plain Lean, ghost state in Verus | `declare const run: Run`, but code could use that |
| `whenIs(x, func(p *T) bool { return P })` | if there's a `*T` in `x`, then `P` | `∀ p, x = .t p → P p` | `x instanceof T ? P : true` |
| `kept(s, e)` | the controller did what it has to do | a `Prop` about one step | none |

## The contracts and the proof use the same words

In lesson 29 you had to compare the contracts with the theorem yourself. Now both call the same two funcs: `kept` is what the controller has to do, and `after` is what the server does. If you change one of them, the code and the proof about time are both checked again.

Two things are still up to the reader: that each contract for a request really asks for `kept`, and that `Reconcile` has its `ensures`. If you delete one of these lines, nothing complains.

## Compared with `settles`

I wrote 19 versions of this `Reconcile` and gave each to both. They agree on 15:

| Version | Model | `settles` |
|---|---|---|
| the one in the file, and three other correct ones | yes | yes |
| 11 wrong ones, such as only scaling up, forgetting the image, or deleting it before making it again | no | no |
| ignores an error of `Update` | **yes** | no |
| never sets the owner on a Deployment that is there already | **yes** | no |
| only changes the Deployment if needed, and doesn't look at the owner for that | **yes** | no |
| creates it if `Get` fails for any reason | **yes** | no |

The first three are real mistakes that the model doesn't see. All of them are about waking up. Take this one:

```go
deploy.Spec.Replicas = &replicas
return ctrl.Result{}, r.Update(ctx, &deploy) // the owner may be missing
```

If somebody else made this Deployment, then it has no owner, and `Owns(&appsv1.Deployment{})` doesn't call `Reconcile` when it changes. The proof about time *assumes* that a good run comes. `settles` checks that something causes one. My own first version had this mistake, and `settles` found it.

The fourth may well be fine. If `Get` fails and the Deployment is there, `Create` says so, and that error causes another try. `settles` refuses it anyway.

So `settles` is still the one to use. It knows more, and needs less from you.

## What it doesn't do

- **It covers one Website with one Deployment**, and of these only the replicas and the image. Labels or ports could be wrong and it wouldn't say so.
- **It leaves out** `List`, statuses, finalizers, server-side apply and several children. `Patch` and `DeleteAllOf` are refused, and so is a change to the Website itself.
- **It starts when the others have stopped**, and the caches have seen what they did. From then on it only allows for old reads of what the controller did itself, failed requests and crashes.
- **It doesn't check that something wakes the controller.**
- **It knows Websites and Deployments.** After a `Create` or `Update` of any other type, such as a ConfigMap, nothing is known about the cluster any more. So correct code that writes one of those last is refused.
- **The model stays in the Go that comes out.** Its types and `pure func`s are ordinary Go, so `model.go` has them, and nothing calls them. The contracts and proofs are erased.

## What is trusted

- **The contracts in `model.cube`**, and what it says that the server does. If you think that Kubernetes does something else, change it there and run it again.
- **The checker**, with about 200 new lines for `proof var` and `whenIs`. They know nothing about Kubernetes.

One rule there is worth knowing. An interface can hide that a method uses a `proof var`:

```go
pure type Job interface { Run() }      // says nothing of run
var j Job = &Deleter{client}           // whose Run does use it
j.Run()                                // refused: this would change run, and nobody would know
```

The manager calls `Reconcile` through such an interface, and that's fine, because no proof here goes through the manager.

## Does it work?

- The model, the theorem or the contract of `Reconcile` is broken in 13 places, such as a server that ignores an update, or a crash that counts as a good run. All 13 are refused.
- Another 18 tests try to get something wrong through `proof var` and `whenIs`. Two of the things that I tried first went through: the interface above, and a `DeleteAllOf` after the last `Update`. Both are refused now.
