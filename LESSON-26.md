# Lesson 26: Controllers that get there

```sh
cd controllers && gocube build ./website
```

Lesson 25 shows that a `Reconcile` doesn't panic, race or hang. It can still do nothing useful, or undo its own work for ever. What you want to know is this:

> If nobody changes what is asked for any more, then some time later the cluster matches it, and from then on it always does.

[Anvil](https://www.usenix.org/conference/osdi24/presentation/sun-xudong) (Sun and others, OSDI 2024) calls that *eventually stable reconciliation*, and proves it for controllers that are written in Rust. This lesson is about the idea, and about the mistakes that it finds. The next two have more controllers. Lessons [29](LESSON-29.md), [30](LESSON-30.md) and [33](LESSON-33.md) then show how the proof is made.

gocube itself knows nothing about Kubernetes. What the API server does, what a cache may show, and what "gets there" means are all in `.cube` files next to the controller, and you can read and change them. One small thing is left in its Go code, and it isn't about clusters: a type with the methods `DeepCopy` and `DeepCopyInto`, as Kubernetes generates them, is believed to copy itself.

## What you say

First, what the controller is for. This is for one that makes a Deployment for each `Website`:

```go
pure func matches(c Cluster) bool {
	return !c.Site.Wanted ||
		c.There && c.Deploy.Scaled && c.Deploy.Replicas == c.Site.Replicas && c.Deploy.Image == c.Site.Image
}
```

Then the contract of `Reconcile`. These lines are the same for every controller:

```go
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	preserves owns(&run)
	requires about(run, req.NamespacedName)
	ensures kube.Kept(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
```

`Kept` says that a good run ends in a match. `Wakes` says that any other run is followed by another one. The body is ordinary Go, and all of the rest is erased.

## One run at a time

The claim is about all time to come, but what gocube asks of your code isn't. A `Reconcile` starts from nothing: whatever the last run did, or if it crashed halfway, the next one reads the cluster again. So it's enough to look at a single run, twice:

```
a good run    any state ─────────────▶ Reconcile ─────────────▶ a match
              nothing fails, and what it reads is what there is

any run       a match ──write──▶ a match ──write──▶ a match
              it may read something old, fail, or crash after any write
```

The first one gets there, the second one stays there. In Lean, this is all that's left to do about time:

```lean
theorem settles (good ok : Nat → Prop)
    (gets  : ∀ t, good t → ok (t+1))
    (stays : ∀ t, ok t → ok (t+1))
    (some  : ∃ t, good t) :
    ∃ t₀, ∀ t ≥ t₀, ok t := by
  obtain ⟨t, h⟩ := some
  refine ⟨t+1, fun u later => ?_⟩
  induction later with
  | refl => exact gets t h
  | step _ before => exact stays _ before
```

gocube proves `gets` and `stays` from your code. `some` says that there will be a good run. Part of that is an assumption, because nobody can prove that the network comes back. The other part is that something has to call `Reconcile` again, and that's what `wakes` is for.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `matches(c)` | what the controller is for | `ok` | `(c: Cluster) => boolean` |
| `kube.Kept(..., kube.Ends(...))` | if this was a good run, it ends in a match | `gets` | none |
| `kube.Kept(..., kube.Arrives(w))` | this request breaks no match | `stays` | none |
| `kube.Wakes(..., kube.Ends(...))` | it's done, or it will be called again | none | none |

## The usual mistake

Pattern 4 of the last lesson creates the Deployment if it's missing. Most controllers start like that, and it's wrong:

```go
err := r.Get(ctx, req.NamespacedName, &deploy)
if apierrors.IsNotFound(err) {
	...
	return ctrl.Result{}, r.Create(ctx, d)
}
return ctrl.Result{}, err
```

```
controller.cube:67:9: can't prove what is ensured here
    line  controller.cube:28  ensures kube.Kept(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
    need  ...
```

If the Deployment is there already, nobody looks at what's in it. So a new number of replicas in the `Website` changes nothing. The second line names the promise that doesn't hold. Under `need` it's spelled out with everything that `kept` stands for, and that's long. I found it more useful to look at the line of code and at the promise, and to ask which run breaks it.

## What calls it again

A run can go wrong and end quietly. Then the cluster is only right again if something starts another one. These are refused:

| Mistake | Why |
|---|---|
| no `Owns(&appsv1.Deployment{})` in `SetupWithManager` | nobody tells the controller if somebody changes the Deployment |
| `_ = r.Update(ctx, &deploy)` and then `return ctrl.Result{}, nil` | if that fails, nothing calls it again |
| a Deployment without the owner reference | `Owns` doesn't look at those |
| "it looks fine, so I stop", without a look at the owner | the cache may be old, and then nobody says so |

The third one has a corner that I got wrong myself, when I first wrote these rules. Many controllers do this:

```go
if apierrors.IsConflict(err) {
	return ctrl.Result{}, nil // somebody else was faster, so there will be another event
}
```

With `Owns` that isn't always so. The other one may have deleted your Deployment and made a new one. That has no owner reference, so its event isn't for you.

## Old reads

`client.Get` reads from a cache, and that can be behind. So for "it stays there", what a run reads may be old. Two things help:

**A version proves that something is current.** `Update` sends the `resourceVersion` that you read, and the server refuses it if there's a newer one. So if the update goes through, then what you read is what was there.

**A name is taken, or it isn't.** So `Create` can't make a second one. With `GenerateName` it can, and a run that reads an old list makes one Pod too many.

## What it doesn't say

- **How long it takes.**
- **What happens on the way there**, such as never having zero replicas for a moment. Anvil can prove such things too.
- **That a Deployment gets its Pods.** The proof ends at what is on the server.
- **That two controllers don't fight.** Anvil can prove that as well.
- **Anything that isn't in `matches`.** If that says less than you want, then so does the proof. So it's the part that people should read.

## What is assumed

- **Failures stop at some time, and others stop changing your objects.** Without that nobody gets there. Anvil assumes the same.
- **The caches catch up and don't go back.** A controller that restarts and gets connected to an API server that is far behind can see the past again.
- **The server stores what you send.** Defaults and webhooks can change it. If a webhook sets the replicas back, the proof doesn't know.
- **The model is right.** It's 300 to 530 lines for each controller here, in `model.cube`, and 250 that they share in [`kube`](controllers/kube).

## These rules used to be in the checker

Until December 2026, gocube had two keywords for this, `settles` and `finalizes`, and nearly 4,000 lines of Go that knew what the API server does. You wrote one line, and that was it. They are gone, for two reasons. Nobody could read what was believed without reading the checker. And the step from single runs to "from then on" was Go code that I had tested, and not a proof.

It now takes more work, and some things aren't covered any more:

- **Each controller has a model.** For a new one, copy the package that is closest and change what is different. That's 300 to 460 lines, most of them about what a request does to your types. The queue, the runs and the proof about time are shared ([lesson 36](LESSON-36.md)).
- **A type that isn't in the model has to be added** before a controller may change it.
- **Loops need invariants that you write**, see [lesson 27](LESSON-27.md). `settles` found those itself.
- **Not in any model at first**: [lesson 43](LESSON-43.md) has `Update` for a status, and [lesson 44](LESSON-44.md) has `RetryOnConflict`. ([Lesson 40](LESSON-40.md) has `CreateOrPatch`, `DeleteAllOf`, merge patches, lists by label, several finalizers and one delete per run.) You can add what a contract says about each of them in your `model.cube`, without changing gocube.
- **The errors are longer**, as above.

## Does it work?

The models can be wrong too. So there's a second cluster, written in Go, that doesn't know them ([`controllers/simulate`](controllers/simulate)). Requests fail there, or fail after they've worked. The caches are late, the controller crashes between any two requests, and somebody else changes and deletes things. After a while that stops, and the controller has to get to a match and stay there.

`TestSimulate` runs 28 controllers in 3,000 such clusters each: `website`, `hosts` and `rollout` as they are, and 25 other ways to write `website`. gocube accepts nine of them, and all nine got there and stayed. It refuses 19. Of these, 18 went wrong, and the other one makes a Deployment with a fixed name, which can't go wrong in a cluster with a single Website.

The three controllers with finalizers aren't in there, because that cluster only has Websites and Deployments. There used to be a test that wrote hundreds of controllers at random, and this one doesn't do that.
