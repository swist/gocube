# Lesson 26: Controllers that get there

```sh
cd controllers && gocube check patterns/39-settles.cube
```

Lesson 25 shows that a `Reconcile` doesn't panic, race or hang. It can still do nothing useful, or undo its own work for ever. What you want to know is this:

> If nobody changes what is asked for any more, then some time later the cluster matches it, and from then on it always does.

[Anvil](https://www.usenix.org/conference/osdi24/presentation/sun-xudong) (Sun and others, OSDI 2024) calls that *eventually stable reconciliation*, and proves it for controllers that are written in Rust. Now gocube has it too. Say what a match is, and put one line in the contract:

```go
// Cluster is what this controller makes.
pure type Cluster struct {
	Deployments map[types.NamespacedName]appsv1.Deployment
}

pure func upToDate(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[types.NamespacedName{Namespace: site.Namespace, Name: site.Name}]
	return ok && d.Spec.Replicas != nil && *d.Spec.Replicas == wanted(site)
}

checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	settles upToDate
{
	...
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {
		n := wanted(site)
		deploy.Spec.Replicas = &n
		return ctrl.SetControllerReference(&site, deploy, r.Scheme)
	})
	return ctrl.Result{}, err
}
```

`Cluster` has one map for each kind that matters. All of this is erased.

## One run at a time

The claim is about all time to come, but the proof isn't. A `Reconcile` starts from nothing: whatever the last run did, or if it crashed halfway, the next one reads the cluster again. So it's enough to look at a single run, twice:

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

The checker proves `gets` and `stays` from your code. `some` says that there will be a good run. That's partly an assumption, because nobody can prove that the network comes back. The other part is that something has to call `Reconcile` again, and that can be checked.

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
can't prove that upToDate holds at the end
    need  cluster.Deployments[req].Spec.Replicas != nil
    know  cluster.Deployments has req
    a run in which nothing fails can end here, and it can start from any state of the cluster.
```

If the Deployment is there already, nobody looks at what's in it. So a new number of replicas in the `Website` changes nothing.

## What wakes it

A run can go wrong and end quietly. Then the cluster is only right again if something starts another one. The checker reads your builder for that:

| What it finds | Why it matters |
|---|---|
| A kind that you read, without `For`, `Owns` or `Watches` | `nothing calls Reconcile again when that changes` |
| `log.Error(err, ...)` and then `return ctrl.Result{}, nil` | `if this fails, nothing may call Reconcile again. Return the error, or a RequeueAfter` |
| A `TerminalError` after a request that failed | the same, because nobody tries again after one |
| `Owns`, and an object without the owner reference | `Owns` doesn't look at those |

The last one has a corner that I got wrong myself. Many controllers do this:

```go
if apierrors.IsConflict(err) {
	return ctrl.Result{}, nil // somebody else was faster, so there will be another event
}
```

It's fine with `Watches`. With `Owns` it isn't, if the other one deleted your Deployment and made a new one. That has no owner reference, so its event isn't for you. My first version accepted this, and a random test found it.

## Old reads

`client.Get` reads from a cache, and that can be behind. So the second check takes everything that a run reads for an old state, with two exceptions.

**A version proves that something is current.** `Update` sends the `resourceVersion` that you read, and the server refuses it if there's a newer one. So if the update goes through, then what you read is what was there.

**What you never write stops changing.** Others stop at some time, and the caches catch up. After that, only your own writes can be behind. If your controller never touches the status of its Deployment, then what it reads there is up to date in the end. That's why this passes, although no version guards it:

```go
site.Status.ReadyReplicas = deploy.Status.ReadyReplicas
return ctrl.Result{}, r.Status().Update(ctx, &site)
```

`Create` has a guard too: the name is taken, or it isn't. With `GenerateName` there is none, and a run that reads an old list makes one Pod too many. So the checker asks for names that are the same in every run.

## Several runs

Some controllers take one step at a time, such as creating the Deployment now and copying its status in the next run. Then say how far there is to go:

```go
pure func steps(site api.Website, c Cluster) int {
	d, ok := c.Deployments[nameOf(site)]
	if !ok {
		return 2
	}
	if size(d) != wanted(site) {
		return 1
	}
	return 0
}

	settles upToDate
	decreases steps
```

A good run now has to end in a match, or with fewer steps to go. It also has to write something or ask for another run, because otherwise nobody takes the next step. And no write may ever make `steps` larger, whatever that run has read.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `settles upToDate` | it gets there, and stays there | `∃ t₀, ∀ t ≥ t₀, upToDate (site t) (cluster t)` | none |
| `settles upToDate` in Anvil's words | `□ desired ⇝ □ matches` | `(∀ t, desired t) → ∃ t₀, ∀ t ≥ t₀, ok t` | none |
| `decreases steps` next to it | each good run gets closer | a well-founded recursion on `steps` | none |
| `pure type Cluster struct { ... }` | what is on the server, for the proof only | `structure Cluster` | `type Cluster = { deployments: Map<string, Deployment> }` |

## The price

### 1. What you have to write

- **What a match is**, as a `pure func` of the object and the cluster. This is the part that people should read, because it's all that is proved. If it says less than you want, then so does the proof.
- **`Cluster`**, with the kinds that this depends on.
- **`decreases`**, if it takes several runs.
- **`SetupWithManager` in the same package**, as a checked func.

Helpers in your package need nothing extra. They are looked at again where they're called.

### 2. Correct code is refused

- **Pausing.** `if site.Spec.Paused { return }` ends without a match. Say so in `upToDate`, as in `site.Spec.Paused || ...`.
- **`Owns` for something that should be gone.** If somebody else makes it later, the controller isn't told. Use `Watches`.
- **`CreateOrPatch`.** `DeleteAllOf` works since [lesson 28](LESSON-28.md). `Patch` works with `client.MergeFrom`, and since [lesson 27](LESSON-27.md) with `client.Apply`.
- **A fixed name such as `"config"`** for what the controller makes. Two `Website`s would fight over it.
- **`GenerateName`**, and so a ReplicaSet as Kubernetes itself does it. That one counts what it expects to see, in memory.
- **Some ways of writing to the cluster in a loop.** One child for each item of a list works since [lesson 27](LESSON-27.md).
- **The client in a goroutine**, or in a func that is kept for later.
- **Changing your own Spec.** That's what the user asked for.

### 3. What isn't proved

- **How long it takes.**
- **That it's quiet afterwards.** A controller that writes the same thing again and again still matches. The server doesn't store an update that changes nothing, but a new timestamp each time goes on for ever.
- **That a Deployment gets its Pods.** The proof ends at what is on the server. The rest is up to other controllers.
- **What happens on the way there**, such as never having zero replicas for a moment. Anvil can prove such things too.
- **That two controllers don't fight.** Anvil can prove that as well.

### 4. What is trusted

- **That failures stop, and that others stop changing your objects.** Without that nobody gets there. Anvil assumes the same.
- **That the caches catch up and don't go back.** A controller that restarts and gets connected to an API server that is far behind can see the past again.
- **That the server stores what you send.** Defaults and webhooks can change it. If a webhook sets the replicas back, the proof doesn't know.
- **That what you delete is gone at once.** An object with a finalizer stays for a while.
- **That nobody else is the controller of your objects**, so that `SetControllerReference` works.
- **That no two of your own objects want the same child.** Names with `req.Name` in them are taken to be different. Since [lesson 28](LESSON-28.md), the namespace has to be in there too.
- **That the func in `EnqueueRequestsFromMapFunc` finds the right object**, and that a predicate doesn't leave out what matters. The checker doesn't look inside these. It does know `EnqueueRequestForObject`, which calls you with the name and namespace of the child itself. So that only counts for a child that is called the same as its owner.
- **`settles.go`, about 1,700 lines.** It has the rules for what the API server does, and the step from your code to `gets` and `stays`.

That last one is the real difference. Both trust a model of the API server. But in Anvil, the way from there to the claim is a proof of its own, which Verus checks. For the ReplicaSet controller, that makes [about 10,000 lines](https://github.com/anvil-verifier/anvil/tree/main/src/controllers/vreplicaset_controller), and fewer than 500 of them are the reconciler. Here you write one line, and the way is Go code that I wrote and tested. [Lesson 29](LESSON-29.md) starts to change that.

## Does it work?

`TestSettlesRandom` writes reconcilers at random, right and wrong ones, and runs each in 2,000 simulated clusters ([`controllers/simulate`](controllers/simulate)). Requests fail there, or fail after they've worked. The caches are late, the controller crashes between any two requests, and somebody else changes and deletes things. After a while that stops, and the controller has to get to a match and stay there.

In the last run, the checker accepted 45 of 120 programs, and all 45 got there and stayed. Of the 75 that it refused, 68 went wrong in the simulation, and 7 didn't. While I was working on this, 176 others were accepted and held as well.

It did find mistakes before that. Two early programs were accepted and got stuck, both because `Owns` doesn't see objects without the owner.

I also broke seven rules of the checker on purpose, one at a time. The random programs noticed six of them, though the one about conflicts only with another seed. Nothing noticed the seventh, which says that the status of a child only stops changing if you never write it. I haven't found a program that needs it.

`TestSettles` has about 40 more programs with typical mistakes, and correct ones that should pass.
