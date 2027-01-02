# Lesson 43: What the controller doesn't hear

```sh
cd controllers
gocube build ./kube ./rollout ./roles ./tenant
```

Two things that many controllers do were still refused in some of the models, though they're correct:

| What | Where it goes through now |
|---|---|
| `r.Status().Update(ctx, &site)` | [`rollout`](controllers/rollout) |
| `GenerationChangedPredicate` | `rollout`, [`roles`](controllers/roles) and [`tenant`](controllers/tenant), if you set `onlyGeneration` in the model |

Together, they also show a real mistake that is easy to make.

## Update for a status

[`rollout`](controllers/rollout) makes a Deployment, and copies its number of ready replicas to the status of the Website. It did that with a patch. This is the more common way:

```go
if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {
	return ctrl.Result{}, nil
}
site.Status.ReadyReplicas = deploy.Status.ReadyReplicas
return ctrl.Result{}, r.Status().Update(ctx, &site)
```

An `Update` sends the version that the object was read at. If that's an old one, then the server refuses it, `Reconcile` returns the error, and there will be another run. In the model, that's one more request and one line about when the server takes it:

```go
case Put(ready, seen, rest, version):
	return c.Site.Wanted && (seen == "" || seen == c.Site.Version) // or somebody was faster
```

You can also leave the `if` out, and send the `Update` in every run. If nothing is different, then the server changes nothing and nobody is called.

## The mistake

Now add the predicate. People do that so that the controller doesn't wake itself up with its own status:

```go
For(&api.Website{}, builder.WithPredicates(predicate.GenerationChangedPredicate{}))
```

With `onlyGeneration` set, gocube refuses the code from above:

```
controller.cube:60:10: can't prove what is ensured here
    line  controller.cube:31  ensures kube.Wakes(controller(), run.Now, …)
```

It stops at the `return` in the `if`. This can happen:

1. One replica is ready. The controller writes 1 to the status.
2. Two are ready. The Deployment has changed, so there's a run. It writes 2.
3. One is ready again, and there's another run. But the cache is late, and still has the Website from step 1. Its status says 1.
4. `1 == 1`, so the controller returns. The server still has 2.

Without the predicate, the cache gets the 2 a moment later, and that starts another run. With the predicate, a change of the status starts nothing. The status is wrong until something else happens.

Without the `if`, it's fine:

```go
site.Status.ReadyReplicas = deploy.Status.ReadyReplicas
return ctrl.Result{}, r.Status().Update(ctx, &site)
```

In step 4, this sends the old version. The server refuses it, and there's another run. A patch in every run isn't fine: `client.MergeFrom` compares with the same old copy, finds nothing to change, and sends an empty patch.

## The theory: functions on a quotient

The model has a func for what the controller hears:

```go
pure func differs(s, to Site) bool {
	return s.Wanted != to.Wanted || s.UID != to.UID || s.Image != to.Image ||
		!onlyGeneration && (s.Ready != to.Ready || s.Version != to.Version)
}
```

Turn it around. `!differs(a, b)` says that the controller can't tell `a` and `b` apart. That's an equivalence relation: each Site is like itself, it goes both ways, and it goes through a third one. If you treat Sites that are alike as the same one, you get a new type, the **quotient**. Each value of it is a whole class of Sites.

When nothing is in the queue, the cache only promises this much:

```go
ensures … kube.Missed(run) || !differs(viewSite(*s), run.Now.State.Site)
```

So what you've read isn't the Site. It's some member of the right class. A func on a quotient has to give the same answer for all members of a class, or it isn't a func on the quotient at all:

- "Which image does it want?" gives the same answer for all of them. You can decide that from the cache.
- "Is its status 1?" doesn't. The predicate has put the Sites with status 1 and with status 2 in the same class.

| | gocube | Lean | TypeScript |
|---|---|---|---|
| alike | `!differs(a, b)` | `a ≈ b` | none |
| the quotient | none, only the relation | `Quotient s` | none |
| the class of a value | none | `⟦a⟧` | none |
| a func on it needs | `ByLogic` from `!differs(a, b)` | the last argument of `Quotient.lift` | none |

Lean asks for that proof before it gives you the func:

```lean
structure Site where
  image : String
  ready : Nat

instance alike : Setoid Site where
  r a b := a.image = b.image
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def image : Quotient alike → String :=
  Quotient.lift Site.image (fun _ _ same => same)

-- Site.ready doesn't work here. You'd have to prove a.ready = b.ready from a.image = b.image.
```

In cubical type theory, a quotient is a type with two kinds of constructors. One makes a class from a value, and the other makes a path between two classes if their values are alike. A func on it says what it does with both, and for the path it has to give a path between the two answers. So `Site.ready` isn't forbidden by a rule about quotients. There just is no path from 1 to 2.

Why does the `Update` work, if the code can't tell the versions apart either? It doesn't have to. It sends the version along and leaves the question to the server, which has the Site and not just its class.

`kube.Model` has the same idea in its law `Quiet`. If somebody else changes something that the controller doesn't hear of, then a settled state has to stay settled. For `rollout` with the predicate, that's wrong if others can write the status too. So with `onlyGeneration`, its model says that they don't.

## roles and tenant

These two have a finalizer. With the predicate, the controller doesn't hear that its own finalizer is on, as in [lesson 40](LESSON-40.md). So they have to go on in the same run, and they do. If you return after that `Update`, then gocube refuses it.

`tenant` needed one more thing. Its proof `GoesOn` said that an unsettled Tenant always has somebody at work on it, whatever a request does, because every request wakes the controller. That isn't true any more. So the proof now uses `guards` as well, which says that no request takes the finalizer off too early.

## One change in the checker

Go panics if you compare two interfaces that have the same type inside, if values of that type can't be compared. So gocube refuses `a == b` for interfaces if the program puts such a type in one. A `GenerationChangedPredicate` has funcs in it, and the model of `rollout` compares the options of a `Patch`, so the two didn't go together, though a predicate never is an option of a `Patch`. Now gocube asks for each interface on its own, and skips types that don't have its methods. If what is in one has an interface in it, then it asks for that one too, because Go compares those as well. This has nothing to do with Kubernetes. A program that compares two predicates is still refused.

## What isn't proved, and what is trusted

- **That nobody else writes the status**, if you set `onlyGeneration` in `rollout`. If somebody does, nothing repairs it.
- **The rest of the status.** The model only knows the replicas. If you also write a condition with the current time, then each run changes something, and starts the next one. gocube doesn't notice.
- **That nobody can add a finalizer to an object that's being deleted.** The server sees to that, and `roles` and `tenant` now believe it.
- **What the predicate lets through**: whatever comes, goes, is deleted or has a new spec.

Still refused, though correct:

- `Status().Update` with options, and for a Website in the other models. They have no status.

[Lesson 44](LESSON-44.md) has `retry.RetryOnConflict`, and [lesson 45](LESSON-45.md) has an `Update` of the parent in every run for `roles` and `tenant`.

## Does it work?

The simulated cluster ran `rollout` in seven more ways. gocube accepts three of them, and these got there. The other four went wrong, among them the `if` with the predicate. Ignoring the error of an `Update` needed more than 5,000 runs to go wrong, so the ones that gocube refuses now get 6,000. `roles` and `tenant` aren't in that cluster.
