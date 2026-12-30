# Lesson 40: More ways to write a controller

```sh
cd controllers
gocube build ./kube ./bucket ./publish ./grants ./hosts ./website
```

gocube refused a few common ways to write a controller, though nothing is wrong with them. These go through now:

| What | Where |
|---|---|
| one step in each run: add the finalizer, return, and go on when the update starts the next run | [`bucket`](controllers/bucket) and all others with a finalizer |
| an `Update` in every run, also if nothing is different | `bucket` |
| `Patch` with `client.MergeFrom`, for finalizers | `bucket`, [`publish`](controllers/publish) |
| `Patch` with `client.MergeFrom` for a child, and `CreateOrPatch` | [`website`](controllers/website), [`hosts`](controllers/hosts) |
| two finalizers of your own | `publish` |
| only listening to changes of the spec, with `GenerationChangedPredicate` | `website` and `hosts`. For `bucket`, `publish` and `grants`, set `onlyGeneration` in the model |
| one child in each run: delete one, return, and go on when that starts the next run | [`hosts`](controllers/hosts), `grants` |
| children found by their labels, with `List` and `DeleteAllOf` | [`grants`](controllers/grants) |

All of it is in `.cube` files. The checker only got one new line, about who may describe `DeepCopy`.

## One step in each run

```go
if controllerutil.AddFinalizer(&site, finalizer) {
	return ctrl.Result{}, r.Update(ctx, &site) // the rest is for the next run
}
```

The rule was: if nothing fails in a run, then it's settled at the end. This run ends without a bucket, so it was refused.

The rule only has to make sure that it gets there. Now it's: at the end it's settled, **or this run has brought it closer**. `World` has a new field for that:

```go
Helped bool // whether a request has brought it closer since that run started
```

A run that does nothing, though there's something left to do, is still refused. So is one that asks for another run and never does more:

```go
return ctrl.Result{RequeueAfter: time.Second}, nil // refused: the next run could do the same
```

### Why it still ends

The proof counts down, and something has to get smaller each time. `steps` alone isn't enough now. It goes down in the middle of a run, and when that run ends, nothing is left that could go down. But the proof needs that end to count.

So the number is a pair: first `steps`, and then whether the run has helped and still has to end. In Lean you'd write the pair, and compare it like words in a dictionary:

```lean
termination_by (steps, if helped then 1 else 0)
```

- A request helps: `(2, 0)` becomes `(1, 1)`. The first number went down.
- That run ends: `(1, 1)` becomes `(1, 0)`. The second one did.
- `(0, 0)` is settled.

gocube has no pairs for this, so [`theorem.cube`](controllers/kube/theorem.cube) makes one number out of them: `2*steps + 1` if the run has helped, and `2*steps` if not. When I tried that, it was refused at first, and rightly: `2*steps` can overflow. So `Counts` now also says that there are at most a million steps.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `leftOf(steps, helped)` | the pair as one number | `Prod.Lex`, the order on pairs | none |
| `Helped` in `World` | something that only the proof knows | a `ghost` field, as in Verus | none |

## With a predicate, one step isn't enough

Many controllers only want to hear of a Website if its spec changes:

```go
For(&api.Website{}, builder.WithPredicates(predicate.GenerationChangedPredicate{}))
```

The server gives an object a new generation if its spec changes, and also if somebody deletes it. A finalizer doesn't change it. So this, which was fine a moment ago, now stops too early:

```go
if controllerutil.AddFinalizer(&site, finalizer) {
	return ctrl.Result{}, r.Update(ctx, &site) // refused: nobody will start the next run
}
```

The controller adds its finalizer, hears nothing, and never makes the bucket. It's `kube.Wakes` that can't be proved here. Do both in one run, or come back with `RequeueAfter`.

`website` and `hosts` have no finalizer, and only look at the spec, so there the predicate is just fine. For the others, set `const onlyGeneration = true` in `model.cube`. If you forget that, `Complete` is refused. `predicate.Or` with another one is fine too, if this one is one of the first two. Any other predicate is refused, because the model doesn't know what it leaves out.

## A patch can take off somebody else's finalizer

This one I didn't look for. `publish` has a bucket and a DNS record, with a finalizer for each. Here are two ways to add them one after the other:

```go
if controllerutil.AddFinalizer(&site, bucketFinalizer) || controllerutil.AddFinalizer(&site, recordFinalizer) {
	return ctrl.Result{}, r.Update(ctx, &site)
}
```

```go
before := site.DeepCopy()
if controllerutil.AddFinalizer(&site, bucketFinalizer) || controllerutil.AddFinalizer(&site, recordFinalizer) {
	return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))
}
```

The first is accepted, and the second is refused. A merge patch can't say "add this one". It replaces the whole list:

1. The first run adds `bucket`, and the second adds `record`. The third makes the bucket and the record.
2. The controller restarts. Its new cache is filled by an API server that is behind, and still shows the Website without finalizers.
3. That run sends the list `[bucket]`. The server takes it, because the patch doesn't say which version it's for. Now `record` is off.
4. If somebody deletes the Website now, the DNS record stays forever.

It's rare. Without a restart, a cache doesn't go back to something older than what it has shown already. But a leak like this is hard to find later, and it's easy to avoid.

An `Update` has the old version in it, so the server refuses that one. A patch does the same if you ask for it, and then gocube accepts it:

```go
client.MergeFromWithOptions(before, client.MergeFromWithOptimisticLock{})
```

Adding both in one patch is fine too. That's what `publish` does.

## Patches for a child

```go
_, err := controllerutil.CreateOrPatch(ctx, r.Client, deploy, func() error {
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	return ctrl.SetControllerReference(&site, deploy, r.Scheme)
})
```

A merge patch only has what is different from the object that you read. If the cache was old, that can be too little:

1. The Deployment has the image `web:2`, but the cache still shows `web:1` and one replica.
2. The Website wants `web:1` and three replicas. The patch says "three replicas", and nothing about the image, because that looks right already.
3. Now there are three replicas of `web:2`.

It was refused at first, because the model said that one request does it all. But nothing is wrong with it: the replicas are right now, and the controller will hear of the change to `web:2` and run again. So `steps` in these two models counts what is wrong:

```go
return one(!c.Deploy.Owned) + one(c.Deploy.Image != c.Site.Image) + one(!c.Deploy.Scaled || c.Deploy.Replicas != c.Site.Replicas)
```

Here it goes from 2 to 1, and that's closer. In Lean this would be the `termination_by` again, and the change is only a better number.

This one is refused. It copies the object after the change, so there's never anything in the patch:

```go
deploy.Spec.Replicas = &replicas
before := deploy.DeepCopy()
return ctrl.Result{}, r.Patch(ctx, &deploy, client.MergeFrom(before)) // refused
```

## Old versions

For this, the proof has to know that a request with an old version is refused, and will be from then on. So [`object.cube`](controllers/kube/object.cube) says that versions only go up:

```go
trusted proof timeOf(version string) int // a later one is always larger
```

Your code still can't compare two versions. Only proofs can use `timeOf`.

The same file says that a write that changes nothing does nothing. That's why an `Update` in every run is fine now. If your code changes something else on the way, it's refused, because then there may always be something new:

```go
controllerutil.AddFinalizer(&site, finalizer)
site.Labels = map[string]string{"seen": "yes"}
r.Update(ctx, &site) // refused
```

Setting the same label twice does nothing either, but the model of `bucket` doesn't know that. It only sees that something else may be different.

## Labels

`grants` makes a ClusterRole for each host. When the Website is deleted, one request deletes all of them:

```go
r.DeleteAllOf(ctx, &rbacv1.ClusterRole{}, client.MatchingLabels(labelsFor(req.NamespacedName)))
```

These are refused:

- **Only one of the two labels.** Then it also deletes the ClusterRoles of a Website with the same name in another namespace.
- **`List` and then `Delete` before the finalizer comes off.** The list comes from the cache, and a ClusterRole that was made a moment ago may not be in it. It would stay behind. `DeleteAllOf` asks the server, which knows all of them.
- **A ClusterRole without the labels.** Nothing would find it again.

For hosts that aren't wanted any more, `List` and `Delete` is fine. If the list was too old, the controller hears of the new ClusterRole, and there's another run.

## One child in each run

```go
for i := range all.Items {
	...
	return ctrl.Result{}, r.Delete(ctx, role) // the next one is for the next run
}
```

The proof is about one child, whichever you like. If a run deletes another child and returns, then this one isn't any closer. So why does its turn come? Because each `Delete` brings some child closer, and there are only so many of them. After that, a run can only stop at this one.

The models say it like this: in a good run, nothing is left to do for the others. So a good run never gets to a `Delete` of another child from the list. A run that does still has to show that there will be another one.

An `Update` is different, because it could go on forever. If the first child gets an `Update` in every run, then the second never has its turn. So for that one, `hosts` asks for a bit more: the child was wrong before, and is right after.

```go
cs := deploy.Spec.Template.Spec.Containers
if !missing && metav1.IsControlledBy(deploy, &site) && len(cs) == 1 && cs[0].Image == site.Spec.Image {
	continue // leave this out, and it's refused
}
...
return ctrl.Result{}, r.Update(ctx, deploy)
```

How does the proof know what was there before, when `deploy` has been changed already? By its version. A version never changes, so there's a func from versions to what they look like. Nobody can compute it, but `Get` says what it is for the version that it has read, and `Update` can ask for it:

```go
trusted proof viewAt(name, version string, owner types.UID) Deploy
```

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `viewAt(name, version, owner)` | what this version looks like | `opaque viewAt : String → String → UID → Deploy` | `declare function viewAt(...): Deploy` |

This one looks fine and is refused, for a good reason:

```go
op, err := controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error { ... })
if err != nil || op != controllerutil.OperationResultNone {
	return ctrl.Result{}, err
}
```

If the func sets `Containers` to a new list, then the defaults that the server has filled in are missing there. So the object is always different, and `CreateOrUpdate` sends an `Update` in every run. The server puts the defaults back, and the first child is never done.

## What isn't proved, and what is trusted

- **That the other children come to rest** is an argument, and not a proof. It uses that the same proof goes for each of them. gocube doesn't check the step from one child to all of them.
- **A patch that also changes something else**, such as a label, only has to get closer with the parts that the model knows. The rest comes to rest because the same patch again changes nothing. If your code writes a new label each time, gocube doesn't notice. Nor does it for the status, if the func for `CreateOrPatch` changes that.
- **`object.cube` is believed**, and so is what the predicate leaves out: when the server takes an Update or a merge patch, and that nothing happens if nothing is different. If a write only changes the order of the finalizers, then it says that nothing happens, which isn't quite true.
- **Others leave your labels alone**, and don't make ClusterRoles with your names. If somebody takes the labels off, then `grants` leaves that one behind.
- **The finalizers of others.** A merge patch without a lock can take those off as well. gocube only looks at yours.

Still refused, though correct:

- **Both finalizers off in one run, with two patches without a lock.** The first patch could reach a new Website with the same name. With a lock on the first one, it goes through.
- **Predicates in `roles`, `rollout` and `tenant`**, and in `roles` and `tenant` also an `Update` of the parent in every run. Their models don't use `object.cube` yet.

It's slower: `publish` takes 50 seconds, because of all the ways in which two finalizers can be on or off. `grants` takes 25, and `bucket` 5. With patches and one `Update` per run in its model, `hosts` went from 15 to 55, and with patches `website` went from 4 to 11.

## Does it work?

- The simulated cluster also ran five more loops for `hosts`: one `Update` in each run, one `Delete`, and `CreateOrPatch` got there. An `Update` without a look, and one that ignores the error, didn't. That's also a check of the argument about the other children, though not a proof.
- `bucket` has 12 new variants, and `publish` and `grants` have 20 together. Another ten have the predicate. Twelve stop after one child. 20 of these 54 are fine and go through. The others are wrong, or the ones from above, and are refused.
- `kube` is broken in four new places, such as a run that counts as helpful when it starts. All of them are refused.
- The simulated cluster from [lesson 26](LESSON-26.md) ran five controllers with merge patches and `CreateOrPatch`, with failures and old caches. The two that gocube accepts got there. The three that it refuses didn't.
- That cluster doesn't have `bucket`, `publish` and `grants`, so nobody has checked those models from outside.
