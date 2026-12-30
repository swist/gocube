# Lesson 27: One child for each item

```sh
cd controllers && gocube build ./hosts ./rollout
```

The controller in [lesson 26](LESSON-26.md) makes one Deployment. Many look at a list and make something for each item, and they delete what they made for items that are gone. This lesson is about one of those, and at the end about two other habits: server-side apply, and copying a status.

A `Website` has a list of hosts, and each one should have a Deployment. This is [`hosts/controller.cube`](controllers/hosts/controller.cube), without its invariants:

```go
	for _, host := range site.Spec.Hosts {
		deploy := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name + "-" + host, Namespace: site.Namespace}}
		if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {
			deploy.Spec.Template.Spec.Containers = []corev1.Container{{Name: "web", Image: site.Spec.Image}}
			return ctrl.SetControllerReference(&site, deploy, r.Scheme)
		}); err != nil {
			return ctrl.Result{}, err
		}
	}
	var all appsv1.DeploymentList
	if err := r.List(ctx, &all, client.InNamespace(site.Namespace)); err != nil {
		return ctrl.Result{}, err
	}
	for i := range all.Items {
		d := &all.Items[i]
		if !metav1.IsControlledBy(d, &site) || hasHost(site, d.Name) {
			continue
		}
		if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil {
			return ctrl.Result{}, err
		}
	}
	return ctrl.Result{}, nil
```

## Pick one name

To show something about every name, pick one and don't say which. If the claim holds for that one, it holds for all of them. In Lean that's `intro name`. So the model isn't about a map of Deployments. It has a single one, for some name that stays unknown:

```go
pure type Site struct {
	...
	Host bool // whether there should be a Deployment with this name
}

pure func settled(c Cluster) bool {
	if !c.Site.Wanted {
		return true
	}
	if c.Site.Host {
		return ours(c) && c.Deploy.Image == c.Site.Image
	}
	return !ours(c)
}
```

If the name belongs to a host, then its Deployment is there and right. If it doesn't, then there's none that is ours. The second half is why the controller needs its second loop.

## What a loop keeps

You have to write down what each loop keeps. For the first one:

```
round        0    1    2   ...   i   ...   n
our name     ?    ?    ?         ✓    ✓    ✓
                                 ▲
                       its turn: made or updated
```

Before its turn, nothing is known about it. After it, the other rounds have to leave it alone. As an invariant:

```go
	for i, host := range site.Spec.Hosts
		invariant about(run.Key, req.NamespacedName) && knows(run, site)
		invariant done(run) || every(site.Spec.Hosts, func(j int, h string) bool { return i <= j || run.Key.Child.Name != site.Name + "-" + h })
	{
```

The first line is the same for every loop: this is still the same run, and it still knows the `Website`. The second one says that our name is done, or that none of the hosts so far had it.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `run.Key.Child` | the name that was picked | `name`, after `intro name` | none |
| `every(hosts, func(j int, h string) bool { ... })` | all of them | `∀ j h, hosts[j]? = some h → ...` | `hosts.every((h, j) => ...)`, but only when it runs |
| `done(run) \|\| every(...)` | its turn was there, or is still to come | `ok ∨ ∀ j < i, name ≠ nameOf hosts[j]` | none |

## Requests about other names

The proof is about one name, but a request for another host can fail too. Then `Reconcile` returns before it gets to ours. In a good run that can't happen, but how does the proof about our name know?

It believes it. And it may, because the same proof goes for the other name as well, and there it has to show it. So the contract of each request asks for this:

```go
// Expected also says that if all goes well, then the server doesn't refuse it.
proof Expected[...](m Model[S, W], r Run[S, K], w W) bool {
	return Allowed(m, r, w) && (!r.Good || m.Takes(r.Now.State, w))
}
```

There's no circle in this. The first request of a good run has none before it, and each later one only counts on those before. This argument is only written here. gocube doesn't check it.

## What it catches

| Mistake | What isn't proved |
|---|---|
| no second loop | a good run ends with nothing of ours for a name that isn't a host |
| the same name for every host, such as `site.Name + "-web"` | that this name belongs to a host |
| `_ = r.Delete(ctx, d)` | the invariant of the loop |
| `break` after the first `Delete` | the end of a good run, because there may be more |
| no look at the owner before `Delete` | that it only deletes what is ours. If somebody changes the owner after the list was read, it can still happen |
| `InNamespace("default")`, or a list with `MatchingLabels` | that the list has everything |

## Server-side apply, and a status

[`rollout`](controllers/rollout/controller.cube) applies its Deployment, and then copies how many replicas are ready into the status of the `Website`:

```go
	if err := r.Patch(ctx, deploy, client.Apply, client.FieldOwner("website"), client.ForceOwnership); err != nil {
		return ctrl.Result{}, err
	}
	if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {
		return ctrl.Result{}, nil
	}
	before := site.DeepCopy()
	site.Status.ReadyReplicas = deploy.Status.ReadyReplicas
	return ctrl.Result{}, r.Status().Patch(ctx, &site, client.MergeFrom(before))
```

Apply needs no `Get` before it, and no version. It says what the fields should be, whatever they were, and what it doesn't mention stays as it is.

A merge patch only sends what is different from `before`. So a `Website` from an old cache can do harm here. Say that the cache still has 2, the server has 3 by now, and 2 is right again. Then the patch is empty, and the 3 stays. The model has that:

```go
	Status(from, ready int32) // a merge patch for the status of the Website: if it was from, make it ready
```

It's fine in this controller, because the change that the cache doesn't know yet will call it again.

These are refused: apply without `ForceOwnership`, `FieldOwner`, `Kind` or `APIVersion`, apply for an object that came from the server, a `before` that is copied after the change, and `r.Patch` instead of `r.Status().Patch`.

## Correct code that is refused

- **Stopping if an object is gone already**, with `return ctrl.Result{}, client.IgnoreNotFound(err)`. The controller will hear that this one is gone, and runs again. But the proof is about another name, and doesn't know that.
- **Collecting errors** in a slice and returning `errors.Join(errs...)`. It may work with the right invariant, but I haven't written one.
- **One `Delete` per run**, and coming back for the rest. `steps` would have to count the ones that are left.
- **`List` with labels.** The model only knows `InNamespace`.
- **Scaling by comparing `len(list.Items)` with a number**, as a ReplicaSet does.
- **`Update` for a status.** Only a merge patch of the status is in the model.
- **An apply with an empty image.** In Go you can't see the difference between a field that you left out and one that you set to `""`, so the server doesn't get it. The controller has to look at that first.

## What is believed

- **What `List` and `Patch` do**, in the two `model.cube` files.
- **That picking one name is enough**, and that requests about other names may be taken as fine. `GetsThere` is about one name, and that you can choose any is the way to read it.
- **That a Deployment that is deleted is gone at once.** One with a finalizer stays for a while.

## Does it work?

The tests change `hosts` in 15 ways and `rollout` in 18, most of them mistakes. All of the mistakes are refused. Both controllers also run in the simulated clusters of [lesson 26](LESSON-26.md), and they get there and stay.

`hosts` takes about 20 seconds to check, and `rollout` 4.
