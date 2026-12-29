# Lesson 27: One child for each item

```sh
cd controllers && gocube check patterns/40-children.cube
```

In lesson 26, `settles` could only handle a controller that makes a fixed number of things. Real ones look at a list and make something for each item. They also delete what they made for items that are gone. This lesson is about those, and about two habits that come with them: server-side apply, and collecting errors.

Here is the whole claim. A `Website` has a list of hosts, and each one should have a Deployment:

```go
// eachHost: every host has its Deployment.
proof eachHost(site api.Website, c Cluster) bool {
	return every(site.Spec.Hosts, func(i int, host string) bool {
		return hasDeployment(site, c, types.NamespacedName{Namespace: site.Namespace, Name: site.Name + "-" + host})
	})
}

// noOthers: what we made for a host that's gone is gone too.
proof noOthers(site api.Website, c Cluster) bool {
	return every(c.Deployments, func(key types.NamespacedName, d appsv1.Deployment) bool {
		return !metav1.IsControlledBy(&d, &site) || key.Namespace != site.Namespace || hasHost(site, key.Name)
	})
}

proof upToDate(site api.Website, c Cluster) bool {
	return eachHost(site, c) && noOthers(site, c)
}
```

It's a `proof` and not a `pure func`, because `every` over a whole cluster can't run. The controller is the one you'd write anyway:

```go
	settles upToDate
{
	...
	var errs []error
	for _, host := range site.Spec.Hosts {
		deploy := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name + "-" + host, Namespace: site.Namespace}}
		_, err := controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {
			n := wanted(site)
			deploy.Spec.Replicas = &n
			return ctrl.SetControllerReference(&site, deploy, r.Scheme)
		})
		if err != nil {
			errs = append(errs, err)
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
			errs = append(errs, err)
		}
	}
	return ctrl.Result{}, errors.Join(errs...)
}
```

There are no invariants on these two loops.

## How it works

To show something about every host, pick one and don't say which. If the claim holds for that one, it holds for all of them. In Lean that's `intro i`. Then look at what the loop does to this one host:

```
round        0    1    2   ...   i   ...   n
host i       ?    ?    ?         ✓    ✓    ✓
                                 ▲
                       its turn: made or updated
```

Before its turn, nothing is known about it. In its turn it gets what it should have. After that, the other rounds have to leave it alone, and they do, because `site.Name + "-" + host` is only the same name if it's the same host.

So the loop keeps this true: `i` hasn't had its turn, or it's as it should be. The checker tries that for each part of the claim, and drops what doesn't last. For the second loop it does the same with one object that stands for any other, and with its place in the list.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `every(hosts, func(i int, h string) bool { ... })` | all of them | `∀ i h, hosts[i]? = some h → ...` | `hosts.every((h, i) => ...)`, but only when it runs |
| `every(c.Deployments, func(key, d) bool { ... })` | all that are on the server | `∀ key d, c.deployments key = some d → ...` | none |
| `some i` in an error | the one that was picked | `i`, after `intro i` | none |
| what the loop keeps | its turn is still to come, or it's done | `turn ≤ i ∨ ok i` | none |

## What it catches

**Forgetting the second loop.** Someone removes a host, and its Deployment stays for ever:

```
can't prove that upToDate holds at the end
    need  hasHost(website, some key.Name)
    know  cluster.Deployments has some key
          controlled by(cluster.Deployments[some key].ObjectMeta.OwnerReferences, website.ObjectMeta.UID)
          some key.Namespace == req.Namespace
    here  some key is the name of any object
```

Read it as an example that goes wrong: there's a Deployment, it's ours, and no host wants it.

**The same name for every host**, such as `site.Name + "-web"`:

```
    need  cluster.Deployments has types.NamespacedName{Namespace: req.Namespace, Name: req.Name + "-" + website.Spec.Hosts[some i]}
```

**Going on after an error**, without telling anybody:

```
if this fails, nothing may call Reconcile again. Return the error, or a RequeueAfter.
In a loop, errs = append(errs, err) works too, with errors.Join(errs...) at the end
```

**Deleting everything that's ours**, without looking at the hosts. The next run makes them again, and so on for ever. The checker can't show that a run ends with a Deployment for each host.

## Server-side apply

This works in the first loop as well:

```go
want := &appsv1.Deployment{
	TypeMeta:   metav1.TypeMeta{APIVersion: "apps/v1", Kind: "Deployment"},
	ObjectMeta: metav1.ObjectMeta{Name: site.Name + "-" + host, Namespace: site.Namespace},
	Spec:       appsv1.DeploymentSpec{Replicas: &n},
}
...
err := r.Patch(ctx, want, client.Apply, client.FieldOwner("website"), client.ForceOwnership)
```

It needs no version, because it says what the fields should be, whatever they were. But what you leave out stays as it is. In Go you can't see the difference between a field that you left out and one that you set to zero, so the checker knows nothing about a field that is zero in `want`.

## The price

### 1. What you have to write

- **The claim with `every`**, as a `proof`. The func in `every` has to be a single `return`, so longer ones go into a `pure func`, like `hasDeployment`.
- **`ensures` for a func with a loop that decides who may stay**, like `hasHost`: if it says no, then no host has that name. That needs two invariants.

### 2. Correct code is refused

- **`List` with options other than `InNamespace` and `MatchingLabels`.** After `Limit`, for example, something may be missing from the list. With `MatchingLabels`, the claim has to say the same labels.
- **`break` after the first `Delete`.** The event of that one starts the next run, so it does get there. But one run isn't enough, and `decreases` would need a count of what's left, which can't be written yet.
- **Scaling by comparing `len(list.Items)` with a number**, as a ReplicaSet does.
- **Apply without `ForceOwnership`, `FieldOwner`, `Kind` or `APIVersion`**, or with a `ResourceVersion`. The first one can fail for ever if somebody else owns a field, and the others are mistakes.
- **Apply, and then a claim about a list or about a zero.** How a list is merged depends on the type.
- **Apply for the object itself or for a status.** Only children work.
- **`GenerateName`, fixed names, and the client in a goroutine**, as before.

### 3. What isn't proved

- **Which item comes first**, and that one bad item doesn't hold up the others. If you `return err` in the loop, the rest waits. That settles too, once nothing fails.
- **All that was missing in lesson 26**: how long it takes, and that it's quiet afterwards.

### 4. What is trusted

- **`children.go` and `apply.go`**, next to `settles.go`: that a list has everything the options ask for and nothing twice, and what the server does with an apply.
- **That it's enough to pick one item.** That step is Go code here, and not a theorem that something checks.
- **The prover itself, which got new rules**: `a + x == a + y` means `x == y` for strings, and it now leaves out the other half of a case if the first half didn't need it. That's in every proof, and not only in those about controllers.

## Does it work?

`TestSettlesRandom` now writes controllers with these loops too, right and wrong ones, and runs each in 2,000 simulated clusters with crashes, late caches and others who change things.

In the last 220 programs, the checker accepted 110. All of them got there and stayed. Of the 110 that it refused, 99 went wrong in the simulation, and 11 didn't.

The first runs refused more that were right, and that showed three things that the checker didn't know. For example, it didn't use that nothing is in a list twice. It accepted no wrong ones.

I also broke eight of the new rules on purpose. The tests noticed seven. The eighth was the one about zeros in an apply, and a new test notices it now.

Example 40 takes about 7 seconds to check. That's slow compared with the other patterns, and each part of the claim and each loop adds to it.
