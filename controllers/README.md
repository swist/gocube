# Kubernetes controllers, checked

Each program in [`patterns`](patterns) is one thing that controllers do, written with controller-runtime 0.25 and client-go 0.37. `gocube check` accepts all of them, which means that they don't panic, race, or hang, and that their loops end. [Lesson 25](../LESSON-25.md) explains how, and what it doesn't prove. `43-still-true` only deletes pods that are still finished when the request arrives ([lesson 31](../LESSON-31.md)).

Nine controllers also have a proof that the cluster gets to where it should be, and stays there ([lesson 26](../LESSON-26.md)). gocube has no rules about Kubernetes. What each proof believes is in the `model.cube` next to it, and in [`kube/cluster.cube`](kube/cluster.cube):

| Controller | What it does | Lesson |
|---|---|---|
| [`website`](website) | one Deployment for each Website | [30](../LESSON-30.md) |
| [`hosts`](hosts) | one for each host in a list, and deletes the ones that aren't wanted any more | [27](../LESSON-27.md) |
| [`rollout`](rollout) | server-side apply, and a status | [27](../LESSON-27.md) |
| [`bucket`](bucket) | something outside of the cluster, with a finalizer | [28](../LESSON-28.md) |
| [`roles`](roles) | two children without an owner, found by their labels | [28](../LESSON-28.md) |
| [`publish`](publish) | two things outside of the cluster, with a finalizer for each | [40](../LESSON-40.md) |
| [`grants`](grants) | children found by their labels, deleted with `DeleteAllOf` | [40](../LESSON-40.md) |
| [`replace`](replace) | deletes a Deployment and makes a new one, if a field can't be changed | [42](../LESSON-42.md) |
| [`tenant`](tenant) | waits until its Namespace is really gone | [32](../LESSON-32.md) |

```sh
gocube build ./website ./hosts ./rollout ./bucket ./roles ./tenant ./publish ./grants ./replace
```

What they have in common is in [`kube`](kube): the queue, the runs, and the proof that they get there ([lesson 36](../LESSON-36.md)). To write one of your own, see [how to prove a controller correct, and live](PROVING.md).

[`sites`](sites) is a conversion webhook that loses nothing ([lesson 39](../LESSON-39.md)).

This is a module of its own, so that gocube itself needs nothing from Kubernetes.

```sh
cd controllers
gocube check patterns/03-finalizer.cube
```

I first wrote them as plain Go. Then every func got `checked`, and every type and package variable `pure`. After that they needed contracts, 108 lines in all, and in a few the Go had to change:

| Pattern | Change | Why |
|---|---|---|
| `14-field-index` | `pod, ok := obj.(*corev1.Pod)` | without `ok`, another type would panic |
| `23-informer-handlers` | the same in `UpdateFunc` | the same |
| `16-subreconcilers` | the steps are called one by one | funcs with contracts can't go in a slice |
| `29-errgroup` | `for _, pod := range pods`, and `&pod` | `&pods[i]` in a goroutine is a part of what the caller lent |
| `30-scale-children` | a slice of `Pod` instead of `*Pod` | the checker doesn't follow a slice of pointers into another slice |
| `21`, `22`, `34` | `until ended(c.queue)` on the worker loop | the reason why it stops |

These are the contracts that nearly all need:

| Contract | Where |
|---|---|
| `requires Client != nil && Scheme != nil` | on the reconciler |
| `requires reads(r)` | on `Reconcile`, which many goroutines may run at once |
| `requires frozen(r) && mgr != nil` | on `SetupWithManager`, because the manager keeps `r` |
| `requires reads(site)`, or `preserves owns(site)` | on funcs that get an object |

`gen` writes the contracts for the typed clients, listers and informers of client-go, which all look the same:

```sh
go run ./gen ../std
```

`simulate` is a small cluster, written in Go, where requests fail, caches are late and others change things. `TestSimulate` in the main module runs `website`, `hosts`, `rollout` and `replace` in it, to see whether the models are right.

`TestControllers` in the main module checks the patterns and all contracts for these packages, and has Go compile what comes out. It's skipped if the modules can't be downloaded.
