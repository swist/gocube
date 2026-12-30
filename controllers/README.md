# Kubernetes controllers, checked

Each program in [`patterns`](patterns) is one thing that controllers do, written with controller-runtime 0.25 and client-go 0.37. `gocube check` accepts all of them, which means that they don't panic, race, or hang, and that their loops end. [Lesson 25](../LESSON-25.md) explains how, and what it doesn't prove. `39-settles` also shows that the cluster gets to where it should be, and stays there ([lesson 26](../LESSON-26.md)). `40-children` does that for one Deployment per host, and deletes the ones that aren't wanted any more ([lesson 27](../LESSON-27.md)). `41-cluster-scoped` and `42-bucket` clean up before a finalizer comes off ([lesson 28](../LESSON-28.md)). `43-still-true` only deletes pods that are still finished when the request arrives ([lesson 31](../LESSON-31.md)).

[`website`](website) is a controller that is checked against a model of Kubernetes in a `.cube` file, instead of with `settles` ([lesson 30](../LESSON-30.md)). [`tenant`](tenant) does the same for one with a finalizer ([lesson 32](../LESSON-32.md)).

Their proofs about time share two files, `countdown.cube` and `turns.cube` ([lesson 33](../LESSON-33.md)).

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

`simulate` is a small cluster where requests fail, caches are late and others change things. `TestSettlesRandom` in the main module uses it to test `settles`.

`TestControllers` in the main module checks the patterns and all contracts for these packages, and has Go compile what comes out. It's skipped if the modules can't be downloaded.
