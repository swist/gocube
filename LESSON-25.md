# Lesson 25: Kubernetes controllers

```sh
go run . check examples/lesson25.cube
cd controllers && gocube check patterns/01-get-update.cube
```

[`controllers/patterns`](controllers) has 38 small programs, one for each thing that controllers do again and again: reconcile, finalizers, owner references, status and conditions, patches, webhooks, informers and work queues, leader election, `errgroup`. They use the real controller-runtime and client-go. All of them pass, with 108 lines of contracts in about 1,800 lines.

```go
pure type Reconciler struct {
	client.Client
	Scheme *runtime.Scheme
} requires Client != nil && Scheme != nil

checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
{
	var site api.Website
	if err := r.Get(ctx, req.NamespacedName, &site); err != nil {
		return ctrl.Result{}, client.IgnoreNotFound(err)
	}
	...
```

That is usually all: the client isn't nil, and `Reconcile` only reads its struct. What you get for it is that no reconcile panics, that two at the same time don't race, that nobody changes an object that's in the cache, and that workers stop.

## Types come from Go

`corev1.Pod` has hundreds of fields, and you don't have to write down any of them. If nobody says what a type from another package is, the checker asks the `go` command. Types, constants and variables are facts, so that's safe.

What a func does isn't in there, so that still needs a contract. gocube has those for the parts of controller-runtime and client-go that the patterns use. For the rest, the error gives you the line to start from:

```
undefined: client.NewDryRunClient
    say what you believe about it first. Go knows this much:  trusted func client.NewDryRunClient(c client.Client) client.Client
```

## Pointers that mean "maybe"

Kubernetes is full of fields like `Replicas *int32`. Nobody shares memory with those. The pointer is there because the value can be missing. So that's how the checker takes them:

```go
pure type Spec struct {
	Image    string
	Replicas *int32
} requires Replicas == nil || frozen(Replicas)
```

Types from Go get that `requires` by themselves. Such a field can be copied from one struct to another, and no contract has to say who owns it. You can read it if it isn't nil, and to change it you give the field a new pointer:

```go
s.Spec.Replicas = &n      // fine
*s.Spec.Replicas = 3      // refused: another struct may have the same pointer
```

This is where most panics in controllers come from, and they're found:

```
can't prove that this pointer isn't nil
    need  d.Spec.Replicas != nil
```

## What is in the cache

A lister gives you a pointer into its cache, and so does an event. Everybody reads that at the same time. So its contract says `frozen(result)`, and changing it is refused:

```go
d, err := l.Deployments("default").Get("web")
if err != nil {
	return err
}
d.Spec.Replicas = &n   // can't write to d any more: it's frozen, so others may look at it at any time
```

With `d = d.DeepCopy()` before it, it passes, because the copy is yours. `client.Get` fills in a struct of your own, so after that you can change it right away.

A list of such pointers needs one more word: `every(pods, func(i int, p *corev1.Pod) bool { return p != nil && frozen(p) })`.

## Workers that stop

```go
checked func (c *Controller) processNextWorkItem(ctx context.Context) bool
	requires reads(c)
	ensures !result || !ended(c.queue)
{
	key, shutdown := c.queue.Get()
	if shutdown {
		return false
	}
	...

for c.processNextWorkItem(ctx) until ended(c.queue) {
}
```

`Get` says that it only gives `false` while the queue hasn't ended, and the worker passes that on. A worker that forgets to look at `shutdown` is refused, because it goes round for ever.

## errgroup

It needs no contracts. The checker takes a `Group` for a `WaitGroup` that also calls `cancel` when there's an error:

```go
g, ctx := errgroup.WithContext(ctx)
g.SetLimit(5)
for _, pod := range pods {
	g.Go(func() error { return r.Delete(ctx, &pod) })
}
return g.Wait()
```

With a limit, `Go` may have to wait until others are done. If those wait for you, that hangs, and the checker says so.

## Three smaller things

- **Fields above a mutex.** If no checked func writes to a field that is above `mu` in the struct, you can read it without the lock, as most Go does.
- **Flags.** After `flag.StringVar(&name, ...)`, `flag.Parse` can write to `name`. So the checker forgets what is there at every call, and nobody else may have the pointer.
- **Funcs that are kept.** `EnqueueRequestsFromMapFunc(f)` calls `f` later, with an object from the cache. Its contract says so with `keeps(f, ...)`, and `f` may rely on that.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `requires X == nil \|\| frozen(X)` on a struct | a value that may be missing | `Option α` | `x?: Readonly<T>` |
| `ensures frozen(result)` | you may look, but nobody may ever change it | any value | `Readonly<T>`, if all code kept to it |
| `every(xs, func(i int, p *T) bool { ... })` | this goes for each element | `∀ x ∈ xs, P x` | `ReadonlyArray<Readonly<T>>` |
| `keeps(f, func(x T) bool { ... })` | `f` is called later, and only with such an `x` | `f : (x : α) → P x → β` | the parameter type of a callback |
| `for ... until ended(q)` | this loop is over soon after `q` is | a termination proof | none |
| `trusted type T shared` | `T` sees to it itself that many goroutines can use it | none | none |
| `ensures volatile(p)` | other calls may write to `*p` | none | none |

## The price

### 1. What you have to write

- **`requires` on the struct for each interface or pointer in it that you use**, such as `Client != nil`.
- **`requires reads(r)` on each method of the reconciler**, and `frozen(r)` on `SetupWithManager`, because the manager keeps it.
- **Who may use an object that you pass on**: `requires reads(site)` or `preserves owns(site)`.
- **`until ended(q)`** and the `ensures` that goes with it in worker loops.
- **`requires ends(ctx)`** where something runs until the context ends.

### 2. Correct code is refused

- **`pod := obj.(*corev1.Pod)` in a handler.** It would panic if it were something else, and nothing says that it isn't. Use `pod, ok :=`.
- **A slice of `&pods.Items[i]`.** Make it a slice of `Pod`.
- **Reconcile steps in a slice of funcs**, if those have contracts. Call them one by one.
- **A counter in the reconciler without a mutex**, even if you only run one reconcile at a time.
- **Writing through an optional pointer** in an object that is all yours. Give the field a new one.
- **Reading a field below the mutex without the lock**, even if nobody ever writes to it.
- **A semaphore made of a channel, and two locks of the same type at once**, as before. `SetLimit` does what most semaphores are for.

### 3. What isn't proved

- **That the controller does the right thing.** You can write that down as `ensures`, but nothing asks for it.
- **That it settles.** A reconciler that changes the object every time runs for ever, and each run is fine. [Lesson 26](LESSON-26.md) is about that.
- **That a queue item gets its `Done`**, or that a finalizer stays until the cleanup worked.
- **Which errors the API server gives**, or that you handle a conflict.
- **What is in the slices and maps of a `DeepCopy`.** The checker knows that plain fields and optional ones are the same, and how long the slices are.

### 4. What is trusted

- **About 80 files of contracts in [`std/`](std)** for Kubernetes and Prometheus packages. `TestControllers` compares all of their types with the real packages, but not what they say about owning and nil. Most are generated. I wrote about 35 by hand, and those can be wrong.
- **That somebody shuts the queue down.** `NewTypedRateLimitingQueue` says `ends(result)`. If nobody calls `ShutDown`, the workers wait for ever.
- **That you finish a `Scheme` before you use it**, and that labels and metrics are registered only once, with the right number of values.
- **That `flag.Parse` runs in `main`**, and not next to something that reads the flags.
- **A contract of your own with `*result == *in`** on a func that makes a deep copy would be wrong, because the pointers inside differ. Say it for the fields.

## Does it work?

`TestOptionalRandom` changes programs with optional fields at random, runs them, and compares that with what the checker proves. In 145 programs it could prove about 1,100 of 1,800 values, and it never proved something that wasn't so.

`TestControllerMistakes` has 24 small programs, most with a typical mistake. For `errgroup` that is all there is: no random programs yet.

While writing this I found two mistakes in my own work, before any of it was merged. The contract for `DeepCopy` said that the copy equals the original, and then the checker also believed that their pointers are the same. And the contract for `flag.StringVar` said that the variable has its default value, which is only true until `flag.Parse`. The first came up while I was reading a list of programs that should be refused, and the second while I was writing the contract for `main`. So the contracts are the part to be careful about.
