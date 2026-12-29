# Lesson 29: what was true when you looked

```sh
cd controllers && gocube check patterns/43-still-true.cube
```

A controller reads a pod, thinks, and then sends a `Delete`. In between, others go on. This is wrong, although nothing in it can crash, race or hang:

```go
for _, pod := range pods { // from the cache
	if pod.Status.Phase != corev1.PodSucceeded && pod.Status.Phase != corev1.PodFailed {
		continue
	}
	err := c.client.CoreV1().Pods(pod.Namespace).Delete(ctx, pod.Name, metav1.DeleteOptions{})
	...
}
```

The finished pod may be gone by now, and a new one with the same name may be running. That is the one that gets deleted. The pod garbage collector of Kubernetes did this [until 2026](https://github.com/kubernetes/kubernetes/commit/17250a91cb1).

`gocube` only finds this if somebody says what a `Delete` needs. Now a file can do that, without a new rule in the checker:

```go
// podLater is the pod that has this name when a later request arrives.
trusted proof podLater(namespace, name string) corev1.Pod

trusted type typedv1.PodInterface interface {
	Delete(ctx context.Context, name string, opts metav1.DeleteOptions) error
		requires !meant(opts, podLater(in(self), name)) || mayGo(podLater(in(self), name))
	...
}
```

Read it as: if the server accepts this `Delete`, for the pod that it finds then, then that pod may go. `mayGo` is the part for people to read:

```go
proof mayGo(p corev1.Pod) bool { return finished(p) }
```

Nobody knows what `podLater` is. All you get is what stays true after a read, which is in `since`: a pod with the same UID that was finished is still finished. So the code above is refused:

```
can't prove what typedv1.PodInterface.Delete requires
```

With this it's accepted, because the server then says no to a pod with another UID:

```go
uid := pod.UID
opts := metav1.DeleteOptions{Preconditions: &metav1.Preconditions{UID: &uid}}
```

The UID isn't always enough. If `mayGo` is about who owns the pod, then somebody else can take it over, and it keeps its UID. That needs `ResourceVersion` in the precondition.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `trusted proof podLater(ns, name) Pod` | some pod that we know nothing about | `opaque podLater : String → String → Pod` | `declare const podLater: ...` |
| `since(then, now)` | what others can't undo | a relation, with an `axiom` that says each read gives it | none |

## Goroutines in a loop

Kubernetes starts goroutines like this almost everywhere. It was refused, and now it passes:

```go
errCh := make(chan error, n)
var wg sync.WaitGroup
wg.Add(n)
for _, pod := range pods[:n] {
	go func() {
		defer wg.Done()
		if err := remove(pod); err != nil {
			errCh <- err
		}
	}()
}
wg.Wait()
```

There are `n` rounds, each sends at most once, and there is room for `n`. So nobody waits.

Something wrong was accepted here before. `wg.Add(n)` with a loop up to `n` was fine, also if a func literal or a pointer changed `n` in between. Such a program can panic with "negative WaitGroup counter". It's refused now.

## What correct code is refused

- **A `Delete` by name that is safe for a reason that isn't written down**, for example because names are random and never come back.
- **`len(ch)`**, and `min` and `max`. Write an `if`.
- **`part := xs[:n]`** if `xs` is only borrowed. Use `xs[:n]` in the `for` line itself.

## What isn't proved

- **The order of two reads.** If one fact needs a list that was made after another one, the contract can't say so. You have to know that when you use it.
- **That the controller wakes up.** When an event handler looks at a pod and decides to do nothing, nobody checks whether that was right. Several old bugs in Kubernetes' controllers were of this kind.
- **That `since` is true.** It's `trusted`, and so is the contract of `Delete`. If you write there that something stays true, and it doesn't, then the proof is worth nothing.
