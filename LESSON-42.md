# Lesson 42: Delete it, and make a new one

```sh
cd controllers
gocube build ./kube ./replace
```

Kubernetes doesn't let you change some fields: the selector of a Deployment, the template of a Job, the `roleRef` of a RoleBinding. If one of those is wrong, then the object has to go, and a new one has to come. Here the Deployment may have another selector, for example from an older version of the controller:

```go
if !missing && (deploy.Spec.Selector == nil || deploy.Spec.Selector.MatchLabels["app"] != site.Name) {
	uid := deploy.UID
	if err := r.Delete(ctx, &deploy, client.Preconditions{UID: &uid}); err != nil {
		return ctrl.Result{}, err
	}
	missing = true
}
if missing {
	... // make it
}
```

With the distance from [lesson 41](LESSON-41.md) this was refused. Say that the selector is wrong and the rest is right. That's one wrong field. After the `Delete` there's no Deployment, and all four of the other fields are missing. So the distance goes from 1 to 4, and it has to go down.

## A pair of numbers

What you want to say is: the selector comes first, and the rest only matters if that is right. That's a pair, compared like words in a dictionary:

| What there is | selector wrong | the rest | as one number |
|---|---|---|---|
| wrong selector, and three other fields wrong | 1 | 3 | 8 |
| wrong selector, and the rest is right | 1 | 0 | 5 |
| no Deployment | 0 | 4 | 4 |
| right selector, and one other field wrong | 0 | 1 | 1 |
| all is right | 0 | 0 | 0 |

A `Delete` goes from any of the first two rows to the third, and that's always down. `StepsToNew` in [`distance.cube`](controllers/kube/distance.cube) does it for every struct:

```go
proof StepsToNew[T struct](needed, there, fits bool, is, should T) int {
	if needed && there && !fits {
		return 1 + SumFields(missingField, should) + Distance(is, should)
	}
	return StepsTo(needed, there, is, should)
}
```

The 1 and the number of fields together are 5, which is more than the rest can ever be. That's why one number is enough, and the proof in [`theorem.cube`](controllers/kube/theorem.cube) stays as it is.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `StepsToNew(..., fits, is, should)` | first `fits`, and then the distance | `Prod.Lex`, as in `termination_by (wrong, distance)` | none |
| `fitting(uid)` | the selector that the Deployment with this UID has | `opaque fitting : UID → Bool` | `declare function fitting(uid: UID): boolean` |

## Which one do you delete?

Without the `Preconditions` it's refused, and that's a real bug:

```go
r.Delete(ctx, &deploy) // refused
```

1. The controller deletes the old Deployment and makes a new one.
2. Something else starts another run. The cache is late, and still shows the old one.
3. That run deletes whatever has this name now. That's the new one, which was right.

With the UID, the server only deletes the one that you looked at. If it's gone already, you get an error, and the next run sees the new one.

Why is the UID enough, when everything else in the cache may be out of date? Because the selector of a Deployment never changes. Whoever knows the UID knows the selector. In the model there's no field for the selector at all, only a func from UIDs:

```go
trusted proof fitting(uid types.UID) bool
```

This is a good way to say "never changes" in general: make it depend on something that is the same for as long as the object lives.

## What is refused

| Change | Is it wrong? |
|---|---|
| `Delete` without the UID | yes, see above |
| `Delete`, and then wait to hear that it's gone | yes, if the Deployment had another owner, or none. Then nobody tells the controller. With `RequeueAfter` it's fine |
| an `Update` with another selector | yes, the server doesn't take it, every time |
| a new Deployment that also has the wrong selector | yes, it would be deleted again |
| `Delete` only with the `ResourceVersion` | no. The model only knows that a UID always has the same selector. Give the UID too |
| `Delete` for another image too, which an `Update` could change | no, but it stops the Website for a while for nothing. If you want that, count the image as a field that can't be changed |

## What isn't proved, and what is trusted

- **That it's gone at once.** In the model the `Delete` takes effect right away. If the Deployment has a finalizer, for example after `kubectl delete --cascade=foreground`, then the `Create` fails until it's really gone. The controller gets an error and tries again. `tenant` has a model that waits ([lesson 32](LESSON-32.md)).
- **What happens to the Pods.** They go a bit later than their Deployment. For that time there can be old and new ones, or none that is ready.
- **That the labels of the Pods fit the selector.** The server refuses a new Deployment if they don't, and the model doesn't know that.
- **`website`, `hosts` and `rollout` don't look at the selector.** Their models don't say that one can be wrong. If you have old ones, start from `replace`.

It takes 33 seconds of CPU time to check, and `website` takes 7. There are more ways for a run to go on, and each has to be looked at.

## Does it work?

- `TestReplace` has 18 versions of the controller and its model. Four are fine and go through, and the other 14 are refused. In one of them the selector counts like any other field, and then the `Delete` is refused again.
- The simulated cluster from [lesson 26](LESSON-26.md) now also has Deployments with another selector, doesn't let anybody change that, and looks at the UID. It ran the 12 versions that change the controller. The four that gocube accepts got there. Of the others, all go wrong but the two in the table above where it says "no".
