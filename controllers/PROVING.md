# How to prove a controller correct, and live

Two questions about a controller:

- **Correct**: is there something that must never happen, and can it? For example, a bucket that stays behind after its Website is gone.
- **Live**: does it get there in the end? Requests fail, the program crashes, caches are old. After all that, is the cluster how it should be, and does it stay like that?

The example is [`bucket`](bucket). It keeps one bucket for each Website, and has a finalizer so that it can delete the bucket first. The controller is 59 lines, and what it believes about Kubernetes is 393.

```sh
cd controllers
gocube build ./kube ./bucket
```

## 1. Say what there is

Only the part that matters for this controller, for one Website:

```go
pure type State struct {
	Site   kube.Object[bool] // There, Deleting, Mine (our finalizer is on), Version and so on
	Bucket bool // whether there's a bucket
}
```

## 2. Say what you want

These two funcs are the claim. If they're wrong, the rest is worth nothing, so read them twice.

```go
// live: it gets here, and stays here
pure func settled(c State) bool {
	if !c.Site.There {
		return true
	}
	if c.Site.Deleting {
		return !c.Site.Mine
	}
	return c.Site.Mine && c.Bucket
}

// correct: this holds at every time
pure func safe(c State) bool { return c.Site.Mine || !c.Bucket }
```

## 3. Say what can happen

| Func | What it says | For `bucket` |
|---|---|---|
| `Write` | the requests that the controller sends | update the Website, make the bucket, remove it |
| `takes`, `changed` | when the server does it, and what there is then | an update with an old version is refused |
| `may` | what others can do | anything, but not touch our finalizer or the bucket |
| `heard` | which changes start a run | those to the Website, never those to the bucket |
| `fine` | which requests are safe to send | the finalizer only comes off when the bucket is gone |
| `steps` | how much is still wrong, 0 if it's settled | 2, 1 or 0 |

For `steps`, start with the number of fields that are wrong. `kube.StepsTo` and `kube.Distance` count them for you, if you say how it should be:

```go
proof steps(c State) int { return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) }
```

Only give them the fields that your controller sets. If a field can't be changed, so that your controller has to delete the object and make a new one, then use `kube.StepsToNew` ([lesson 42](../LESSON-42.md)).

These go into two records, `controller()` and `guard()`, at the end of [the first half of `model.cube`](bucket/model.cube). Each record has a few small proofs next to the funcs, and most are one line of `ByLogic`. For example, `Quiet` says that if others break it, the controller hears of that.

## 4. Say what the client does

The rest of `model.cube` has the contracts of `Get`, `Update` and so on, in terms of that state. Copy them from the controller that is closest to yours, and change the types. Give every request that you didn't describe `requires false`, and then nobody can send it.

## 5. Put the contract on Reconcile

It's the same for every controller:

```go
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	preserves owns(&run)
	requires run.Key == req.NamespacedName
	ensures kube.Kept(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))
```

- `Kept`: if nothing failed in this run, then it's settled at the end, or closer than before.
- `Wakes`: if it isn't settled, then another run will come. So it returned an error, asked for one, or something has changed that it hears of.

The body is ordinary Go. The contracts of the client ask for the rest at each request: that it's `fine`, and that it makes `steps` smaller or changes nothing.

## 6. Run it, and read what it says

Take the finalizer off without deleting the bucket:

```
controller.cube:39:27: can't prove what client.Writer.Update requires
    line  model.cube:262  requires whenIs(obj, func(s *api.Website) bool {
```

That's `fine`, the correct half. Now delete it, but return `nil` if that fails:

```
controller.cube:39:11: can't prove what is ensured here
    line  controller.cube:26  ensures kube.Wakes(...)
```

That's the live half: the bucket is still there, and nobody will call again. The first line says where, and `line` says which promise is broken. `need` and `know`, which I left out here, are long. Start with the first two.

If the message is about a line in `model.cube`, then `settled`, `heard` or `steps` don't fit together.

## Why that's enough

You prove something about single runs and single requests. The step to "from some time on" is a theorem in [`kube/theorem.cube`](kube/theorem.cube), once for all controllers:

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `kube.AlwaysSafe(controller(), guard(), ...)` | it never happens | `∀ t, safe (at t)` | none |
| `kube.GetsThere(controller(), ...)` | it gets there, and stays | `∃ t, ∀ u, t ≤ u → settled (at u)` | none |

The first is induction over time: `safe` holds at the start, and no event breaks it. The second counts down. As long as it isn't settled, another run comes (`Wakes`), no request goes back, and a good run gets closer or ends at zero (`Kept`). A number can't go down forever. [Lesson 33](../LESSON-33.md) and [lesson 36](../LESSON-36.md) have the details.

## What's assumed

- **Everything in `model.cube` and `kube/cluster.cube` that isn't a proof.** If `takes` is wrong about the server, gocube doesn't notice.
- **For live only**: failures stop some time, others stop changing things, a run that is due starts, a run that started ends, and caches catch up.
- **That the running program is one of the histories that the theorem is about.** `Kept` and `Wakes` are the same words in the contract and in the theorem, but the step from one to the other is an argument, and not a proof.
- **For `hosts` and `roles`, that all children together come to rest.** The proof is about one child at a time.

## Correct code that is refused

- **`CreateOrUpdate` for one child in each run**, and then return. For `Create` and `Delete` that's fine. For `Update` it's fine in `hosts`, if you check first that something is wrong. [Lesson 40](../LESSON-40.md) says why.
- **Your own way to change a label or an annotation in every run**, also if it's the same each time. Check first whether it's different.
- **Predicates** other than `GenerationChangedPredicate`. That one is fine in `website` and `hosts`. For the others, set `onlyGeneration` in the model.
- **Deleting a child to make a new one, if an update would do.** For fields that can't be changed it's fine, with `kube.StepsToNew` and the UID in the `Delete`. See [lesson 42](../LESSON-42.md).
- **Two requests in one `retry.RetryOnConflict`.** Give each its own, read the object again in it, and don't ignore its error. [Lesson 44](../LESSON-44.md) has the details.
- **Requests that the model has nothing about.** Often another controller here has them.

Two that look correct and aren't:

- `client.MergeFrom` for one of two finalizers. [Lesson 40](../LESSON-40.md) says why.
- With a `GenerationChangedPredicate`, returning early because the status that you've read is right already. It can be an old one. Leave the `if` out and send `Status().Update` every time. [Lesson 43](../LESSON-43.md) says why.

## Which one to copy

| Yours | Start from |
|---|---|
| has a finalizer, and deletes something outside of the cluster | [`bucket`](bucket) |
| has two finalizers, or uses patches for them | [`publish`](publish) |
| finds its children by their labels, or uses `DeleteAllOf` | [`grants`](grants) |
| has a fixed number of children without an owner | [`roles`](roles) |
| has one child, with `Update`, a merge patch or `CreateOrPatch` | [`website`](website) |
| has a list of children, and deletes the ones that are too many | [`hosts`](hosts) |
| has a child with fields that can't be changed | [`replace`](replace) |
| uses server-side apply, or writes a status | [`rollout`](rollout) |
| waits until something is really gone | [`tenant`](tenant) |
