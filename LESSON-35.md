# Lesson 35: A conversion webhook

```sh
cd controllers
gocube build ./sites
go test ./sites
```

A resource in Kubernetes can have several versions. The API server stores one of them, and asks a webhook to convert to and from the others. If that loses something, users lose data. Usually people test it with random objects. Here it's proved, and tested too.

| File | What's in it |
|---|---|
| [`v1`](controllers/sites/v1/types.go), [`v2`](controllers/sites/v2/types.go) | the two versions, in ordinary Go. `v2` has a `Zone` |
| [`convert.cube`](controllers/sites/convert.cube) | the conversion, its proofs, and the two funcs for the webhook |
| [`webhook.go`](controllers/sites/webhook.go) | hands those to controller-runtime |
| [`webhook_test.go`](controllers/sites/webhook_test.go) | sends random objects through controller-runtime's own handler |

## Clean up first

In [lesson 34](LESSON-34.md), `Old` and `New` rule out some objects, so that the conversion loses nothing. But the API server can send anything. So every object goes through this first:

```go
pure func cleanOld(image string, replicas int32, notes map[string]string) Old {
	if notes[zoneKey] == "" {
		return Old{image, replicas, without(notes, zoneKey)}
	}
	return Old{image, replicas, maps.Clone(notes)}
}
```

It returns an `Old`, so gocube only accepts it if the result always meets what `Old` requires. `CleanOld` proves that it changes nothing in an object that is clean already.

## What the webhook calls

```go
checked func ToV2(ctx context.Context, from *v1.Site, to *v2.Site) error
	requires reads(from) && from != nil && to != nil
	preserves owns(to)
	ensures err == nil && to.Name == from.Name && ...
{
	new := upgraded(cleanOld(from.Spec.Image, from.Spec.Replicas, from.Annotations))
	to.ObjectMeta = *from.ObjectMeta.DeepCopy()
	to.Annotations = new.Annotations
	to.Spec = v2.SiteSpec{Image: new.Image, Replicas: new.Replicas, Zone: new.Zone}
	return nil
}
```

`upgraded` is `Transport` along the path. The contract also says that each field of the spec, and the annotations, are what `upgraded` gives. So if you forget to copy `Zone`, that's an error.

`ToV1` is the same in the other direction.

## What is proved

```go
proof ThereAndBackV1(...) again(upgraded(cleanOld(image, replicas, notes))) == cleanOld(image, replicas, notes)
```

A `v1.Site` that goes to `v2` and back is the object that you started with, but clean. `ThereAndBackV2` says the same for `v2`.

## What the clean-up changes

This is the part to look at before you use it:

| It gets | It gives | Does anybody notice? |
|---|---|---|
| `v1` with an empty zone annotation | no such annotation | only somebody who looks for the empty one |
| an empty map of annotations | none | no, it's the same in JSON |
| `v2` with a zone annotation | no such annotation, and `spec.zone` stays | yes, if somebody set it by hand. `spec.zone` wins |

## What isn't proved

- **The rest of the metadata.** The contract mentions the name, namespace and UID. Labels, owners and so on are copied with `DeepCopy`, and only the test looks at them.
- **`webhook.go`**, controller-runtime, and the JSON on the way in and out. The test runs them, 2000 objects in each direction.
- **A field that you add later.** If `v1.SiteSpec` gets another field and nobody adds it to `Old`, then gocube doesn't notice that it's lost.
