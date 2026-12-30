package main

import (
	"strings"
	"testing"
)

// TestPublish has other ways to write the controller with two finalizers.
func TestPublish(t *testing.T) {
	const (
		file = "controller.cube"
		add  = `	before := site.DeepCopy()
	bucketAdded := controllerutil.AddFinalizer(&site, bucketFinalizer)
	recordAdded := controllerutil.AddFinalizer(&site, recordFinalizer)
	if bucketAdded || recordAdded {
		return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))
	}
`
		short = `	before := site.DeepCopy()
	if controllerutil.AddFinalizer(&site, bucketFinalizer) || controllerutil.AddFinalizer(&site, recordFinalizer) {
		return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))
	}
`
		next = `			return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))
		}
		if controllerutil.ContainsFinalizer(&site, bucketFinalizer) {
`
		both = `			if err := r.Patch(ctx, &site, client.MergeFrom(before)); err != nil {
				return ctrl.Result{}, err
			}
		}
		if controllerutil.ContainsFinalizer(&site, bucketFinalizer) {
`
		from   = "client.MergeFrom(before)"
		lock   = "client.MergeFromWithOptions(before, client.MergeFromWithOptimisticLock{})"
		patch  = "client.Writer.Patch requires"
		remove = "			if err := r.Records.Delete(ctx, name); err != nil {\n				return ctrl.Result{}, err\n			}\n"
	)
	editPackage(t, "publish", []edit{
		{"as it is", file, add, add, ""},
		{"one after the other", file, add, "	if controllerutil.AddFinalizer(&site, bucketFinalizer) {\n		return ctrl.Result{}, r.Update(ctx, &site)\n	}\n	if controllerutil.AddFinalizer(&site, recordFinalizer) {\n		return ctrl.Result{}, r.Update(ctx, &site)\n	}\n", ""},
		// If the cache is old, this patch can take off the other finalizer: its list only has one.
		{"one after the other, by patch", file, add, short, patch},
		{"one after the other, with a lock", file, add, strings.Replace(short, from, lock, 1), ""},
		{"both off in one run", file, next, strings.Replace(both, from, lock, 1), ""},
		{"both off, without a lock", file, next, both, patch},
		{"the wrong one off", file, "RemoveFinalizer(&site, recordFinalizer)", "RemoveFinalizer(&site, bucketFinalizer)", patch},
		{"only adds one", file, "bucketAdded || recordAdded", "bucketAdded", "requires"},
		{"ignores an error of Delete", file, remove, "			_ = r.Records.Delete(ctx, name)\n", patch},
	})
}

// TestGrants has other ways to write the controller that finds its children by their labels.
func TestGrants(t *testing.T) {
	const (
		file   = "controller.cube"
		all    = "r.DeleteAllOf(ctx, &rbacv1.ClusterRole{}, labels)"
		remove = "		if err := " + all + "; err != nil {\n			return ctrl.Result{}, err\n		}\n"
		some   = `client.MatchingLabels{"website": req.Name})`
		has    = "if hasHost(site, req.NamespacedName, role.Name) {"
		update = "client.Writer.Update requires"
		loop   = "can't prove that"
		add    = "		return ctrl.Result{}, r.Update(ctx, &site)\n	}\n\n	for"
	)
	editPackage(t, "grants", []edit{
		{"as it is", file, all, all, ""},
		{"never deletes them", file, remove, "", update},
		{"ignores an error", file, remove, "		_ = " + all + "\n", update},
		{"also deletes those of others", file, all, "r.DeleteAllOf(ctx, &rbacv1.ClusterRole{}, " + some, "DeleteAllOf requires"},
		{"deletes every ClusterRole", file, all, "r.DeleteAllOf(ctx, &rbacv1.ClusterRole{})", "DeleteAllOf requires"},
		{"lists those of others", file, "r.List(ctx, &all, labels)", "r.List(ctx, &all, " + some, loop},
		{"deletes what is wanted", file, has, "if false {", "client.Writer.Delete requires"},
		{"deletes the wrong ones", file, has, strings.Replace(has, "has", "!has", 1), loop},
		{"makes one without labels", file, ", Labels: labelsFor(req.NamespacedName)}}", "}}", "client.Writer.Create requires"},
		{"doesn't watch them", file, "\n		Watches(&rbacv1.ClusterRole{}, handler.EnqueueRequestsFromMapFunc(website)).", "", "Complete requires"},
		{"goes on after the finalizer", file, add, "		if err := r.Update(ctx, &site); err != nil {\n			return ctrl.Result{}, err\n		}\n	}\n\n	for", ""},
		{"changes the hosts", file, add, "		site.Spec.Hosts = nil\n" + add, update},
		// The cache may not have one that was made just now. So it would stay behind.
		{"deletes what is in the cache", file, remove, `		var old rbacv1.ClusterRoleList
		if err := r.List(ctx, &old, labels); err != nil {
			return ctrl.Result{}, err
		}
		for i := range old.Items
			invariant about(run.Key, req.NamespacedName) && (!run.Calm || run.Now.State.Site.Deleting)
		{
			if err := r.Delete(ctx, &old.Items[i]); client.IgnoreNotFound(err) != nil {
				return ctrl.Result{}, err
			}
		}
`, update},
	})
}
