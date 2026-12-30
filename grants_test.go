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

// TestPredicates only listens to a Website when its generation changes. That leaves out the finalizers.
func TestPredicates(t *testing.T) {
	const (
		file  = "controller.cube"
		only  = "predicate.GenerationChangedPredicate{}"
		label = "predicate.LabelChangedPredicate{}"
		asks  = "Complete requires"
		ends  = "what is ensured here"
	)
	with := func(name string) map[string]string {
		files := filesOf(t, name)
		for _, c := range [][3]string{
			{"model.cube", "const onlyGeneration = false", "const onlyGeneration = true"},
			{file, "For(&api.Website{})", "For(&api.Website{}, builder.WithPredicates(" + only + "))"},
			{file, "	\"sigs.k8s.io/controller-runtime/pkg/client\"\n", "	\"sigs.k8s.io/controller-runtime/pkg/builder\"\n	\"sigs.k8s.io/controller-runtime/pkg/client\"\n	\"sigs.k8s.io/controller-runtime/pkg/predicate\"\n"},
		} {
			if strings.Count(files[c[0]], c[1]) != 1 {
				t.Fatalf("%s: %q isn't there once", name, c[1])
			}
			files[c[0]] = strings.Replace(files[c[0]], c[1], c[2], 1)
		}
		return files
	}
	step := "		if err := r.Update(ctx, &site); err != nil {\n			return ctrl.Result{}, err\n		}\n"
	editFiles(t, with("bucket"), []edit{
		{"bucket", file, only, only, ""},
		{"one of two", file, only, "predicate.Or(" + label + ", " + only + ")", ""},
		{"both", file, only, only + ", " + label, asks},
		{"only labels", file, only, label, asks},
		{"none", file, ", builder.WithPredicates(" + only + ")", "", ""},
		{"the model doesn't know", "model.cube", "const onlyGeneration = true", "const onlyGeneration = false", asks},
		// Nobody tells the controller that its own finalizer is on now. So the next run never comes.
		{"one step in each run", file, step, "		return ctrl.Result{}, r.Update(ctx, &site)\n", ends},
		{"one step, and it comes back", file, step, step + "		return ctrl.Result{RequeueAfter: 1000}, nil\n", ""},
	})
	one := "		return ctrl.Result{}, r.Update(ctx, &site)\n	}\n\n	for"
	editFiles(t, with("grants"), []edit{
		{"grants does one step", file, one, one, ends},
		{"grants does all", file, one, step + "	}\n\n	for", ""},
	})
}

// TestOneChild deletes or makes one child in each run, and leaves the others to the next one.
func TestOneChild(t *testing.T) {
	const (
		file = "controller.cube"
		ends = "what is ensured here"
		stop = "		return ctrl.Result{}, nil\n"
	)
	remove := func(name string) (all string, edits []edit) {
		all = "		if err := r.Delete(ctx, " + name + "); client.IgnoreNotFound(err) != nil {\n			return ctrl.Result{}, err\n		}\n"
		return all, []edit{
			{"one Delete", file, all, "		return ctrl.Result{}, r.Delete(ctx, " + name + ")\n", ""},
			{"one Delete, if it's there", file, all, "		gone := r.Delete(ctx, " + name + ")\n		return ctrl.Result{}, client.IgnoreNotFound(gone)\n", ""},
			{"no Delete", file, all, stop, ends},
			{"ignores the error", file, all, "		_ = r.Delete(ctx, " + name + ")\n" + stop, ends},
		}
	}
	t.Run("hosts", func(t *testing.T) {
		_, edits := remove("d")
		// An Update of the first one could go on forever.
		loop := "		}); err != nil {\n			return ctrl.Result{}, err\n		}\n"
		editPackage(t, "hosts", append(edits, edit{"one Update", file, loop, strings.Replace(loop, "err != nil {", "err != nil || site.Name != \"\" {", 1), ends}))
	})
	t.Run("grants", func(t *testing.T) {
		all, edits := remove("role")
		const (
			has  = "if hasHost(site, req.NamespacedName, role.Name) {\n			continue\n		}\n"
			make = "		if err := r.Create(ctx, role); err != nil && !apierrors.IsAlreadyExists(err) {\n			return ctrl.Result{}, err\n		}\n"
		)
		editPackage(t, "grants", append(edits,
			edit{"one Create", file, make, "		err := r.Create(ctx, role)\n		if err == nil {\n	" + stop + "		}\n		if !apierrors.IsAlreadyExists(err) {\n			return ctrl.Result{}, err\n		}\n", ""},
			edit{"stops at the first one", file, make, make + "		if role.Name != \"\" {\n	" + stop + "		}\n", ends},
			edit{"one Delete of any", file, has + all, "if role.Name != \"\" {\n			return ctrl.Result{}, r.Delete(ctx, role)\n		}\n", "Delete requires"},
		))
	})
}
