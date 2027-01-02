package main

// Controllers that use retry.RetryOnConflict. See lesson 44.

import (
	"strings"
	"testing"
)

// retried is a call of fn that is tried again after a conflict.
func retried(body string) string {
	return "retry.RetryOnConflict(retry.DefaultRetry, func() error {\n" + body + "	})"
}

// readAgain reads the Website again, and gives up if that fails.
const readAgain = "		if err := r.Get(ctx, req.NamespacedName, &site); err != nil {\n			return err\n		}\n"

func withRetry(t *testing.T, name string) map[string]string {
	files := filesOf(t, name)
	files["controller.cube"] = strings.Replace(files["controller.cube"], "	ctrl \"sigs", "	\"k8s.io/client-go/util/retry\"\n	ctrl \"sigs", 1)
	return files
}

func TestRetryStatus(t *testing.T) {
	const (
		file = "controller.cube"
		ends = "what is ensured here"
		put  = "		return r.Status().Update(ctx, &site)\n"
		copy = "		before := site.DeepCopy()\n"
	)
	old := statusBefore + statusPatch
	set := "	" + statusSet
	just := "	return ctrl.Result{}, "
	give := "	return ctrl.Result{}, client.IgnoreNotFound("
	editFiles(t, withRetry(t, "rollout"), []edit{
		{"reads it again", file, old, give + retried(readAgain+set+put) + ")\n", ""},
		{"not found is an error", file, old, just + retried(readAgain+set+put) + "\n", ""},
		{"only if it's different, returns nil", file, old, give + retried(readAgain+"		if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {\n			return nil\n		}\n"+set+put) + ")\n", ""},
		{"doesn't read it again", file, old, give + retried(set+put) + ")\n", "client.SubResourceWriter.Update requires"},
		{"with a patch", file, old, give + retried(readAgain+copy+set+"		return r.Status().Patch(ctx, &site, client.MergeFrom(before))\n") + ")\n", ""},
		{"ignores the error", file, old, "	_ = " + retried(readAgain+set+put) + "\n	return ctrl.Result{}, nil\n", ends},
		{"gives up after a conflict", file, old, "	err := " + retried(readAgain+set+put) + "\n	if apierrors.IsConflict(err) {\n		return ctrl.Result{}, nil\n	}\n	return ctrl.Result{}, err\n", ends},
		{"another number", file, old, give + retried(readAgain+"		site.Status.ReadyReplicas++\n"+put) + ")\n", "client.SubResourceWriter.Update requires"},
		{"never tries", file, old, give + strings.Replace(retried(readAgain+set+put), "retry.DefaultRetry", "wait.Backoff{}", 1) + ")\n", "can't"},
	})
}

// TestRetryFinalizer puts a finalizer on and takes it off, and tries again after a conflict.
func TestRetryFinalizer(t *testing.T) {
	for _, name := range []string{"bucket", "roles", "tenant"} {
		files := withRetry(t, name)
		files["controller.cube"] = strings.Replace(files["controller.cube"], "	\"context\"\n", "	\"context\"\n	\"errors\"\n", 1)
		files["controller.cube"] += "\nvar errUnused = errors.New(\"\")\n"
		editFiles(t, files, finalizerEdits(name))
	}
}

func finalizerEdits(name string) []edit {
	const (
		file   = "controller.cube"
		ends   = "what is ensured here"
		put    = "		return r.Update(ctx, &site)\n"
		add    = "	if controllerutil.AddFinalizer(&site, finalizer) {\n		if err := r.Update(ctx, &site); err != nil {\n			return ctrl.Result{}, err\n		}\n	}\n"
		remove = "		controllerutil.RemoveFinalizer(&site, finalizer)\n		return ctrl.Result{}, r.Update(ctx, &site)\n"
		on     = "		controllerutil.AddFinalizer(&site, finalizer)\n"
		off    = "		controllerutil.RemoveFinalizer(&site, finalizer)\n"
		failed = "; err != nil {\n		return ctrl.Result{}, err\n	}\n"
	)
	const (
		missing = "		if controllerutil.AddFinalizer(&site, finalizer) {\n			return r.Update(ctx, &site)\n		}\n		return nil\n"
		alive   = "		if site.DeletionTimestamp != nil {\n			return errors.New(\"somebody has deleted it\")\n		}\n"
	)
	edits := []edit{
		{"adds it", file, add, "	if err := " + retried(readAgain+on+put) + failed, ""},
		{"adds it in every run", file, add, on + "		if err := r.Update(ctx, &site)" + failed, ""},
		{"adds it if it's missing", file, add, "	if err := " + retried(readAgain+missing) + failed, ""},
		{"ignores the error", file, add, "	_ = " + retried(readAgain+missing) + "\n", "requires"},
		{"takes it off", file, remove, "		return ctrl.Result{}, client.IgnoreNotFound(" + retried(readAgain+off+put) + ")\n", ""},
		{"takes it off and ignores the error", file, remove, "		_ = " + retried(readAgain+off+put) + "\n		return ctrl.Result{}, nil\n", ends},
	}
	if name == "bucket" { // the others are slower
		edits = append(edits,
			edit{"adds it if it's missing, and fails if somebody has deleted it", file, add, "	if err := " + retried(readAgain+alive+missing) + failed, ""},
			edit{"adds it without reading again", file, add, "	if err := " + retried(on+put) + failed, "client.Writer.Update requires"},
			edit{"takes it off, or fails", file, remove, "		return ctrl.Result{}, " + retried(readAgain+off+put) + "\n", ""},
			edit{"takes it off without reading again", file, remove, "		return ctrl.Result{}, " + retried(off+put) + "\n", ends},
		)
	}
	for i := range edits {
		edits[i].name = name + " " + edits[i].name
		if name == "tenant" {
			edits[i].from, edits[i].to = strings.ReplaceAll(edits[i].from, "site", "tenant"), strings.ReplaceAll(edits[i].to, "site", "tenant")
		}
	}
	return edits
}

// TestReadsAlive: if a run has read that the Website isn't deleted, and then reads that the finalizer is on, then it's on. But
// not if the run has taken it off in between, because the cache can be late.
func TestReadsAlive(t *testing.T) {
	const (
		again = "	if err := r.Get(ctx, req.NamespacedName, &site); err != nil {\n		return ctrl.Result{}, err\n	}\n"
		claim = "	if controllerutil.ContainsFinalizer(&site, finalizer) {\n		assert run.Now.State.Site.Mine\n	}\n"
		from  = "	if controllerutil.AddFinalizer(&site, finalizer) {\n"
		off   = "	if site.DeletionTimestamp != nil {\n		if err := r.Buckets.Delete(ctx, bucket); err != nil {\n			return ctrl.Result{}, err\n		}\n		controllerutil.RemoveFinalizer(&site, finalizer)\n		if err := r.Update(ctx, &site); err != nil {\n			return ctrl.Result{}, err\n		}\n		return ctrl.Result{}, r.Get(ctx, req.NamespacedName, &site)\n	}\n"
	)
	offClaim := strings.Replace(off, "		return ctrl.Result{}, r.Get(ctx, req.NamespacedName, &site)\n", again+claim+"		return ctrl.Result{}, nil\n", 1)
	files := filesOf(t, "bucket")
	editFiles(t, files, []edit{
		{"reads it twice", "controller.cube", from, again + claim + "	if site.DeletionTimestamp != nil {\n		return ctrl.Result{RequeueAfter: 1}, nil\n	}\n" + from, ""},
		{"takes it off", "controller.cube", from, again + off + from, ""},
		{"takes it off and reads it again", "controller.cube", from, again + offClaim + from, "can't prove this"},
	})
}

// TestRetryPredicate: the same, but it doesn't hear of its own finalizer.
func TestRetryPredicate(t *testing.T) {
	files := onlySpec(t, "bucket")
	src := strings.Replace(files["controller.cube"], "	\"sigs", "	\"k8s.io/client-go/util/retry\"\n	\"sigs", 1)
	files["controller.cube"] = src
	const remove = "		controllerutil.RemoveFinalizer(&site, finalizer)\n"
	editFiles(t, files, []edit{
		{"takes it off", "controller.cube", remove + "		return ctrl.Result{}, r.Update(ctx, &site)\n", "		return ctrl.Result{}, " + retried(readAgain+remove+"		return r.Update(ctx, &site)\n") + "\n", ""},
	})
}

// TestRetryChild changes a Deployment, and tries again after a conflict.
func TestRetryChild(t *testing.T) {
	const (
		file  = "controller.cube"
		old   = "	deploy.Spec.Replicas = &replicas\n	deploy.Spec.Template.Spec.Containers = containers\n	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {\n		return ctrl.Result{}, err\n	}\n	return ctrl.Result{}, r.Update(ctx, &deploy)\n"
		again = "		if err := r.Get(ctx, req.NamespacedName, &deploy); err != nil {\n			return err\n		}\n"
		count = "		deploy.Spec.Replicas = &replicas\n"
		image = "		deploy.Spec.Template.Spec.Containers = containers\n"
		owner = "		if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {\n			return err\n		}\n"
		put   = "		return r.Update(ctx, &deploy)\n"
	)
	editFiles(t, withRetry(t, "website"), []edit{
		{"reads it again", file, old, "	return ctrl.Result{}, " + retried(again+count+image+owner+put) + "\n", ""},
		{"doesn't read it again", file, old, "	return ctrl.Result{}, " + retried(count+image+owner+put) + "\n", "what is ensured here"},
		{"forgets the image", file, old, "	return ctrl.Result{}, " + retried(again+count+owner+put) + "\n", "client.Writer.Update requires"},
		{"ignores the error", file, old, "	_ = " + retried(again+count+image+owner+put) + "\n	return ctrl.Result{}, nil\n", "what is ensured here"},
	})
}
