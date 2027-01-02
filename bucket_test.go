package main

import (
	"maps"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// edit replaces a part of one file of a package. want is what the checker has to say about it, or
// nothing if it should pass.
type edit struct{ name, file, from, to, want string }

// filesOf reads the files of a package in controllers that aren't generated.
func filesOf(t *testing.T, name string) map[string]string {
	t.Helper()
	files := map[string]string{}
	paths, _ := filepath.Glob("controllers/" + name + "/*")
	for _, p := range paths {
		src, err := os.ReadFile(p)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(src), "DO NOT EDIT") {
			files[filepath.Base(p)] = string(src)
		}
	}
	return files
}

// editPackage checks a package with each of these edits.
func editPackage(t *testing.T, name string, edits []edit) {
	t.Helper()
	editFiles(t, filesOf(t, name), edits)
}

func editFiles(t *testing.T, files map[string]string, edits []edit) {
	t.Helper()
	needsKubernetes(t)
	gocube := buildGocube(t)
	for _, e := range edits {
		t.Run(e.name, func(t *testing.T) {
			t.Parallel()
			if n := strings.Count(files[e.file], e.from); n != 1 {
				t.Fatalf("%q is there %d times", e.from, n)
			}
			next := maps.Clone(files)
			next[e.file] = strings.Replace(files[e.file], e.from, e.to, 1)
			out, err := checkInControllers(t, gocube, next)
			switch {
			case e.want == "" && err != nil:
				t.Errorf("refused: %.1500s", out)
			case e.want != "" && err == nil:
				t.Errorf("accepted, but want: %s", e.want)
			case !strings.Contains(out, e.want):
				t.Errorf("want: %s\ngot: %.600s", e.want, out)
			}
			t.Logf("%.260s", out)
		})
	}
}

// TestBucket has other ways to write the controller for a bucket, which isn't in the cluster.
func TestBucket(t *testing.T) { editPackage(t, "bucket", bucketEdits()) }

func bucketEdits() []edit {
	const (
		file   = "controller.cube"
		ends   = "what is ensured here"
		remove = `		if err := r.Buckets.Delete(ctx, bucket); err != nil {
			return ctrl.Result{}, err
		}
`
		add = `	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
`
		last    = "	return ctrl.Result{}, r.Buckets.Create(ctx, bucket)\n"
		off     = "		return ctrl.Result{}, r.Update(ctx, &site)\n"
		takeOff = "		controllerutil.RemoveFinalizer(&site, finalizer)\n"
		patch   = "		return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))\n"
	)
	return []edit{
		{"makes it first", file, add + last, "	if err := r.Buckets.Create(ctx, bucket); err != nil {\n		return ctrl.Result{}, err\n	}\n" + add + "	return ctrl.Result{}, nil\n", "  requires ownerOf(name) != run.Key || allowed(run, Make())"},
		{"never deletes it", file, remove, "", "client.Writer.Update requires"},
		{"ignores an error of Delete", file, remove, "		_ = r.Buckets.Delete(ctx, bucket)\n", "client.Writer.Update requires"},
		{"gives up if Delete fails", file, remove, strings.Replace(remove, "{}, err\n", "{}, nil\n", 1), ends},
		{"ignores an error of Create", file, last, "	_ = r.Buckets.Create(ctx, bucket)\n	return ctrl.Result{}, nil\n", ends},
		{"ignores an error of Update", file, off, "		_ = r.Update(ctx, &site)\n		return ctrl.Result{}, nil\n", ends},
		{"another bucket", file, "r.Buckets.Delete(ctx, bucket)", "r.Buckets.Delete(ctx, req.Name)", ends},
		{"makes it again", file, remove, remove + "		if err := r.Buckets.Create(ctx, bucket); err != nil {\n			return ctrl.Result{}, err\n		}\n", "Buckets.Create requires"},
		{"in a helper", file, "	return ctrl.Result{}, r.Buckets.Create(ctx, bucket)\n}\n", `	return ctrl.Result{}, r.make(ctx, bucket)
}

checked func (r *Reconciler) make(ctx context.Context, name string) error
	requires reads(r)
	preserves owns(&run)
	requires ownerOf(name) != run.Key || allowed(run, Make())
	ensures ownerOf(name) == run.Key || run == old(run)
	ensures ownerOf(name) != run.Key || kube.Reached(controller(), old(run), run)
	ensures ownerOf(name) != run.Key || kube.Did(controller(), run, Make(), err)
{
	return r.Buckets.Create(ctx, name)
}
`, ""},
		{"one step in each run", file, add, "	if controllerutil.AddFinalizer(&site, finalizer) {\n		return ctrl.Result{}, r.Update(ctx, &site)\n	}\n", ""},
		{"one step, and the error is ignored", file, add, "	if controllerutil.AddFinalizer(&site, finalizer) {\n		_ = r.Update(ctx, &site)\n		return ctrl.Result{}, nil\n	}\n", ends},
		{"stops after deleting it", file, remove, remove + "		if site.Name != \"\" {\n			return ctrl.Result{}, nil\n		}\n", ends},
		{"comes back after deleting it", file, remove, remove + "		if site.Name != \"\" {\n			return ctrl.Result{RequeueAfter: 1000}, nil\n		}\n", ends},
		{"an Update in every run", file, add, "	controllerutil.AddFinalizer(&site, finalizer)\n	if err := r.Update(ctx, &site); err != nil {\n		return ctrl.Result{}, err\n	}\n", ""},
		{"a label in every run", file, add, "	controllerutil.AddFinalizer(&site, finalizer)\n	site.Labels = map[string]string{\"a\": \"b\"}\n	if err := r.Update(ctx, &site); err != nil {\n		return ctrl.Result{}, err\n	}\n", "client.Writer.Update requires"},
		{"a patch adds it", file, add, "	before := site.DeepCopy()\n	if controllerutil.AddFinalizer(&site, finalizer) {\n		return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))\n	}\n", ""},
		{"a patch in every run", file, add, "	before := site.DeepCopy()\n	controllerutil.AddFinalizer(&site, finalizer)\n	if err := r.Patch(ctx, &site, client.MergeFrom(before)); err != nil {\n		return ctrl.Result{}, err\n	}\n", ""},
		{"a patch takes it off", file, takeOff + off, "		before := site.DeepCopy()\n" + takeOff + patch, ""},
		{"a patch with a lock", file, takeOff + off, "		before := site.DeepCopy()\n" + takeOff + strings.Replace(patch, "client.MergeFrom(before)", "client.MergeFromWithOptions(before, client.MergeFromWithOptimisticLock{})", 1), ""},
		{"copied too late", file, takeOff + off, takeOff + "		before := site.DeepCopy()\n" + patch, ends},
		{"a patch before it's deleted", file, remove + takeOff + off, "		before := site.DeepCopy()\n" + takeOff + strings.Replace(patch, "return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))", "if err := r.Patch(ctx, &site, client.MergeFrom(before)); err != nil {\n			return ctrl.Result{}, err\n		}\n		return ctrl.Result{}, r.Buckets.Delete(ctx, bucket)", 1), "client.Writer.Patch requires"},
		{"doesn't look at Websites", file, "For(&api.Website{}).", "", "Complete requires"},
	}
}

// TestBucketMistakes breaks the model or the proofs in one place each.
func TestBucketMistakes(t *testing.T) {
	const model = "model.cube"
	editPackage(t, "bucket", []edit{
		{"the finalizer may come off early", model, "return kube.TooOld(c.Site, seen) || held || !c.Bucket && (c.Site.Deleting || !c.Site.Mine)", "return true", "can't prove"},
		{"the bucket may come first", model, "\tcase Make():\n\t\treturn c.Site.Mine\n", "\tcase Make():\n\t\treturn true\n", "can't prove"},
		{"others may make a bucket", model, " && c.Bucket == to.Bucket\n", "\n", "can't prove"},
		{"others may take the finalizer off", model, "return c.Site.Mine == to.Site.Mine && c.Site.Version", "return c.Site.Version", "can't prove"},
		{"the cache may forget the finalizer", model, "|| s.DeletionTimestamp != nil || run.Now.State.Site.Mine })", "|| true })", "can't prove"},
		{"names don't say whose it is", model, "	ensures ownerOf(result) == key\n", "", "can't prove"},
		{"Reconcile promises too much", "controller.cube", "kube.Kept(controller(), run.Now, kube.Ends(run.Good,", "kube.Kept(controller(), run.Now, kube.Ends(true,", "can't prove"},
	})
}
