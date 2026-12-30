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
func TestBucket(t *testing.T) {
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
		last = "	return ctrl.Result{}, r.Buckets.Create(ctx, bucket)\n"
		off  = "		return ctrl.Result{}, r.Update(ctx, &site)\n"
	)
	editPackage(t, "bucket", []edit{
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
	ensures ownerOf(name) != run.Key || reached(old(run), run)
	ensures ownerOf(name) != run.Key || did(run, Make(), err)
{
	return r.Buckets.Create(ctx, name)
}
`, ""},
		{"doesn't look at Websites", file, "For(&api.Website{}).", "", "Complete requires"},
	})
}

// TestBucketMistakes breaks the model or the proofs in one place each.
func TestBucketMistakes(t *testing.T) {
	const model = "model.cube"
	editPackage(t, "bucket", []edit{
		{"the finalizer may come off early", model, "return held || !c.Bucket && (c.Site.Deleting || !c.Site.Held)", "return true", "can't prove"},
		{"the bucket may come first", model, "\tcase Make():\n\t\treturn c.Site.Held\n", "\tcase Make():\n\t\treturn true\n", "can't prove"},
		{"a run can stop anywhere", model, "return again || c.Due || settled(c)", "return true", "can't prove"},
		{"a good run can end anywhere", model, "return !good || settled(c)", "return true", "can't prove"},
		{"requests come from anywhere", model, "return c.Running //", "return true //", "can't prove"},
		{"any request will do", model, "return near(steps(c), steps(apply(c, w)), same(c, apply(c, w)))", "return true", "can't prove"},
		{"a crash empties the queue", model, "Due: true, Running: false", "Due: false, Running: false", "can't prove"},
		{"others may make a bucket", model, " && c.Bucket == to.Bucket\n", "\n", "can't prove"},
		{"others may take the finalizer off", model, "return c.Site.Held == to.Site.Held && (", "return (", "can't prove"},
		{"the cache may forget the finalizer", model, "|| s.DeletionTimestamp != nil || run.Now.Site.Held })", "|| true })", "can't prove"},
		{"names don't say whose it is", model, "	ensures ownerOf(result) == key\n", "", "can't prove"},
		{"Reconcile promises too much", "controller.cube", "kept(run.Now, Ends(run.Good,", "kept(run.Now, Ends(true,", "can't prove"},
	})
}
