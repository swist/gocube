package main

import (
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func needsKubernetes(t *testing.T) {
	have := exec.Command("go", "build", "sigs.k8s.io/controller-runtime", "k8s.io/client-go/informers")
	have.Dir = "controllers"
	if out, err := have.CombinedOutput(); err != nil {
		t.Skipf("no Kubernetes modules here: %v\n%s", err, out)
	}
}

func buildGocube(t *testing.T) string {
	gocube := filepath.Join(t.TempDir(), "gocube")
	if out, err := exec.Command("go", "build", "-o", gocube, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	return gocube
}

// TestControllers checks the programs in controllers/patterns, and all contracts for packages
// that aren't Go's own. Then the Go compiler gets what comes out. That needs the Kubernetes
// modules, so without those it's skipped.
func TestControllers(t *testing.T) {
	needsKubernetes(t)
	dir := t.TempDir()
	put := func(name string, text []byte) {
		if err := os.MkdirAll(filepath.Join(dir, filepath.Dir(name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), text, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	read := func(name string) []byte {
		src, err := os.ReadFile(filepath.Join("controllers", name))
		if err != nil {
			t.Fatal(err)
		}
		return src
	}
	for _, name := range []string{"go.mod", "go.sum", "api/types.go"} {
		put(name, read(name))
	}
	gocube := buildGocube(t)
	files := map[string]string{} // what is checked, and where it goes
	patterns, _ := filepath.Glob("controllers/patterns/*.cube")
	if len(patterns) == 0 {
		t.Fatal("no patterns")
	}
	for _, f := range patterns {
		files[f] = "patterns/" + strings.TrimSuffix(filepath.Base(f), ".cube") + "/main.go"
	}
	err := fs.WalkDir(library, "std", func(path string, d fs.DirEntry, err error) error {
		first, _, _ := strings.Cut(strings.TrimPrefix(path, "std/"), "/")
		if err != nil || d.IsDir() || !strings.Contains(first, ".") || strings.Contains(path, "x/tour") {
			return err
		}
		src, err := library.ReadFile(path)
		if err != nil {
			return err
		}
		put(path, src) // in there, so that the go command finds the packages
		files[filepath.Join(dir, path)] = strings.TrimSuffix(path, ".cube") + "/lib.go"
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Run("check", func(t *testing.T) {
		for from, to := range files {
			t.Run(strings.TrimSuffix(strings.TrimPrefix(from, dir+"/"), ".cube"), func(t *testing.T) {
				t.Parallel()
				cmd := exec.Command(gocube, "erase", from)
				var problem strings.Builder
				cmd.Stderr = &problem
				out, err := cmd.Output()
				if err != nil {
					t.Fatalf("%v\n%s", err, problem.String())
				}
				put(to, []byte(strings.Replace(string(out), "//go:build ignore\n", "", 1)))
			})
		}
	})
	if t.Failed() {
		return
	}
	cmd := exec.Command("go", "vet", "./...")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("%v\n%s", err, out)
	}
}

// TestControllerMistakes has what goes wrong in controllers, and what is refused although it's
// right. An empty want is for what passes.
func TestControllerMistakes(t *testing.T) {
	needsKubernetes(t)
	const head = `//go:build ignore

package main

import (
	"context"
	"fmt"
	"sync"

	"github.com/swist/gocube/controllers/api"
	appsv1 "k8s.io/api/apps/v1"
	corev1 "k8s.io/api/core/v1"
	listersappsv1 "k8s.io/client-go/listers/apps/v1"
	"k8s.io/client-go/tools/cache"
	"k8s.io/client-go/util/workqueue"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/client"
	"golang.org/x/sync/errgroup"
)

pure type all struct { mu sync.Mutex; a *api.Website; b *appsv1.Deployment; c *corev1.Pod; d listersappsv1.DeploymentLister; e workqueue.TypedInterface[string]; f cache.InformerSynced }
pure type Counter struct { n int }
trusted func step(ctx context.Context, i int) error
pure type Reconciler struct { client.Client; seen int } requires Client != nil
`
	gocube, dir := buildGocube(t), t.TempDir()
	for _, name := range []string{"go.mod", "go.sum"} {
		src, err := os.ReadFile(filepath.Join("controllers", name))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), src, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.CopyFS(filepath.Join(dir, "api"), os.DirFS("controllers/api")); err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]struct{ src, want string }{
		"copy, then change":             {`checked func F(l listersappsv1.DeploymentLister, n int32) requires l != nil { d, err := l.Deployments("a").Get("b"); if err != nil { return }; d = d.DeepCopy(); d.Spec.Replicas = &n }`, ""},
		"change what is cached":         {`checked func F(l listersappsv1.DeploymentLister, n int32) requires l != nil { d, err := l.Deployments("a").Get("b"); if err != nil { return }; d.Spec.Replicas = &n }`, "can't write to"},
		"use it without looking at err": {`checked func F(l listersappsv1.DeploymentLister) requires l != nil { d, _ := l.Deployments("a").Get("b"); fmt.Println(d.Name) }`, "may be read here"},
		"optional field":                {`checked func F(d *appsv1.Deployment) bool requires reads(d) { return *d.Spec.Replicas == d.Status.ReadyReplicas }`, "isn't nil"},
		"first container":               {`checked func F(p *corev1.Pod) string requires reads(p) { return p.Spec.Containers[0].Image }`, "below the length"},
		"nil labels":                    {`checked func F(p *corev1.Pod) preserves owns(p) { p.Labels["a"] = "b" }`, "nil"},
		"made labels":                   {`checked func F(p *corev1.Pod) preserves owns(p) { if p.Labels == nil { p.Labels = map[string]string{} }; p.Labels["a"] = "b" }`, ""},
		"a copy has the same values":    {`checked func F(p *appsv1.Deployment) requires reads(p) { d := p.DeepCopy(); assert d.Name == p.Name; if p.Spec.Replicas != nil { assert *d.Spec.Replicas == *p.Spec.Replicas } }`, ""},
		"but not the same pointers":     {`checked func F(p *appsv1.Deployment) requires reads(p) && p.Spec.Replicas != nil { d := p.DeepCopy(); assert d.Spec.Replicas == p.Spec.Replicas }`, "can't prove this"},
		"count in Reconcile":            {`checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error) requires reads(r) { r.seen++; return ctrl.Result{}, nil }`, "may only read"},
		"say that it's yours":           {`checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error) preserves owns(r) { r.seen++; return ctrl.Result{}, nil }; checked func Setup(m ctrl.Manager, r *Reconciler) error requires m != nil && frozen(r) { return ctrl.NewControllerManagedBy(m).For(&api.Website{}).Complete(r) }`, "Reconcile"},
		"worker for ever":               {`checked func F(q workqueue.TypedInterface[string]) requires q != nil { for { key, _ := q.Get(); q.Done(key) } }`, "never end"},
		"worker that stops":             {`checked func F(q workqueue.TypedInterface[string]) requires q != nil { for until ended(q) { key, stop := q.Get(); if stop { return }; q.Done(key) } }`, ""},
		"no such type arguments":        {`checked func F() { q := workqueue.NewTypedRateLimitingQueue[string](nil); q.Add("a") }`, "NewTypedRateLimitingQueue[string] requires"},

		"group":              {`checked func F(ctx context.Context, n int) error { g, ctx := errgroup.WithContext(ctx); g.SetLimit(3); for i := range n { g.Go(func() error { return step(ctx, i) }) }; if err := g.Wait(); err != nil { return err }; return nil }`, ""},
		"group that stops":   {`checked func F(ctx context.Context) error { g, ctx := errgroup.WithContext(ctx); ch := make(chan int); g.Go(func() error { defer close(ch); for i := range 3 { select { case ch <- i: case <-ctx.Done(): return ctx.Err() } }; return nil }); g.Go(func() error { for i := range ch { if err := step(ctx, i); err != nil { return err } }; return nil }); return g.Wait() }`, ""},
		"what a group did":   {`checked func F() error { var g errgroup.Group; a := &Counter{}; g.Go(func() error { a.n = 3; return nil }); err := g.Wait(); assert a.n == 3; return err }`, ""},
		"race in a group":    {`checked func F() error { var g errgroup.Group; a := &Counter{}; g.Go(func() error { a.n = 3; return nil }); a.n = 1; return g.Wait() }`, "possible race"},
		"no Wait":            {`checked func F(ctx context.Context) error { var g errgroup.Group; g.Go(func() error { return step(ctx, 1) }); return nil }`, "may still be running"},
		"limit of 0":         {`checked func F() error { g := new(errgroup.Group); g.SetLimit(0); g.Go(func() error { return nil }); return g.Wait() }`, "limit isn't 0"},
		"limit that hangs":   {`checked func F() error { g := new(errgroup.Group); g.SetLimit(1); ch := make(chan int); g.Go(func() error { ch <- 1; return nil }); g.Go(func() error { ch <- 2; return nil }); <-ch; <-ch; return g.Wait() }`, "deadlock"},
		"waits for no error": {`checked func F() error { g, ctx := errgroup.WithContext(context.Background()); g.Go(func() error { <-ctx.Done(); return ctx.Err() }); g.Go(func() error { return step(ctx, 1) }); return g.Wait() }`, "deadlock"},
		"group in a group":   {`checked func F() error { var g errgroup.Group; g.SetLimit(1); g.Go(func() error { g.Go(func() error { return nil }); return nil }); return g.Wait() }`, "g"},
		"it may have failed": {`checked func F(ctx context.Context) error { var g errgroup.Group; g.Go(func() error { return step(ctx, 1) }); err := g.Wait(); assert err == nil; return err }`, "can't prove this"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			f := filepath.Join(dir, strings.ReplaceAll(name, " ", "-")+".cube")
			if err := os.WriteFile(f, []byte(head+c.src+"\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			out, err := exec.Command(gocube, "check", f).CombinedOutput()
			if c.want == "" && err != nil || c.want != "" && (err == nil || !strings.Contains(string(out), c.want)) {
				t.Errorf("want %q, but got\n%s", c.want, out)
			}
		})
	}
}
