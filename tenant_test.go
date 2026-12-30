package main

import (
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const makesTenantSpace = `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		if err := r.Update(ctx, &tenant); err != nil {
			return ctrl.Result{}, err
		}
	}
	return ctrl.Result{}, client.IgnoreAlreadyExists(r.Create(ctx, space))
`

// These are ways to write the part of Reconcile in controllers/tenant that comes after the Tenant is
// read. Each one is checked against the model there, and with settles and finalizes.
var tenantTwoWays = []struct {
	name, deleted, made string // what it does with a deleted Tenant, and with another one
	model, settles      bool   // whether it's accepted
}{
	{"the example", `		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, true, true},
	{"asks again in a second", `		err := r.Delete(ctx, space)
		if err == nil {
			return ctrl.Result{RequeueAfter: 1000000000}, nil
		}
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, true, true},
	{"looks before it deletes", `		var old corev1.Namespace
		if err := r.Get(ctx, req.NamespacedName, &old); err == nil {
			if old.DeletionTimestamp != nil {
				return ctrl.Result{}, nil
			}
			return ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, space))
		}
		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, true, true},
	{"believes the cache", `		var old corev1.Namespace
		err := r.Get(ctx, req.NamespacedName, &old)
		if err == nil {
			return ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, space))
		}
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"doesn't wait", `		if err := r.Delete(ctx, space); err != nil && !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"ignores an error of Delete", `		_ = r.Delete(ctx, space)
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"ignores an error of Update", `		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		_ = r.Update(ctx, &tenant)
		return ctrl.Result{}, nil
`, makesTenantSpace, false, false},
	{"never deletes", `		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"never takes it off", `		return ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, space))
`, makesTenantSpace, false, false},
	{"forgets to send it", `		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, nil
`, makesTenantSpace, false, false},
	{"takes another one off", `		err := r.Delete(ctx, space)
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, "example.com/other")
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"deletes another one", `		err := r.Delete(ctx, &corev1.Namespace{ObjectMeta: metav1.ObjectMeta{Name: req.Name + "-old"}})
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
		controllerutil.RemoveFinalizer(&tenant, finalizer)
		return ctrl.Result{}, r.Update(ctx, &tenant)
`, makesTenantSpace, false, false},
	{"makes it first", "", `	if err := r.Create(ctx, space); err != nil && !apierrors.IsAlreadyExists(err) {
		return ctrl.Result{}, err
	}
	if controllerutil.AddFinalizer(&tenant, finalizer) {
		return ctrl.Result{}, r.Update(ctx, &tenant)
	}
	return ctrl.Result{}, nil
`, false, false},
	{"no finalizer", "", `	return ctrl.Result{}, client.IgnoreAlreadyExists(r.Create(ctx, space))
`, false, false},
	{"ignores an error of the first Update", "", `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		_ = r.Update(ctx, &tenant)
	}
	return ctrl.Result{}, client.IgnoreAlreadyExists(r.Create(ctx, space))
`, false, false},
	{"adds it and comes back", "", `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		return ctrl.Result{}, r.Update(ctx, &tenant)
	}
	return ctrl.Result{}, client.IgnoreAlreadyExists(r.Create(ctx, space))
`, true, true},
	{"only makes it if it isn't there", "", `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		if err := r.Update(ctx, &tenant); err != nil {
			return ctrl.Result{}, err
		}
	}
	var old corev1.Namespace
	if err := r.Get(ctx, req.NamespacedName, &old); !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Create(ctx, space)
`, true, true},
	{"ignores an error of Create", "", `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		if err := r.Update(ctx, &tenant); err != nil {
			return ctrl.Result{}, err
		}
	}
	_ = r.Create(ctx, space)
	return ctrl.Result{}, nil
`, false, false},
	{"deletes it to make it again", "", `	if controllerutil.AddFinalizer(&tenant, finalizer) {
		if err := r.Update(ctx, &tenant); err != nil {
			return ctrl.Result{}, err
		}
	}
	if err := r.Delete(ctx, space); err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Create(ctx, space)
`, false, false},
}

const tenantSettles = `package tenant

import (
	"github.com/swist/gocube/controllers/api"
	corev1 "k8s.io/api/core/v1"
	"k8s.io/apimachinery/pkg/types"
)

const finalizer = "example.com/tenant"

pure type Cluster struct { Namespaces map[types.NamespacedName]corev1.Namespace }

pure func upToDate(t api.Tenant, c Cluster) bool {
	_, ok := c.Namespaces[types.NamespacedName{Name: t.Name}]
	return ok
}

pure func cleanedUp(t api.Tenant, c Cluster) bool {
	_, ok := c.Namespaces[types.NamespacedName{Name: t.Name}]
	return !ok
}
`

// checkInControllers writes a package next to the others and builds it.
func checkInControllers(t *testing.T, gocube string, files map[string]string) (string, error) {
	dir, err := os.MkdirTemp("controllers", "model-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command(gocube, "build", "./"+filepath.Base(dir))
	cmd.Dir = "controllers"
	out, err := cmd.CombinedOutput()
	return string(out), err
}

func tenantFiles(t *testing.T) map[string]string {
	files := map[string]string{}
	for _, name := range []string{"model.cube", "time.cube", "controller.cube"} {
		src, err := os.ReadFile("controllers/tenant/" + name)
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(src)
	}
	return files
}

func TestTenant(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	files := tenantFiles(t)
	whole := files["controller.cube"]
	cut := func(from, to string) (int, int) {
		i := strings.Index(whole, from)
		return i, i + strings.Index(whole[i:], to)
	}
	a, b := cut("\t\terr := r.Delete(ctx, space)\n", "\t}\n\n\tif controllerutil.AddFinalizer")
	c, d := cut("\tif controllerutil.AddFinalizer", "}\n\n// SetupWithManager")
	e, f := cut("\tpreserves owns(&run)", "{\n\tvar tenant")
	for _, v := range tenantTwoWays {
		t.Run(v.name, func(t *testing.T) {
			t.Parallel()
			deleted, made := v.deleted, v.made
			if deleted == "" {
				deleted = tenantTwoWays[0].deleted
			}
			body := whole[f:a] + deleted + whole[b:c] + made + whole[d:]
			out, err := checkInControllers(t, gocube, map[string]string{"model.cube": files["model.cube"], "time.cube": files["time.cube"], "controller.cube": whole[:f] + body})
			t.Logf("model: %.200s", out)
			if (err == nil) != v.model || err != nil && !strings.Contains(out, "can't prove") {
				t.Errorf("model: accepted is %v", err == nil)
			}
			out, err = checkInControllers(t, gocube, map[string]string{"model.cube": tenantSettles, "controller.cube": whole[:e] + "\tsettles upToDate\n\tfinalizes cleanedUp\n" + body})
			t.Logf("settles: %.300s", out)
			if (err == nil) != v.settles {
				t.Errorf("settles: accepted is %v", err == nil)
			}
		})
	}
}

// TestTenantMistakes breaks the model, the proofs or the controller in one place each.
func TestTenantMistakes(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	files := tenantFiles(t)
	for name, c := range map[string]struct{ file, from, to string }{
		"the finalizer may come off early":   {"model.cube", "return held || !c.Space.There && (c.Tenant.Deleting || !c.Tenant.Held)", "return true"},
		"the Namespace may come first":       {"model.cube", "\tcase Create():\n\t\treturn c.Tenant.Held\n", "\tcase Create():\n\t\treturn true\n"},
		"safe asks for more":                 {"model.cube", "return c.Tenant.Held || !c.Space.There }", "return c.Tenant.Held && !c.Space.There }"},
		"settled asks for more":              {"model.cube", "\t\treturn !c.Tenant.Held\n\t}\n\treturn", "\t\treturn !c.Tenant.There\n\t}\n\treturn"},
		"a run can stop anywhere":            {"model.cube", "return again || c.Due || settled(c) || c.Space.Leaving", "return true"},
		"a good run can end anywhere":        {"model.cube", "return !good || oneStep(c)", "return true"},
		"good runs may stand still":          {"model.cube", "c.Added && isWanted(c) && c.Tenant.Held", "isWanted(c)"},
		"it may delete what it needs":        {"model.cube", "\tcase Delete():\n\t\treturn c.Tenant.Deleting\n", "\tcase Delete():\n\t\treturn true\n"},
		"it may make it again":               {"model.cube", "\tcase Create():\n\t\treturn !c.Tenant.Deleting\n", "\tcase Create():\n\t\treturn true\n"},
		"nobody hears that it's gone":        {"model.cube", "Space: Space{There: false, Leaving: false}, Due: true", "Space: Space{There: false, Leaving: false}, Due: c.Due"},
		"a crash empties the queue":          {"model.cube", "Due: true, Running: false", "Due: false, Running: false"},
		"others may take the finalizer off":  {"model.cube", "return c.Tenant.Held == to.Tenant.Held && (", "return ("},
		"others may make the Namespace":      {"model.cube", "(c.Space.There || !to.Space.There) && ", ""},
		"Delete works at once":               {"model.cube", "return n.Name != run.Name || !apierrors.IsNotFound(err) || !run.Before.Space.There", "return true"},
		"the cache may forget the finalizer": {"model.cube", "|| t.DeletionTimestamp != nil || run.Now.Tenant.Held })", "|| true })"},
		"RemoveFinalizer does nothing":       {"model.cube", "return !has(t.Finalizers, name) && removed", "return removed"},
		"right after the good run":           {"time.cube", "\t\tFrom:  t,\n", "\t\tFrom:  Start(),\n"},
		"it never has to go":                 {"time.cube", "\t\tEnds:  ends,\n", ""},
		"one run is enough":                  {"time.cube", "return LeavingSettles[H](", "return EmptySettles[H]("},
		"Reconcile promises too much":        {"controller.cube", "kept(run.Now, Ends(run.Good,", "kept(run.Now, Ends(true,"},
		"it doesn't look at Namespaces":      {"controller.cube", "\t\tWatches(&corev1.Namespace{}, &handler.EnqueueRequestForObject{}).\n", ""},
		"it looks at others":                 {"controller.cube", "Watches(&corev1.Namespace{},", "Watches(&corev1.Pod{},"},
		"it doesn't look at Tenants":         {"controller.cube", "\t\tFor(&api.Tenant{}).\n", "\t\tFor(&corev1.Pod{}).\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if n := strings.Count(files[c.file], c.from); n != 1 {
				t.Fatalf("%q is there %d times", c.from, n)
			}
			broken := maps.Clone(files)
			broken[c.file] = strings.Replace(files[c.file], c.from, c.to, 1)
			out, err := checkInControllers(t, gocube, broken)
			if err == nil {
				t.Error("accepted")
			}
			t.Logf("%.260s", out)
		})
	}
}
