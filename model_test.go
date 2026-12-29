package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// These are ways to write the part of Reconcile in controllers/website that comes after the Website is
// read. Each one is checked twice: against the model there, and with settles.
var twoWays = []struct {
	name, body     string
	model, settles bool // whether it's accepted
}{
	{"the example", "", true, true},
	{"deletes all of them at the end", `	var deploy appsv1.Deployment
	if err := r.Get(ctx, req.NamespacedName, &deploy); err != nil {
		return ctrl.Result{}, err
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	if err := r.Update(ctx, &deploy); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.DeleteAllOf(ctx, &deploy)
`, false, false},
	{"changes the Website", `	site.Spec.Replicas = nil
	return ctrl.Result{}, r.Update(ctx, &site)
`, false, false},
	{"creates if missing", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	return ctrl.Result{}, nil
`, false, false},
	{"only changes it if needed", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if deploy.Spec.Replicas != nil && metav1.IsControlledBy(&deploy, &site) && *deploy.Spec.Replicas == replicas && len(deploy.Spec.Template.Spec.Containers) == 1 && deploy.Spec.Template.Spec.Containers[0].Image == site.Spec.Image {
		return ctrl.Result{}, nil
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, true},
	{"needed, but for the owner", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if deploy.Spec.Replicas != nil && *deploy.Spec.Replicas == replicas && len(deploy.Spec.Template.Spec.Containers) == 1 && deploy.Spec.Template.Spec.Containers[0].Image == site.Spec.Image {
		return ctrl.Result{}, nil
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, false},
	{"scales up only", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if deploy.Spec.Replicas != nil && *deploy.Spec.Replicas >= replicas && len(deploy.Spec.Template.Spec.Containers) == 1 && deploy.Spec.Template.Spec.Containers[0].Image == site.Spec.Image {
		return ctrl.Result{}, nil
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, false, false},
	{"forgets the image", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, false, false},
	{"forgets the default", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = site.Spec.Replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, false, false},
	{"deletes and makes again", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err == nil {
		if err := r.Delete(ctx, &deploy); err != nil {
			return ctrl.Result{}, err
		}
	}
	return ctrl.Result{}, r.Create(ctx, d)
`, false, false},
	{"deletes if it's wrong", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err == nil && deploy.Spec.Replicas != nil && *deploy.Spec.Replicas == replicas && len(deploy.Spec.Template.Spec.Containers) == 1 && deploy.Spec.Template.Spec.Containers[0].Image == site.Spec.Image {
		return ctrl.Result{}, nil
	}
	if err == nil {
		if err := r.Delete(ctx, &deploy); err != nil {
			return ctrl.Result{}, err
		}
	}
	return ctrl.Result{}, r.Create(ctx, d)
`, false, false},
	{"one more for safety", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	n := replicas + 1
	deploy.Spec.Replicas = &n
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, false, false},
	{"another name", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name + "-web", Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, false, false},
	{"ignores an error", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	_ = r.Update(ctx, &deploy)
	return ctrl.Result{}, nil
`, true, false},
	{"creates after any error", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, false},
	{"leaves the owner as it is", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, false},
	{"creates first", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	if err := r.Create(ctx, d); err == nil || !apierrors.IsAlreadyExists(err) {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	if err := r.Get(ctx, req.NamespacedName, &deploy); err != nil {
		return ctrl.Result{}, err
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, true},
	{"changes nothing", `	return ctrl.Result{}, nil
`, false, false},
	{"without a version", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if err != nil && !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
	if err != nil {
		return ctrl.Result{}, r.Create(ctx, d)
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	deploy.ResourceVersion = ""
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Update(ctx, &deploy)
`, true, true},
}

const settlesContract = "\trequires reads(r)\n\tsettles upToDate\n"

const settlesModel = `package website

import (
	"github.com/swist/gocube/controllers/api"
	appsv1 "k8s.io/api/apps/v1"
	"k8s.io/apimachinery/pkg/types"
)

pure type Cluster struct { Deployments map[types.NamespacedName]appsv1.Deployment }

pure func wanted(site api.Website) int32 {
	if site.Spec.Replicas == nil { return 1 }
	return *site.Spec.Replicas
}

pure func upToDate(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[types.NamespacedName{Namespace: site.Namespace, Name: site.Name}]
	if !ok || d.Spec.Replicas == nil || len(d.Spec.Template.Spec.Containers) != 1 { return false }
	return *d.Spec.Replicas == wanted(site) && d.Spec.Template.Spec.Containers[0].Image == site.Spec.Image
}
`

// TestModel compares the two on the same controllers.
func TestModel(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	read := func(name string) string {
		src, err := os.ReadFile("controllers/website/" + name)
		if err != nil {
			t.Fatal(err)
		}
		return string(src)
	}
	whole := read("controller.cube")
	from, to := strings.Index(whole, "\tvar deploy appsv1.Deployment\n"), strings.Index(whole, "// SetupWithManager")
	head, middle, tail := whole[:from], whole[from:to], whole[to:]
	contract := head[strings.Index(head, "\trequires reads(r)"):strings.Index(head, "{\n\tvar site")]
	put := func(files map[string]string) string {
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
		return dir
	}
	accepted := func(t *testing.T, files map[string]string) bool {
		cmd := exec.Command(gocube, "build", "./"+filepath.Base(put(files)))
		cmd.Dir = "controllers"
		out, err := cmd.CombinedOutput()
		if text := string(out); err != nil {
			if !strings.Contains(text, "can't prove") && !strings.Contains(text, "still matches after") && !strings.Contains(text, "nothing may call") && !strings.Contains(text, "nothing may wake") && !strings.Contains(text, "this may change the Spec") {
				t.Errorf("another error: %.600s", text)
			}
			t.Logf("%.160s", text)
		}
		return err == nil
	}
	for _, c := range twoWays {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			body := middle
			if c.body != "" {
				body = c.body + "}\n\n"
			}
			src := head + body + tail
			if got := accepted(t, map[string]string{"model.cube": read("model.cube"), "time.cube": read("time.cube"), "controller.cube": src}); got != c.model {
				t.Errorf("model: accepted is %v", got)
			}
			if got := accepted(t, map[string]string{"model.cube": settlesModel, "controller.cube": strings.Replace(src, contract, settlesContract, 1)}); got != c.settles {
				t.Errorf("settles: accepted is %v", got)
			}
		})
	}
}

// TestWebsiteMistakes breaks the model, the theorem or the contract of Reconcile in one place each.
func TestWebsiteMistakes(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	for name, c := range map[string]struct{ file, from, to string }{
		"Update does nothing":          {"model.cube", "return Server{Site: s.Site, There: true, Deploy: d, Version: version}\n	case Delete", "return s\n	case Delete"},
		"Create does nothing":          {"model.cube", "return Server{Site: s.Site, There: true, Deploy: d, Version: version}\n	case Update", "return s\n	case Update"},
		"Update ignores the version":   {"model.cube", `!s.There || seen != "" && seen != s.Version`, `!s.There || seen == "" || seen != ""`},
		"a good run may read old ones": {"model.cube", "return now.There && viewDeploy(d) == now.Deploy && d.ResourceVersion == now.Version", "return now.There"},
		"Get may fail in a good run":   {"model.cube", "return !run.Good || err == nil })", "return true })"},
		"Update isn't checked":         {"model.cube", "		return !matches(s) || matches(apply(s, w)) // no", "		return true // no"},
		"a good run can end anywhere":  {"model.cube", "		return matches(s) // a good", "		return true // a good"},
		"others may go on":             {"model.cube", "	case Others(s2):\n		return false\n	}\n}\n\n// ---- One", "	case Others(s2):\n		return true\n	}\n}\n\n// ---- One"},
		"a crash is a good run":        {"model.cube", "	case Nothing():\n		return false", "	case Nothing():\n		return true"},
		"it also has to do more":       {"model.cube", "return s.There && s.Deploy.Scaled", "return s.There && s.Version == \"1\" && s.Deploy.Scaled"},
		"right after the good run":     {"time.cube", "		From:  Next(t),", "		From:  t,"},
		"without the contract":         {"time.cube", "	does func(wait Time) kept(H.At(Later(wait, from)), H.What(Later(wait, from))) == true,", "	does func(wait Time) isCalm(H.What(Later(wait, from))) == true,"},
		"Reconcile promises too much":  {"controller.cube", "ensures !run.Good || ", "ensures "},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			dir, err := os.MkdirTemp("controllers", "model-")
			if err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { os.RemoveAll(dir) })
			for _, f := range []string{"model.cube", "time.cube", "controller.cube"} {
				src, err := os.ReadFile("controllers/website/" + f)
				if err != nil {
					t.Fatal(err)
				}
				text := string(src)
				if f == c.file {
					if strings.Count(text, c.from) != 1 {
						t.Fatalf("%q is there %d times", c.from, strings.Count(text, c.from))
					}
					text = strings.Replace(text, c.from, c.to, 1)
				}
				if err := os.WriteFile(filepath.Join(dir, f), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			cmd := exec.Command(gocube, "build", "./"+filepath.Base(dir))
			cmd.Dir = "controllers"
			out, err := cmd.CombinedOutput()
			if err == nil {
				t.Error("accepted")
			}
			t.Logf("%.300s", out)
		})
	}
}
