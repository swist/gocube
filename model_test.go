package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// These are ways to write the part of Reconcile in controllers/website that comes after the Website is
// read. Each one is checked against the model there.
var websites = []struct {
	name, body string
	model      bool // whether it's accepted
}{
	{"the example", "", true},
	{"a merge patch", `	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if apierrors.IsNotFound(err) {
		d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
			return ctrl.Result{}, err
		}
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if err != nil {
		return ctrl.Result{}, err
	}
	before := deploy.DeepCopy()
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, r.Patch(ctx, &deploy, client.MergeFrom(before))
`, true},
	{"a merge patch from a late copy", `	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if apierrors.IsNotFound(err) {
		d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
			return ctrl.Result{}, err
		}
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if err != nil {
		return ctrl.Result{}, err
	}
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	before := deploy.DeepCopy()
	return ctrl.Result{}, r.Patch(ctx, &deploy, client.MergeFrom(before))
`, false},
	{"a merge patch without the owner", `	var deploy appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &deploy)
	if apierrors.IsNotFound(err) {
		d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
			return ctrl.Result{}, err
		}
		return ctrl.Result{}, r.Create(ctx, d)
	}
	if err != nil {
		return ctrl.Result{}, err
	}
	before := deploy.DeepCopy()
	deploy.Spec.Replicas = &replicas
	deploy.Spec.Template.Spec.Containers = containers
	return ctrl.Result{}, r.Patch(ctx, &deploy, client.MergeFrom(before))
`, false},
	{"CreateOrPatch", `	deploy := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrPatch(ctx, r.Client, deploy, func() error {
		deploy.Spec.Replicas = &replicas
		deploy.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, deploy, r.Scheme)
	})
	return ctrl.Result{}, err
`, true},
	{"CreateOrPatch without the replicas", `	deploy := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrPatch(ctx, r.Client, deploy, func() error {
		deploy.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, deploy, r.Scheme)
	})
	return ctrl.Result{}, err
`, false},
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
`, false},
	{"changes the Website", `	site.Spec.Replicas = nil
	return ctrl.Result{}, r.Update(ctx, &site)
`, false},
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
`, false},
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
`, true},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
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
`, false},
	{"comes back in a second", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	d.Spec.Replicas = &replicas
	d.Spec.Template.Spec.Containers = containers
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
	if err := r.Create(ctx, d); err != nil {
		var deploy appsv1.Deployment
		if err := r.Get(ctx, req.NamespacedName, &deploy); err != nil {
			return ctrl.Result{RequeueAfter: 1000000000}, nil
		}
		deploy.Spec.Replicas = &replicas
		deploy.Spec.Template.Spec.Containers = containers
		if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {
			return ctrl.Result{RequeueAfter: 1000000000}, nil
		}
		if err := r.Update(ctx, &deploy); err != nil {
			return ctrl.Result{RequeueAfter: 1000000000}, nil
		}
	}
	return ctrl.Result{}, nil
`, true},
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
`, true},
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
`, false},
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
`, true},
	{"changes nothing", `	return ctrl.Result{}, nil
`, false},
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
`, true},
	{"CreateOrUpdate", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, err
`, true},
	{"CreateOrUpdate, but only scales up", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		if d.Spec.Replicas == nil || *d.Spec.Replicas < replicas {
			d.Spec.Replicas = &replicas
		}
		d.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, err
`, false},
	{"CreateOrUpdate without the owner", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		return nil
	})
	return ctrl.Result{}, err
`, false},
	{"CreateOrUpdate, and ignores the error", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, _ = controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, nil
`, false},
	{"CreateOrUpdate, and forgets the image", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: req.Name, Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		d.Spec.Replicas = &replicas
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, err
`, false},
	{"CreateOrUpdate for another name", `	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: "web", Namespace: req.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		d.Spec.Replicas = &replicas
		d.Spec.Template.Spec.Containers = containers
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, err
`, false},
}

// TestModel checks each of them.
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
			if !strings.Contains(text, "can't prove") {
				t.Errorf("another error: %.600s", text)
			}
			t.Logf("%.160s", text)
		}
		return err == nil
	}
	for _, c := range websites {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			body := middle
			if c.body != "" {
				body = c.body + "}\n\n"
			}
			head := head
			if strings.Contains(body, "controllerutil.") {
				head = strings.Replace(head, "import (\n", "import (\n\t\"sigs.k8s.io/controller-runtime/pkg/controller/controllerutil\"\n", 1)
			}
			src := head + body + tail
			if got := accepted(t, map[string]string{"model.cube": read("model.cube"), "controller.cube": src}); got != c.model {
				t.Errorf("model: accepted is %v", got)
			}
		})
	}
}

// TestWebsiteMistakes breaks the model, the theorem or the contract of Reconcile in one place each.
func TestWebsiteMistakes(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	for name, c := range map[string]struct{ file, from, to string }{
		"Update does nothing":                      {"model.cube", "\tcase Update(d, seen, version):\n\t\treturn State{Site: c.Site, There: true, Deploy: d,", "\tcase Update(d, seen, version):\n\t\treturn State{Site: c.Site, There: true, Deploy: c.Deploy,"},
		"Create does nothing":                      {"model.cube", "\tcase Create(d, version):\n\t\treturn State{Site: c.Site, There: true,", "\tcase Create(d, version):\n\t\treturn State{Site: c.Site, There: false,"},
		"Update ignores the version":               {"model.cube", "c.There && (seen == \"\" || seen == c.Version)", "c.There && seen == \"\""},
		"a good run may read old ones":             {"model.cube", "return now.There && viewDeploy(d, now.Site.UID) == now.Deploy && d.ResourceVersion == now.Version", "return now.There"},
		"Get may fail in a good run":               {"model.cube", "return !run.Good || err == nil || !run.Now.State.Site.Wanted })", "return true })"},
		"a change of the owner is missed":          {"model.cube", "(ours(c) || ours(to)) && !same(c, to)", "ours(c) && ours(to) && !same(c, to)"},
		"the owner doesn't matter":                 {"model.cube", "return matches(c) && (!c.Site.Wanted || c.Deploy.Owned)", "return matches(c)"},
		"it also has to do more":                   {"model.cube", "c.There && c.Deploy.Scaled &&", "c.There && c.Version == \"1\" && c.Deploy.Scaled &&"},
		"a Website from the cache can be anything": {"model.cube", "return err != nil || kube.Missed(run) || viewSite(*s) == run.Now.State.Site })", "return true })"},
		"it's settled at once":                     {"model.cube", "{ return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) }", "{ return 0 }"},
		"Reconcile promises too much":              {"controller.cube", "Ends(run.Good, err != nil || result.RequeueAfter > 0))\n	ensures", "Ends(true, err != nil || result.RequeueAfter > 0))\n	ensures"},
		"it doesn't look at Deployments":           {"controller.cube", "		Owns(&appsv1.Deployment{}).\n", ""},
		"it looks at others":                       {"controller.cube", "		Owns(&appsv1.Deployment{}).\n", "		Owns(&corev1.Pod{}).\n"},
		"it doesn't look at Websites":              {"controller.cube", "		For(&api.Website{}).\n", "		For(&corev1.Pod{}).\n"},
		"it leaves out some with a filter":         {"controller.cube", "		For(&api.Website{}).\n", "		WithEventFilter(predicate.GenerationChangedPredicate{}).\n		For(&api.Website{}).\n"},
		"it leaves out some changes":               {"controller.cube", "Owns(&appsv1.Deployment{}).", "Owns(&appsv1.Deployment{}, builder.WithPredicates())."},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			dir, err := os.MkdirTemp("controllers", "model-")
			if err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { os.RemoveAll(dir) })
			for _, f := range []string{"model.cube", "controller.cube"} {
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
					for _, pkg := range []string{"builder", "predicate"} {
						if strings.Contains(c.to, pkg+".") {
							text = strings.Replace(text, "import (\n", "import (\n	\"sigs.k8s.io/controller-runtime/pkg/"+pkg+"\"\n", 1)
						}
					}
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
			t.Logf("%.220s", out)
		})
	}
}
