package main

import "testing"

// TestHosts has a Reconcile with a child for each item of a list. The proof is about one name.
func TestHosts(t *testing.T) {
	const (
		file   = "controller.cube"
		ends   = "what is ensured here"
		keeps  = "a round of the loop keeps this invariant"
		update = `		if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {
			deploy.Spec.Template.Spec.Containers = []corev1.Container{{Name: "web", Image: site.Spec.Image}}
			return ctrl.SetControllerReference(&site, deploy, r.Scheme)
		}); err != nil {
			return ctrl.Result{}, err
		}
`
		skip = "		if !metav1.IsControlledBy(d, &site) || hasHost(site, d.Name) {\n"
		del  = `		if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil {
			return ctrl.Result{}, err
		}
`
		list = "client.InNamespace(site.Namespace)"
	)
	editPackage(t, "hosts", []edit{
		{"as it is", file, "makes what is missing", "makes what is missing", ""},
		{"deletes nothing", file, del, "", keeps},
		{"deletes the wrong ones", file, "|| hasHost(", "|| !hasHost(", keeps},
		{"deletes what isn't ours", file, skip, "		if hasHost(site, d.Name) {\n", "client.Writer.Delete requires"},
		{"ignores an error of Delete", file, del, "		_ = r.Delete(ctx, d)\n", keeps},
		{"stops after the first one", file, del, del + "		break\n", ends},
		{"stops if one is gone already", file, "client.IgnoreNotFound(err) != nil {\n			return ctrl.Result{}, err", "err != nil {\n			return ctrl.Result{}, client.IgnoreNotFound(err)", ends},
		{"another namespace", file, list, `client.InNamespace("default")`, "this invariant"},
		{"all namespaces", file, ", " + list, "", ""},
		{"only some of them", file, list, list + `, client.MatchingLabels{"app": "web"}`, "this invariant"},
		{"without an owner", file, "			return ctrl.SetControllerReference(&site, deploy, r.Scheme)\n", "			return nil\n", "can't prove"},
		{"another name", file, `Name: site.Name + "-" + host, Namespace`, `Name: host, Namespace`, "can't prove"},
		{"another image", file, "Image: site.Spec.Image", `Image: "nginx"`, "can't prove"},
		{"ignores an error", file, update, "		_, _ = controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {\n			deploy.Spec.Template.Spec.Containers = []corev1.Container{{Name: \"web\", Image: site.Spec.Image}}\n			return ctrl.SetControllerReference(&site, deploy, r.Scheme)\n		})\n", keeps},
		{"promises too little", file, "	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))\n", "", "Reconcile"},
		{"says nothing of names in other packages", "model.cube", "names.Site == key && names.Child.Namespace == key.Namespace", "names.Site == key", "can't prove"},
	})
}
