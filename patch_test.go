package main

import (
	"strings"
	"testing"
)

// TestMergePatch has controllers that change a Deployment with a merge patch, or with CreateOrPatch.
func TestMergePatch(t *testing.T) {
	const (
		file   = "controller.cube"
		ends   = "what is ensured here"
		read   = "	deploy.Spec.Replicas = &replicas\n"
		image  = "	deploy.Spec.Template.Spec.Containers = containers\n"
		owner  = "	if err := ctrl.SetControllerReference(&site, &deploy, r.Scheme); err != nil {\n		return ctrl.Result{}, err\n	}\n"
		change = read + image + owner
		update = change + "	return ctrl.Result{}, r.Update(ctx, &deploy)\n"
		before = "	before := deploy.DeepCopy()\n"
		patch  = "	return ctrl.Result{}, r.Patch(ctx, &deploy, client.MergeFrom(before))\n"
	)
	editPackage(t, "website", []edit{
		{"patches", file, update, before + change + patch, ""},
		{"copies it too late", file, update, change + before + patch, "can't prove"},
		{"copies it after the replicas", file, update, read + before + image + owner + patch, "can't prove"},
		{"forgets the image", file, update, before + read + owner + patch, "can't prove"},
		{"ignores the error", file, update, before + change + "	_ = r.Patch(ctx, &deploy, client.MergeFrom(before))\n	return ctrl.Result{}, nil\n", ends},
		{"changes the copy", file, update, before + change + "	p := client.MergeFrom(before)\n	before.Spec.Replicas = &replicas\n	return ctrl.Result{}, r.Patch(ctx, &deploy, p)\n", "before"},
		{"patches the Website", file, update, before + change + "	return ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(before))\n", "can't prove"},
	})

	const (
		loop    = "controllerutil.CreateOrUpdate(ctx"
		patches = "controllerutil.CreateOrPatch(ctx"
		body    = "			deploy.Spec.Template.Spec.Containers = []corev1.Container{{Name: \"web\", Image: site.Spec.Image}}\n"
		ref     = "			return ctrl.SetControllerReference(&site, deploy, r.Scheme)\n"
	)
	editPackage(t, "hosts", []edit{
		{"CreateOrPatch", file, loop, patches, ""},
		{"CreateOrPatch without the image", file, "controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {\n" + body, "controllerutil.CreateOrPatch(ctx, r.Client, deploy, func() error {\n", "can't prove"},
		{"CreateOrPatch without an owner", file, "controllerutil.CreateOrUpdate(ctx, r.Client, deploy, func() error {\n" + body + ref, "controllerutil.CreateOrPatch(ctx, r.Client, deploy, func() error {\n" + body + "			return nil\n", "can't prove"},
	})
}

// TestSpecChanges listens only to a new spec of the Website.
func TestSpecChanges(t *testing.T) {
	const site = "For(&api.Website{})"
	with := func(p string) string { return "For(&api.Website{}, builder.WithPredicates(" + p + "))" }
	for _, name := range []string{"website", "hosts"} {
		files := filesOf(t, name)
		files["controller.cube"] = strings.Replace(files["controller.cube"], "	\"sigs.k8s.io/controller-runtime/pkg/client\"\n", "	\"sigs.k8s.io/controller-runtime/pkg/builder\"\n	\"sigs.k8s.io/controller-runtime/pkg/client\"\n	\"sigs.k8s.io/controller-runtime/pkg/predicate\"\n", 1)
		editFiles(t, files, []edit{
			{name + " GenerationChangedPredicate", "controller.cube", site, with("predicate.GenerationChangedPredicate{}"), ""},
			{name + " labels", "controller.cube", site, with("predicate.LabelChangedPredicate{}"), "can't prove"},
			{name + " both", "controller.cube", site, with("predicate.Or(predicate.GenerationChangedPredicate{}, predicate.LabelChangedPredicate{})"), ""},
		})
	}
}
