package main

import (
	"strings"
	"testing"
)

// TestRollout has a Reconcile that sends patches: server-side apply, and a merge patch for a status.
func TestRollout(t *testing.T) {
	const (
		file  = "controller.cube"
		ends  = "what is ensured here"
		apply = `r.Patch(ctx, deploy, client.Apply, client.FieldOwner("website"), client.ForceOwnership)`
		patch = "	return ctrl.Result{}, r.Status().Patch(ctx, &site, client.MergeFrom(before))\n"
		same  = `	if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {
		return ctrl.Result{}, nil
	}
`
		ready  = "	site.Status.ReadyReplicas = deploy.Status.ReadyReplicas\n"
		copied = "	before := site.DeepCopy()\n"
		owner  = `	if err := ctrl.SetControllerReference(&site, deploy, r.Scheme); err != nil {
		return ctrl.Result{}, err
	}
`
	)
	editPackage(t, "rollout", []edit{
		{"as it is", file, "whatever there is", "whatever there is", ""},
		{"always sends the status", file, same, "", ""},
		{"without force", file, `client.FieldOwner("website"), client.ForceOwnership`, `client.FieldOwner("website")`, "client.Writer.Patch requires"},
		{"without an owner of the fields", file, `client.FieldOwner("website"), `, "", "client.Writer.Patch requires"},
		{"without a kind", file, `, Kind: "Deployment"`, "", "client.Writer.Patch requires"},
		{"another kind", file, `Kind: "Deployment"`, `Kind: "StatefulSet"`, "client.Writer.Patch requires"},
		{"what the server has", file, apply, apply + "; err != nil {\n		return ctrl.Result{}, err\n	}\n	if err := " + apply, "client.Writer.Patch requires"},
		{"without an owner", file, owner, "", "can't prove"},
		{"another image", file, "Image: site.Spec.Image", `Image: "nginx"`, "can't prove"},
		{"an image that isn't there", file, ` || site.Spec.Image == ""`, "", "client.Writer.Patch requires"},
		{"ignores an error of Apply", file, "err := " + apply + "; err != nil", "err := " + apply + "; false && err != nil", ends},
		{"no status", file, same + copied + ready + patch, "	return ctrl.Result{}, nil\n", ends},
		{"ignores an error of the status", file, patch, "	_ = r.Status().Patch(ctx, &site, client.MergeFrom(before))\n	return ctrl.Result{}, nil\n", ends},
		{"copies it too late", file, copied + ready, ready + copied, ends},
		{"another number", file, ready, "	site.Status.ReadyReplicas = 1\n", "client.SubResourceWriter.Patch requires"},
		{"the patch for the whole object", file, "r.Status().Patch(", "r.Patch(", "client.Writer.Patch requires"},
		{"Update for the status", file, "r.Status().Patch(ctx, &site, client.MergeFrom(before))", "r.Status().Update(ctx, &site)", "Update requires"},
		{"doesn't look at Deployments", file, "		Owns(&appsv1.Deployment{}).\n", "", "Complete requires"},
		{"promises too little", file, "	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))\n", "", "Reconcile"},
	})
}

// TestReconcilePromises leaves a part of the contract out, in each package. Complete notices.
func TestReconcilePromises(t *testing.T) {
	for _, name := range []string{"website", "tenant", "bucket"} {
		for _, part := range []string{"kept", "wakes"} {
			files := filesOf(t, name)
			line := "	ensures " + part + "(run.Now, Ends(run.Good, err != nil || result.RequeueAfter > 0))\n"
			if name != "tenant" {
				line = "	ensures kube." + strings.ToUpper(part[:1]) + part[1:] + "(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))\n"
			}
			if !strings.Contains(files["controller.cube"], line) {
				t.Fatalf("%s: no such line: %s", name, line)
			}
			editFiles(t, files, []edit{{name + " " + part, "controller.cube", line, "", "Reconcile"}})
		}
	}
}
