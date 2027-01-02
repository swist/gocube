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
		update = "	return ctrl.Result{}, r.Status().Update(ctx, &site)\n"
		ready0 = "	site.Status.ReadyReplicas = 0\n	if err := r.Status().Update(ctx, &site); err != nil {\n		return ctrl.Result{}, err\n	}\n"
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
		{"Update for the status", file, "r.Status().Patch(ctx, &site, client.MergeFrom(before))", "r.Status().Update(ctx, &site)", ""},
		{"Update in every run", file, same + copied + ready + patch, ready + update, ""},
		{"ignores an error of Update", file, patch, "	_ = r.Status().Update(ctx, &site)\n	return ctrl.Result{}, nil\n", ends},
		{"Update before Apply", file, "	labels := ", ready0 + "	labels := ", "can't prove"},
		{"Update for the whole object", file, patch, "	return ctrl.Result{}, r.Update(ctx, &site)\n", "client.Writer.Update requires"},
		{"doesn't look at Deployments", file, "		Owns(&appsv1.Deployment{}).\n", "", "Complete requires"},
		{"without the predicate in the model", file, "For(&api.Website{})", "For(&api.Website{}, builder.WithPredicates())", "Complete requires"},
		{"promises too little", file, "	ensures kube.Wakes(controller(), run.Now, kube.Ends(run.Good, err != nil || result.RequeueAfter > 0))\n", "", "Reconcile"},
	})
}

// How rollout writes the status, and other ways to do it.
const (
	statusSame   = "	if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {\n		return ctrl.Result{}, nil\n	}\n"
	statusSet    = "	site.Status.ReadyReplicas = deploy.Status.ReadyReplicas\n"
	statusBefore = statusSame + "	before := site.DeepCopy()\n" + statusSet
	statusPatch  = "	return ctrl.Result{}, r.Status().Patch(ctx, &site, client.MergeFrom(before))\n"
	statusUpdate = "	return ctrl.Result{}, r.Status().Update(ctx, &site)\n"
)

// TestRolloutPredicate has the same controller, but it only hears of a new spec. So it doesn't hear of its own status, and what
// it reads of that can be old. Then it may look as if nothing was left to do.
func TestRolloutPredicate(t *testing.T) {
	only := onlySpec(t, "rollout")
	only["controller.cube"] = strings.Replace(only["controller.cube"], "	ctrl \"sigs", "	\"k8s.io/client-go/util/retry\"\n	ctrl \"sigs", 1)
	only["controller.cube"] += "\nvar _ = retry.DefaultRetry\n"
	editFiles(t, only, []edit{
		{"as it is", "controller.cube", statusBefore + statusPatch, statusBefore + statusPatch, "what is ensured here"},
		{"Update if it's different", "controller.cube", statusPatch, statusUpdate, "what is ensured here"},
		{"Update in every run", "controller.cube", statusBefore + statusPatch, statusSet + statusUpdate, ""},
		{"a patch in every run", "controller.cube", statusSame, "", "what is ensured here"},
		{"tries again", "controller.cube", statusBefore + statusPatch, "	return ctrl.Result{}, " + retriedStatus + "\n", ""},
		{"tries again if it's different", "controller.cube", statusBefore + statusPatch, "	return ctrl.Result{}, " + retriedIfDifferent + "\n", "what is ensured here"},
	})
	// A GenerationChangedPredicate has funcs in it, so Go panics here. The model compares two options of a Patch, where one can't be.
	files := onlySpec(t, "rollout")
	files["controller.cube"] = strings.Replace(files["controller.cube"], statusBefore+statusPatch, statusSet+statusUpdate, 1)
	editFiles(t, files, []edit{
		{"compares two predicates", "controller.cube", "// SetupWithManager", "checked func equalPredicates(a, b predicate.Predicate) bool { return a == b }\n\n// SetupWithManager", "this compares two interfaces"},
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
