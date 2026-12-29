package main

import (
	"strings"
	"testing"
)

const serverSideApply = `
	n := wanted(site)
	d := &appsv1.Deployment{
		TypeMeta: metav1.TypeMeta{APIVersion: "apps/v1", Kind: "Deployment"},
		ObjectMeta: metav1.ObjectMeta{Name: site.Name, Namespace: site.Namespace, Labels: map[string]string{"app": site.Name}},
		Spec: appsv1.DeploymentSpec{Replicas: &n},
	}
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil { return ctrl.Result{}, err }
	return ctrl.Result{}, r.Patch(ctx, d, client.Apply, client.FieldOwner("website"), client.ForceOwnership)`

// TestApply has controllers that use server-side apply.
func TestApply(t *testing.T) {
	needsKubernetes(t)
	apply := settlesHead + strings.Replace(settlesFunc, "BODY", serverSideApply, 1) + settlesSetup
	matches := "return ok && size(d) == wanted(site)\n}\npure func gone"
	labels := func(is string) string {
		return changed(t, apply, matches, "return ok && size(d) == wanted(site) && "+is+"\n}\npure func gone")
	}
	end := "can't prove that upToDate holds at the end"
	runSettles(t, []settlesCase{
		{"apply", apply, ""},
		{"label", labels(`d.Labels["app"] == site.Name`), ""},
		{"other label", labels(`d.Labels["other"] == ""`), end},
		{"field that isn't sent", labels(`!d.Spec.Paused`), end},
		{"number", changed(t, labels(`d.Spec.MinReadySeconds == 5`), "Replicas: &n},\n", "Replicas: &n, MinReadySeconds: 5},\n"), ""},
		{"number that isn't sent", labels(`d.Spec.MinReadySeconds == 0`), end},
		{"text that isn't sent", labels(`d.Spec.Template.Name == ""`), end},
		{"pointer that isn't sent", labels(`d.Spec.RevisionHistoryLimit == nil`), end},
		{"wrong size", changed(t, apply, "n := wanted(site)\n\td", "n := wanted(site) + 1\n\td"), end},
		{"no kind", changed(t, apply, `, Kind: "Deployment"`, ""), "refuses it without a kind"},
		{"no force", changed(t, apply, ", client.ForceOwnership)", ")"), "Add client.ForceOwnership"},
		{"no field owner", changed(t, apply, `client.FieldOwner("website"), `, ""), "without an owner for the fields"},
		{"no controller", changed(t, apply, "if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil { return ctrl.Result{}, err }", ""), "Owns(&appsv1.Deployment{}) only looks at"},
		{"from the server", changed(t, apply, "return ctrl.Result{}, r.Patch(ctx, d,", "var have appsv1.Deployment\n\tif err := r.Get(ctx, req.NamespacedName, &have); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n\td.ResourceVersion = have.ResourceVersion\n\treturn ctrl.Result{}, r.Patch(ctx, d,"), "may come from the server"},
		{"swallows", changed(t, apply, "return ctrl.Result{}, r.Patch(ctx, d, client.Apply, client.FieldOwner(\"website\"), client.ForceOwnership)", "_ = r.Patch(ctx, d, client.Apply, client.FieldOwner(\"website\"), client.ForceOwnership)\n\treturn ctrl.Result{}, nil"), "if this fails, nothing may call Reconcile again"},
	})
}
