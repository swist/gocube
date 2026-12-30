package main

import (
	"strings"
	"testing"
)

const makeBinding = `	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, binding, func() error {
		binding.Labels = map[string]string{"website-namespace": req.Namespace, "website": req.Name}
		binding.RoleRef = rbacv1.RoleRef{Kind: "ClusterRole", Name: name}
		return nil
	})
	return ctrl.Result{}, err
`

// TestRoles has a Reconcile that makes two objects. Each proof is about one of them, whichever it is.
func TestRoles(t *testing.T) {
	const (
		file = "controller.cube"
		ends = "what is ensured here"
		one  = `		if err := r.Delete(ctx, binding); err != nil && !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
`
	)
	editPackage(t, "roles", []edit{
		{"as it is", file, "makes both", "makes both", ""},
		{"only makes the role", file, makeBinding, "	return ctrl.Result{}, nil\n", ends},
		{"only deletes the role", file, one, "", "client.Writer.Update requires"},
		{"stops if there's no binding", file, one, strings.Replace(one, " && !apierrors.IsNotFound(err)", "", 1), ends},
		{"Create for the binding", file, makeBinding, "	return ctrl.Result{}, r.Create(ctx, binding)\n", "client.Writer.Create requires"},
		{"one with another name", file, "&rbacv1.ClusterRole{ObjectMeta: metav1.ObjectMeta{Name: name}}", "&rbacv1.ClusterRole{ObjectMeta: metav1.ObjectMeta{Name: req.Name}}", "can't prove"},
		{"without the namespace", file, `		role.Labels = map[string]string{"website-namespace": req.Namespace, "website": req.Name}`, `		role.Labels = map[string]string{"website": req.Name}`, "can't prove"},
	})
}

// TestRolesSetup is about what calls Reconcile. The Reconcile in it only says that it does all
// that it has to, because the real one takes a minute to check.
func TestRolesSetup(t *testing.T) {
	files := filesOf(t, "roles")
	src := files["controller.cube"]
	start, end := strings.Index(src, "	var site api.Website\n	if err := r.Get"), strings.Index(src, "// website says")
	src = src[:start] + "	later()\n	return ctrl.Result{}, nil\n}\n\ntrusted func later()\n	ensures false\n\n" + src[end:]
	for _, line := range []string{"	apierrors \"k8s.io/apimachinery/pkg/api/errors\"\n", "	metav1 \"k8s.io/apimachinery/pkg/apis/meta/v1\"\n", "	\"sigs.k8s.io/controller-runtime/pkg/controller/controllerutil\"\n"} {
		src = strings.Replace(src, line, "", 1)
	}
	files["controller.cube"], files["later.go"] = src, "package roles\n\nfunc later() {}\n"
	const (
		file = "controller.cube"
		role = "		Watches(&rbacv1.ClusterRole{}, handler.EnqueueRequestsFromMapFunc(website)).\n"
	)
	editFiles(t, files, []edit{
		{"as it is", file, role, role, ""},
		{"doesn't watch roles", file, role, "", "Complete requires"},
		{"Owns doesn't see labels", file, role, "		Owns(&rbacv1.ClusterRole{}).\n", "Complete requires"},
		{"the same name", file, role, "		Watches(&rbacv1.ClusterRole{}, &handler.EnqueueRequestForObject{}).\n", "Complete requires"},
		{"the wrong label", file, `Name: labels["website"]`, `Name: labels["name"]`, "what is ensured here"},
		{"asks for nothing", file, `	return []reconcile.Request{{NamespacedName: types.NamespacedName{Namespace: labels["website-namespace"], Name: labels["website"]}}}`, "	return nil", "what is ensured here"},
		{"a func that says nothing", file, "	ensures asksFor(result, namedBy(obj))\n", "", "what this func has to give"},
	})
}
