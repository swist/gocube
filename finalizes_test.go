package main

import (
	"strings"
	"testing"
)

const finalizesHead = `
const finalizer = "web.example.com/cleanup"
pure func childOf(site api.Website) types.NamespacedName { return types.NamespacedName{Namespace: "infra", Name: site.Namespace + "-" + site.Name} }
pure func running(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[childOf(site)]
	return ok && size(d) == wanted(site)
}
// goes is so if it's gone, or on its way.
pure func goes(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[childOf(site)]
	return !ok || d.DeletionTimestamp != nil
}
pure func away(site api.Website, c Cluster) bool {
	_, ok := c.Deployments[childOf(site)]
	return !ok
}
`

const finalizesSetup = `
checked func (r *Reconciler) SetupWithManager(mgr ctrl.Manager) error requires frozen(r) && mgr != nil {
	return ctrl.NewControllerManagedBy(mgr).For(&api.Website{}).Watches(&appsv1.Deployment{}, handler.EnqueueRequestsFromMapFunc(func(ctx context.Context, obj client.Object) []ctrl.Request { return nil })).Complete(r)
}
checked func main() {}
`

const finalizesFunc = `
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	settles running
	finalizes goes
{
	var site api.Website
	if err := r.Get(ctx, req.NamespacedName, &site); err != nil { return ctrl.Result{}, client.IgnoreNotFound(err) }
	key := types.NamespacedName{Namespace: "infra", Name: site.Namespace + "-" + site.Name}
	child := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: key.Name, Namespace: key.Namespace}}
	if !site.DeletionTimestamp.IsZero() {
		if !controllerutil.ContainsFinalizer(&site, finalizer) { return ctrl.Result{}, nil }
		if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }
		controllerutil.RemoveFinalizer(&site, finalizer)
		return ctrl.Result{}, r.Update(ctx, &site)
	}
	if !controllerutil.ContainsFinalizer(&site, finalizer) {
		controllerutil.AddFinalizer(&site, finalizer)
		if err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }
	}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, child, func() error {
		n := wanted(site)
		child.Spec.Replicas = &n
		return nil
	})
	return ctrl.Result{}, err
}
`

// TestFinalizes has controllers that clean up before their object goes.
func TestFinalizes(t *testing.T) {
	needsKubernetes(t)
	usual := settlesHead + finalizesHead + finalizesFunc + finalizesSetup
	add := strings.Split(strings.Split(usual, "	if !controllerutil.ContainsFinalizer(&site, finalizer) {\n")[1], "	_, err :=")[0]
	del := "if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }"
	waits := `if err := r.Get(ctx, key, child); err == nil {
			if child.DeletionTimestamp == nil {
				if err := r.Delete(ctx, child); err != nil { return ctrl.Result{}, client.IgnoreNotFound(err) }
			}
			return ctrl.Result{RequeueAfter: time.Second}, nil
		} else if !apierrors.IsNotFound(err) { return ctrl.Result{}, err }`
	runSettles(t, []settlesCase{
		{"usual", usual, ""},
		{"returns after adding it", changed(t, usual, "if err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }\n	}\n	_, err", "return ctrl.Result{}, r.Update(ctx, &site)\n	}\n	_, err"), ""},
		{"never adds it", changed(t, usual, "	if !controllerutil.ContainsFinalizer(&site, finalizer) {\n"+add, ""), "the finalizer may not be on here"},
		{"takes it off first", changed(t, usual, "		controllerutil.RemoveFinalizer(&site, finalizer)\n		return ctrl.Result{}, r.Update(ctx, &site)\n", "		return ctrl.Result{}, nil\n",
			"		if err := r.Delete(ctx, child)", "		controllerutil.RemoveFinalizer(&site, finalizer)\n		if err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }\n		if err := r.Delete(ctx, child)"), "holds when this takes the finalizer off"},
		{"ignores the error", changed(t, usual, "if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }", "_ = r.Delete(ctx, child)"), "holds when this takes the finalizer off"},
		{"forgets to take it off", changed(t, usual, "		controllerutil.RemoveFinalizer(&site, finalizer)\n		return ctrl.Result{}, r.Update(ctx, &site)\n", "		return ctrl.Result{}, nil\n"), "the finalizer still on"},
		{"waits for ever", changed(t, usual, "		controllerutil.RemoveFinalizer(&site, finalizer)\n		return ctrl.Result{}, r.Update(ctx, &site)\n", "		return ctrl.Result{RequeueAfter: time.Second}, nil\n"), "may hold already when a good run begins"},
		{"doesn't clean up", changed(t, usual, "if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }", ""), "can't prove that goes holds"},
		{"deletes and waits", changed(t, usual, "finalizes goes", "finalizes away", del, waits), "holds when this takes the finalizer off"},
		{"asks the server and waits", changed(t, usual, "finalizes goes", "finalizes away", del, strings.Replace(waits, "r.Get", "r.APIReader.Get", 1), "Scheme *runtime.Scheme }", "Scheme *runtime.Scheme; APIReader client.Reader }", "Scheme != nil\n", "Scheme != nil && APIReader != nil\n", "checked func main() {}", "checked func setup(mgr ctrl.Manager) error requires mgr != nil { return (&Reconciler{Client: mgr.GetClient(), Scheme: mgr.GetScheme(), APIReader: mgr.GetAPIReader()}).SetupWithManager(mgr) }\nchecked func main() {}"), ""},
		{"says nothing about it", changed(t, usual, "\tfinalizes goes\n", ""), ""},
		{"patches", changed(t, usual, "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Update(ctx, &site)", "old := site.DeepCopy()\n\t\tcontrollerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Patch(ctx, &site, client.MergeFrom(old))"), ""},
		{"adds with a patch", changed(t, usual, "controllerutil.AddFinalizer(&site, finalizer)\n\t\tif err := r.Update(ctx, &site)", "old := site.DeepCopy()\n\t\tcontrollerutil.AddFinalizer(&site, finalizer)\n\t\tif err := r.Patch(ctx, &site, client.MergeFrom(old))"), ""},
		{"asks AddFinalizer", changed(t, usual, "	if !controllerutil.ContainsFinalizer(&site, finalizer) {\n		controllerutil.AddFinalizer(&site, finalizer)\n", "	if controllerutil.AddFinalizer(&site, finalizer) {\n"), ""},
		{"nil instead of IsZero", changed(t, usual, "!site.DeletionTimestamp.IsZero()", "site.ObjectMeta.DeletionTimestamp != nil"), ""},
		{"retries", changed(t, usual, "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Update(ctx, &site)", `return ctrl.Result{}, retry.RetryOnConflict(retry.DefaultRetry, func() error {
			var now api.Website
			if err := r.Get(ctx, req.NamespacedName, &now); err != nil { return client.IgnoreNotFound(err) }
			controllerutil.RemoveFinalizer(&now, finalizer)
			return r.Update(ctx, &now)
		})`), ""},
		{"ignores an error of the last Update", changed(t, usual, "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Update(ctx, &site)", "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\t_ = r.Update(ctx, &site)\n\t\treturn ctrl.Result{}, nil"), "if this fails, nothing may call Reconcile again"},
		{"ignores an error of the last Patch", changed(t, usual, "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Update(ctx, &site)", "old := site.DeepCopy()\n\t\tcontrollerutil.RemoveFinalizer(&site, finalizer)\n\t\t_ = r.Patch(ctx, &site, client.MergeFrom(old))\n\t\treturn ctrl.Result{}, nil"), "if this fails, nothing may call Reconcile again"},
		{"ignores a conflict", changed(t, usual, "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\treturn ctrl.Result{}, r.Update(ctx, &site)", "controllerutil.RemoveFinalizer(&site, finalizer)\n\t\tif err := r.Update(ctx, &site); err != nil && !apierrors.IsConflict(err) && !apierrors.IsNotFound(err) { return ctrl.Result{}, err }\n\t\treturn ctrl.Result{}, nil"), ""},
		{"gives up when Delete fails", changed(t, usual, del, "if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, nil }"), "if this fails, nothing may call Reconcile again"},
		{"deletes although Get failed", changed(t, usual, "finalizes goes", "finalizes away", del, "old := &appsv1.Deployment{}\n\t\tif err := r.Get(ctx, key, old); err == nil {\n\t\t\tif old.DeletionTimestamp != nil { return ctrl.Result{}, nil }\n\t\t\treturn ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, child))\n\t\t}\n\t\tif err := r.Delete(ctx, child); !apierrors.IsNotFound(err) { return ctrl.Result{}, err }"), ""},
		{"gives up because Get failed", changed(t, usual, del, "if err := r.Get(ctx, key, &appsv1.Deployment{}); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, nil }\n\t\t"+del), "if this fails, nothing may call Reconcile again"},
		{"tries again later", changed(t, usual, del, "if err := r.Delete(ctx, child); client.IgnoreNotFound(err) != nil { return ctrl.Result{RequeueAfter: time.Minute}, nil }"), ""},
		{"asks for the wrong name", changed(t, usual, "handler.EnqueueRequestsFromMapFunc(func(ctx context.Context, obj client.Object) []ctrl.Request { return nil })", "&handler.EnqueueRequestForObject{}"), "EnqueueRequestForObject calls Reconcile with the name"},
		{"says that it's gone", changed(t, usual, "finalizes goes", "finalizes away"), "may not hold yet when this takes the finalizer off"},
	})
}

const cleansUpAll = `
const finalizer = "web.example.com/cleanup"
pure func labelled(site api.Website, d appsv1.Deployment) bool { return d.Labels["web.example.com/owner"] == site.Namespace + "." + site.Name }
// noneLeft: all that have our label are gone, or on their way.
proof noneLeft(site api.Website, c Cluster) bool {
	return every(c.Deployments, func(key types.NamespacedName, d appsv1.Deployment) bool { return !labelled(site, d) || key.Namespace != "infra" || d.DeletionTimestamp != nil })
}
proof reallyNoneLeft(site api.Website, c Cluster) bool {
	return every(c.Deployments, func(key types.NamespacedName, d appsv1.Deployment) bool { return !labelled(site, d) || key.Namespace != "infra" })
}
`

const deletesAll = `
	owner := client.MatchingLabels{"web.example.com/owner": site.Namespace + "." + site.Name}
	if !site.DeletionTimestamp.IsZero() {
		if !controllerutil.ContainsFinalizer(&site, finalizer) { return ctrl.Result{}, nil }
		if err := r.DeleteAllOf(ctx, &appsv1.Deployment{}, client.InNamespace("infra"), owner); err != nil { return ctrl.Result{}, err }
		controllerutil.RemoveFinalizer(&site, finalizer)
		return ctrl.Result{}, r.Update(ctx, &site)
	}
	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }
	}
	for i := range site.Spec.Hosts {
		d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Namespace + "-" + site.Name + "-" + site.Spec.Hosts[i], Namespace: "infra"}}
		_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
			n := wanted(site)
			d.Spec.Replicas = &n
			d.Labels = owner
			return nil
		})
		if err != nil { return ctrl.Result{}, err }
	}
	return ctrl.Result{}, nil`

const allInInfra = `
pure func hosted(site api.Website, c Cluster, host string) bool {
	d, ok := c.Deployments[types.NamespacedName{Namespace: "infra", Name: site.Namespace + "-" + site.Name + "-" + host}]
	return ok && size(d) == wanted(site)
}
proof allThere(site api.Website, c Cluster) bool { return every(site.Spec.Hosts, func(i int, host string) bool { return hosted(site, c, host) }) }
`

// TestCleansUpAll has controllers with many children in another namespace, which have to go first.
func TestCleansUpAll(t *testing.T) {
	needsKubernetes(t)
	whole := func(finalizes, body string) string {
		return settlesHead + cleansUpAll + allInInfra + strings.Replace(strings.Replace(settlesFunc, "settles upToDate", "settles allThere\n\tfinalizes "+finalizes, 1), "BODY", body, 1) + finalizesSetup
	}
	usual := whole("noneLeft", deletesAll)
	all := `if err := r.DeleteAllOf(ctx, &appsv1.Deployment{}, client.InNamespace("infra"), owner); err != nil { return ctrl.Result{}, err }`
	live := func(text string) string {
		return changed(t, strings.ReplaceAll(text, "r.List(", "r.APIReader.List("), "Scheme *runtime.Scheme }", "Scheme *runtime.Scheme; APIReader client.Reader }", "Scheme != nil\n", "Scheme != nil && APIReader != nil\n",
			"checked func main() {}", "checked func setup(mgr ctrl.Manager) error requires mgr != nil { return (&Reconciler{Client: mgr.GetClient(), Scheme: mgr.GetScheme(), APIReader: mgr.GetAPIReader()}).SetupWithManager(mgr) }\nchecked func main() {}")
	}
	const list = `var left appsv1.DeploymentList
		if err := r.List(ctx, &left, client.InNamespace("infra"), owner); err != nil { return ctrl.Result{}, err }
		`
	const loop = `for i := range left.Items {
			if err := r.Delete(ctx, &left.Items[i]); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }
		}`
	each := changed(t, usual, all, list+loop)
	waits := changed(t, whole("reallyNoneLeft", deletesAll), all, list+"if len(left.Items) > 0 {\n\t\t"+loop+"\n\t\treturn ctrl.Result{RequeueAfter: time.Second}, nil\n\t\t}")
	one := changed(t, waits, loop, "if err := r.Delete(ctx, &left.Items[0]); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }")
	collects := changed(t, each, loop, `var errs []error
		for i := range left.Items {
			if err := r.Delete(ctx, &left.Items[i]); client.IgnoreNotFound(err) != nil { errs = append(errs, err) }
		}
		if len(errs) > 0 { return ctrl.Result{}, errs[0] }`)
	runSettles(t, []settlesCase{
		{"all of", usual, ""},
		{"all of, and waits", changed(t, waits, list, all+"\n\t\t"+list), "holds when this takes the finalizer off"},
		{"all of, and asks the server", live(changed(t, waits, list, all+"\n\t\t"+list)), ""},
		{"other label", changed(t, usual, `"infra"), owner)`, `"infra"), client.MatchingLabels{"app": site.Name})`), "but not its namespace"},
		{"each", live(each), ""},
		{"each, from the cache of another field", changed(t, live(each), "APIReader: mgr.GetAPIReader()", "APIReader: mgr.GetClient()"), "holds when this takes the finalizer off"},
		{"each, from the cache", each, "holds when this takes the finalizer off"},
		{"waits", live(waits), ""},
		{"one at a time", live(one), ""},
		{"collects errors", live(collects), ""},
		{"skips those on their way", live(changed(t, waits, "for i := range left.Items {\n", "for i := range left.Items {\n\t\t\tif left.Items[i].DeletionTimestamp != nil { continue }\n")), ""},
		{"waits for others", live(changed(t, waits, `"infra"), owner); err`, `"infra")); err`)), "may hold already when a good run begins"},
		{"collects errors and goes on", changed(t, live(collects), "if len(errs) > 0 { return ctrl.Result{}, errs[0] }", "_ = errs"), "holds when this takes the finalizer off"},
	})
}
