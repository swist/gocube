package main

import (
	"strings"
	"testing"
)

const perHost = `
pure func hostKey(site api.Website, host string) types.NamespacedName { return types.NamespacedName{Namespace: site.Namespace, Name: site.Name + "-" + host} }
pure func served(site api.Website, c Cluster, host string) bool {
	d, ok := c.Deployments[hostKey(site, host)]
	return ok && size(d) == wanted(site)
}
proof allThere(site api.Website, c Cluster) bool {
	return every(site.Spec.Hosts, func(i int, host string) bool { return served(site, c, host) })
}
`

const loopCreateOrUpdate = `
	for _, host := range site.Spec.Hosts {
		d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name + "-" + host, Namespace: site.Namespace}}
		_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
			n := wanted(site)
			d.Spec.Replicas = &n
			return ctrl.SetControllerReference(&site, d, r.Scheme)
		})
		if err != nil { return ctrl.Result{}, err }
	}
	return ctrl.Result{}, nil`

const loopGetThenWrite = `
	for i := range site.Spec.Hosts {
		key := hostKey(site, site.Spec.Hosts[i])
		n := wanted(site)
		var have appsv1.Deployment
		err := r.Get(ctx, key, &have)
		if apierrors.IsNotFound(err) {
			want := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: key.Name, Namespace: key.Namespace}, Spec: appsv1.DeploymentSpec{Replicas: &n}}
			if err := ctrl.SetControllerReference(&site, want, r.Scheme); err != nil { return ctrl.Result{}, err }
			if err := r.Create(ctx, want); err != nil { return ctrl.Result{}, err }
			continue
		}
		if err != nil { return ctrl.Result{}, err }
		if size(have) == wanted(site) && metav1.IsControlledBy(&have, &site) { continue }
		have.Spec.Replicas = &n
		if err := ctrl.SetControllerReference(&site, &have, r.Scheme); err != nil { return ctrl.Result{}, err }
		if err := r.Update(ctx, &have); err != nil { return ctrl.Result{}, err }
	}
	return ctrl.Result{}, nil`

func TestChildren(t *testing.T) {
	needsKubernetes(t)
	whole := func(body string) string {
		return settlesHead + perHost + strings.Replace(strings.Replace(settlesFunc, "upToDate", "allThere", 1), "BODY", body, 1) + settlesSetup
	}
	util := whole(loopCreateOrUpdate)
	end := "can't prove that allThere holds at the end"
	manual := whole(loopGetThenWrite)
	numbered := func(text string) string {
		return changed(t, strings.ReplaceAll(text, `site.Name + "-" + host`, `fmt.Sprintf("%s-%d", site.Name, i)`),
			"hostKey(site api.Website, host string)", "hostKey(site api.Website, i int)", "c Cluster, host string)", "c Cluster, i int)", "[hostKey(site, host)]", "[hostKey(site, i)]",
			"served(site, c, host)", "served(site, c, i)", "for _, host := range", "for i := range")
	}
	two := changed(t, util, "[hostKey(site, host)]\n	return ok && size(d) == wanted(site)", `[hostKey(site, host)]
	e, ok2 := c.Deployments[types.NamespacedName{Namespace: site.Namespace, Name: site.Name + "-" + host + "-canary"}]
	return ok && size(d) == wanted(site) && ok2 && size(e) == 1`, "		if err != nil { return ctrl.Result{}, err }", `		if err != nil { return ctrl.Result{}, err }
		e := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name + "-" + host + "-canary", Namespace: site.Namespace}}
		_, err = controllerutil.CreateOrUpdate(ctx, r.Client, e, func() error {
			n := int32(1)
			e.Spec.Replicas = &n
			return ctrl.SetControllerReference(&site, e, r.Scheme)
		})
		if err != nil { return ctrl.Result{}, err }`)
	named := changed(t, util, "return every(site.Spec.Hosts, func(i int, host string) bool { return served(site, c, host) })",
		`return upToDate(site, c) && every(site.Spec.Hosts, func(i int, host string) bool { return served(site, c, host) })`,
		"	return ctrl.Result{}, nil", createOrUpdate)
	runSettles(t, []settlesCase{
		{"numbered", numbered(util), ""},
		{"two for each", two, end},
		{"and one more", named, ""},
		{"manual", manual, ""},
		{"manual only creates", changed(t, manual, "if size(have) == wanted(site) && metav1.IsControlledBy(&have, &site) {", "if true {"), end},
		{"stops when one is there", changed(t, manual, "metav1.IsControlledBy(&have, &site) { continue }", "metav1.IsControlledBy(&have, &site) { break }"), end},
		{"util", util, ""},
		{"stops at the first", changed(t, util, "if err != nil { return ctrl.Result{}, err }\n	}", "return ctrl.Result{}, err\n	}"), end},
		{"skips one", changed(t, util, "for _, host := range site.Spec.Hosts {", "for i, host := range site.Spec.Hosts {\n if i == 3 { continue }"), end},
		{"wrong name", changed(t, util, `Name: site.Name + "-" + host, Namespace: site.Namespace}}`, `Name: site.Name + host, Namespace: site.Namespace}}`), end},
		{"wrong size", changed(t, util, "n := wanted(site)", "n := wanted(site) + 1"), end},
		{"size of the item", changed(t, util, "for _, host := range site.Spec.Hosts {", "for i, host := range site.Spec.Hosts {", "n := wanted(site)", "n := int32(len(host))\n _ = i"), end},
		{"no owner", changed(t, util, "return ctrl.SetControllerReference(&site, d, r.Scheme)", "return nil"), "Owns(&appsv1.Deployment{}) only looks at"},
		{"no owner, Watches", changed(t, util, "return ctrl.SetControllerReference(&site, d, r.Scheme)", "return nil", "Owns(&appsv1.Deployment{})", "Watches(&appsv1.Deployment{}, handler.EnqueueRequestsFromMapFunc(func(ctx context.Context, obj client.Object) []ctrl.Request { return nil }))"), ""},
		{"no owner, Watches for the same name", changed(t, util, "return ctrl.SetControllerReference(&site, d, r.Scheme)", "return nil", "Owns(&appsv1.Deployment{})", "Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})"), "EnqueueRequestForObject calls Reconcile with the name"},
		{"swallows", changed(t, util, "if err != nil { return ctrl.Result{}, err }\n	}", "_ = err\n	}"), "if this fails, nothing may call Reconcile again"},
	})
}

const pruned = `
pure func ownedBy(d appsv1.Deployment, site api.Website) bool { return metav1.IsControlledBy(&d, &site) }
pure func isWanted(site api.Website, name string) bool
	ensures every(site.Spec.Hosts, func(j int, host string) bool { return result || name != site.Name + "-" + host })
{
	for i := 0; i < len(site.Spec.Hosts); i++
		invariant 0 <= i && i <= len(site.Spec.Hosts)
		invariant every(site.Spec.Hosts, func(j int, host string) bool { return i <= j || name != site.Name + "-" + host })
	{
		if name == site.Name + "-" + site.Spec.Hosts[i] { return true }
	}
	return false
}
proof onlyWanted(site api.Website, c Cluster) bool {
	return every(c.Deployments, func(key types.NamespacedName, d appsv1.Deployment) bool {
		return !ownedBy(d, site) || key.Namespace != site.Namespace || isWanted(site, key.Name)
	})
}
`

const pruneLoop = `
	var have appsv1.DeploymentList
	if err := r.List(ctx, &have, client.InNamespace(site.Namespace)); err != nil { return ctrl.Result{}, err }
	for i := range have.Items {
		d := &have.Items[i]
		if !metav1.IsControlledBy(d, &site) || isWanted(site, d.Name) { continue }
		if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }
	}`

// TestPrune has a controller that deletes children that aren't wanted any more.
func TestPrune(t *testing.T) {
	needsKubernetes(t)
	whole := func(settles, body string) string {
		return settlesHead + perHost + pruned + strings.Replace(strings.Replace(settlesFunc, "upToDate", settles, 1), "BODY", body, 1) + settlesSetup
	}
	only := whole("onlyWanted", pruneLoop+"\n\treturn ctrl.Result{}, nil")
	end := "can't prove that onlyWanted holds at the end"
	createLoop := strings.TrimSuffix(loopCreateOrUpdate, "\n\treturn ctrl.Result{}, nil")
	const each = "proof exactly(site api.Website, c Cluster) bool { return allThere(site, c) && onlyWanted(site, c) }\n"
	both := changed(t, whole("exactly", createLoop+pruneLoop+"\n\treturn ctrl.Result{}, nil"), "checked func (r *Reconciler) Reconcile", each+"checked func (r *Reconciler) Reconcile")
	other := changed(t, whole("exactly", pruneLoop+createLoop+"\n\treturn ctrl.Result{}, nil"), "checked func (r *Reconciler) Reconcile", each+"checked func (r *Reconciler) Reconcile")
	runSettles(t, []settlesCase{
		{"both", both, ""},
		{"other way round", other, ""},
		{"ignores twice", changed(t, only, "if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil", "err := client.IgnoreNotFound(r.Delete(ctx, d))\n\t\tif client.IgnoreNotFound(err) != nil"), ""},
		{"deletes too much", changed(t, both, "|| isWanted(site, d.Name) { continue }", "{ continue }"), "can't prove that exactly holds at the end"},
		{"deletes and makes again", changed(t, other, "|| isWanted(site, d.Name) { continue }", "{ continue }"), "still matches after deleting"},
		{"wanted map", changed(t, both, "	var have appsv1.DeploymentList", `	names := map[string]bool{}
	for i, host := range site.Spec.Hosts
		invariant every(site.Spec.Hosts, func(j int, h string) bool { return i <= j || names[site.Name+"-"+h] })
		invariant every(names, func(n string, yes bool) bool { return isWanted(site, n) })
	{
		names[site.Name+"-"+host] = true
	}
	var have appsv1.DeploymentList`, "isWanted(site, d.Name) { continue }", "names[d.Name] { continue }"), ""},
		{"prune", only, ""},
		{"all namespaces", changed(t, only, ", client.InNamespace(site.Namespace)", ""), ""},
		{"only looks", changed(t, only, "if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }", "_ = d"), "need  isWanted(website, some key.Name)"},
		{"other namespace", changed(t, only, "client.InNamespace(site.Namespace)", `client.InNamespace("default")`), end},
		{"by label", changed(t, only, "client.InNamespace(site.Namespace)", `client.MatchingLabels{"app": site.Name}`), "but not its namespace"},
		{"limit", changed(t, only, "client.InNamespace(site.Namespace)", "client.InNamespace(site.Namespace), client.Limit(10)"), end},
		{"stops early", changed(t, only, "isWanted(site, d.Name) { continue }", "isWanted(site, d.Name) { break }"), end},
		{"returns after one", changed(t, only, "client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }", "err == nil || client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }"), ""},
		{"copies", changed(t, only, "for i := range have.Items {\n\t\td := &have.Items[i]", "for _, x := range have.Items {\n\t\td := &x"), ""},
	})
}

// TestAllErrors has controllers that go on after an error, and return all of them at the end.
func TestAllErrors(t *testing.T) {
	needsKubernetes(t)
	body := changed(t, loopCreateOrUpdate, "\n\tfor _, host", "\n\tvar errs []error\n\tfor _, host",
		"if err != nil { return ctrl.Result{}, err }", "if err != nil { errs = append(errs, err) }", "return ctrl.Result{}, nil", "return ctrl.Result{}, errors.Join(errs...)")
	joined := settlesHead + perHost + strings.Replace(strings.Replace(settlesFunc, "upToDate", "allThere", 1), "BODY", body, 1) + settlesSetup
	joined = changed(t, joined, "\t\"fmt\"\n", "\t\"fmt\"\n\t\"errors\"\n")
	again := body[strings.Index(body, "\tfor _, host"):strings.LastIndex(body, "\treturn")]
	lost := "if this fails, nothing may call Reconcile again"
	runSettles(t, []settlesCase{
		{"join", joined, ""},
		{"two loops", changed(t, joined, "	return ctrl.Result{}, errors.Join(errs...)", again+"	return ctrl.Result{}, errors.Join(errs...)"), ""},
		{"two loops, new list", changed(t, joined, "	return ctrl.Result{}, errors.Join(errs...)", "\terrs = nil\n"+again+"	return ctrl.Result{}, errors.Join(errs...)"), lost},
		{"aggregate", changed(t, joined, "errors.Join(errs...)", "utilerrors.NewAggregate(errs)", "\t\"errors\"\n", "\tutilerrors \"k8s.io/apimachinery/pkg/util/errors\"\n"), ""},
		{"wrapped", changed(t, joined, "errs = append(errs, err)", `errs = append(errs, fmt.Errorf("%s: %w", host, err))`), ""},
		{"if there are any", changed(t, joined, "return ctrl.Result{}, errors.Join(errs...)", "if len(errs) > 0 { return ctrl.Result{}, errors.Join(errs...) }\n\treturn ctrl.Result{}, nil"), ""},
		{"again later", changed(t, joined, "return ctrl.Result{}, errors.Join(errs...)", "if len(errs) > 0 { return ctrl.Result{RequeueAfter: time.Minute}, nil }\n\treturn ctrl.Result{}, nil"), ""},
		{"the first one", changed(t, joined, "return ctrl.Result{}, errors.Join(errs...)", "if len(errs) > 0 { return ctrl.Result{}, errs[0] }\n\treturn ctrl.Result{}, nil"), ""},
		{"the first one is nil", changed(t, joined, "var errs []error", "errs := []error{nil}", "return ctrl.Result{}, errors.Join(errs...)", "if len(errs) > 0 { return ctrl.Result{}, errs[0] }\n\treturn ctrl.Result{}, nil"), lost},
		{"forgets them", changed(t, joined, "return ctrl.Result{}, errors.Join(errs...)", "_ = errors.Join(errs...)\n\treturn ctrl.Result{}, nil"), lost},
		{"keeps the last", changed(t, joined, "errs = append(errs, err)", "errs = []error{err}"), ""},
		{"keeps none", changed(t, joined, "errs = append(errs, err)", "errs = append(errs, err)\n\t\t} else {\n\t\t\terrs = nil"), lost},
		{"adds nil", changed(t, joined, "errs = append(errs, err)", "errs = append(errs, nil)"), lost},
	})
}

// TestOnePerRun deletes one child, and leaves the others to the next runs.
func TestOnePerRun(t *testing.T) {
	needsKubernetes(t)
	whole := func(settles, body string) string {
		return settlesHead + perHost + pruned + strings.Replace(strings.Replace(settlesFunc, "upToDate", settles, 1), "BODY", body, 1) + settlesSetup
	}
	only := whole("onlyWanted", pruneLoop+"\n\treturn ctrl.Result{}, nil")
	createLoop := strings.TrimSuffix(loopCreateOrUpdate, "\n\treturn ctrl.Result{}, nil")
	const each = "proof exactly(site api.Website, c Cluster) bool { return allThere(site, c) && onlyWanted(site, c) }\n"
	both := changed(t, whole("exactly", createLoop+pruneLoop+"\n\treturn ctrl.Result{}, nil"), "checked func (r *Reconciler) Reconcile", each+"checked func (r *Reconciler) Reconcile")
	del := "if err := r.Delete(ctx, d); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }"
	runSettles(t, []settlesCase{
		{"returns after one", changed(t, only, "client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }", "err == nil || client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }"), ""},
		{"break", changed(t, only, del, del+"\n\t\tbreak"), ""},
		{"return", changed(t, only, del, del+"\n\t\treturn ctrl.Result{}, nil"), ""},
		{"requeue", changed(t, only, del, del+"\n\t\treturn ctrl.Result{Requeue: true}, nil"), ""},
		{"direct", changed(t, only, del, "return ctrl.Result{}, client.IgnoreNotFound(r.Delete(ctx, d))"), ""},
		{"both", changed(t, both, del, del+"\n\t\treturn ctrl.Result{}, nil"), ""},
		{"wrong one", changed(t, only, "isWanted(site, d.Name) { continue }", "!isWanted(site, d.Name) { continue }", del, del+"\n\t\treturn ctrl.Result{}, nil"), "can't"},
		{"none", changed(t, only, del, "return ctrl.Result{}, nil"), "can't"},
		{"not ours", changed(t, strings.Replace(only, "ownedBy(d appsv1.Deployment, site api.Website) bool { return metav1.IsControlledBy(&d, &site) }", `ownedBy(d appsv1.Deployment, site api.Website) bool { return d.Labels["app"] == site.Name }`, 1),
			"!metav1.IsControlledBy(d, &site)", `d.Labels["app"] != site.Name`, del, del+"\n\t\treturn ctrl.Result{}, nil"), "can't prove that onlyWanted holds at the end"},
	})
}
