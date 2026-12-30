package main

import (
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"testing"
	"time"
)

// someReconciler writes a controller that may have mistakes. wakes is for the simulation, which
// doesn't look at SetupWithManager.
func someReconciler(r *rand.Rand) (text, wakes string) {
	// The first one is right, most of the time, and is what most programs have.
	pick := func(xs ...string) string {
		if r.IntN(100) < 90 {
			return xs[0]
		}
		return xs[r.IntN(len(xs))]
	}
	any := func(xs ...string) string { return xs[r.IntN(len(xs))] }
	match := any("upToDate", "upToDate", "upToDate", "reported", "gone")
	steps := match == "upToDate" && r.IntN(3) == 0
	amount := func(have string) string {
		if steps {
			return pick("wanted(site)", "size("+have+") + 1", "size("+have+")", "max(size("+have+"), wanted(site))")
		}
		return pick("wanted(site)", "wanted(site) + 1", "size("+have+")", "int32(1)", "max(size("+have+"), wanted(site))")
	}
	owner := func(child string) string {
		return pick("if err := ctrl.SetControllerReference(&site, "+child+", r.Scheme); err != nil { return ctrl.Result{}, err }\n", "", "if err := controllerutil.SetOwnerReference(&site, "+child+", r.Scheme); err != nil { return ctrl.Result{}, err }\n")
	}
	ends := func(call string) string {
		again := "ctrl.Result{}"
		if steps {
			again = pick("ctrl.Result{RequeueAfter: time.Second}", "ctrl.Result{}")
		}
		return pick(
			"if err := "+call+"; err != nil { return ctrl.Result{}, err }\n",
			"_ = "+call+"\n",
			"if err := "+call+"; err != nil && !apierrors.IsConflict(err) { return ctrl.Result{}, err }\n",
			"if err := "+call+"; client.IgnoreAlreadyExists(err) != nil { return ctrl.Result{}, err }\n",
			"if err := "+call+"; client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n",
			"if err := "+call+"; err != nil { return ctrl.Result{RequeueAfter: time.Minute}, nil }\n",
		) + "return " + again + ", nil\n"
	}
	goesOn := func(s string) string { return strings.TrimSuffix(s, s[strings.LastIndex(s, "return "):]) }
	body := pick("", "if site.DeletionTimestamp != nil { return ctrl.Result{}, nil }\n", "if site.Spec.Paused { return ctrl.Result{}, nil }\n")
	fresh := "want := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name, Namespace: site.Namespace}}\n"
	last := ""
	if match == "reported" || r.IntN(8) == 0 {
		last = "before := site.DeepCopy()\n_ = before\nif site.Status.ReadyReplicas != LEFT.Status.ReadyReplicas {\nsite.Status.ReadyReplicas = " + pick("LEFT.Status.ReadyReplicas", "size(*LEFT)") + "\n" + ends(pick(any("r.Status().Update(ctx, &site)", "r.Status().Patch(ctx, &site, client.MergeFrom(before))"), "r.Update(ctx, &site)")) + "}\n"
	}
	last += pick("", "return ctrl.Result{RequeueAfter: time.Minute}, nil\n",
		"site.Labels = map[string]string{\"a\": \"b\"}\nif err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }\n",
		"site.Spec.Paused = false\nif err := r.Update(ctx, &site); err != nil { return ctrl.Result{}, err }\n",
		"if err := r.Delete(ctx, desired(&site)); err != nil { return ctrl.Result{}, err }\n",
		"n := wanted(site)\nLEFT.Spec.Replicas = &n\nif err := r.Update(ctx, LEFT); err != nil { return ctrl.Result{}, err }\n",
		"LEFT.ResourceVersion = \"\"\nif err := r.Update(ctx, LEFT); err != nil { return ctrl.Result{}, err }\n")
	left := "have"
	style := r.IntN(4)
	if match != "gone" && r.IntN(6) == 0 {
		style = 5
	}
	if match == "gone" && r.IntN(5) > 0 {
		style = 4
	}
	switch style {
	case 0, 1: // get, then create or update
		create := goesOn(ends("r.Create(ctx, want)"))
		if last == "" || r.IntN(2) == 0 {
			create = ends("r.Create(ctx, want)")
		} else {
			create += "have = want\n"
		}
		enough := pick("size(*have) == wanted(site) && metav1.IsControlledBy(have, &site)", "size(*have) == wanted(site)", "size(*have) >= wanted(site) && metav1.IsControlledBy(have, &site)", "metav1.IsControlledBy(have, &site)", "have.Labels != nil")
		save := pick("r.Update(ctx, have)", "r.Update(ctx, have)", "r.Patch(ctx, have, client.MergeFrom(was))")
		if r.IntN(4) == 0 {
			save = "r.Patch(ctx, have, client.MergeFrom(was))"
		}
		body += fresh + "{\nm := " + pick("wanted(site)", "int32(1)", "wanted(site) + 1") + "\nwant.Spec.Replicas = &m\n}\n" + owner("want") +
			"have := &appsv1.Deployment{}\nerr := r.Get(ctx, req.NamespacedName, have)\n" +
			"if " + pick("apierrors.IsNotFound(err)", "err != nil") + " {\n" + create + "} else " +
			pick("if err != nil { return ctrl.Result{}, err } else ", "if err != nil { return ctrl.Result{}, nil } else ", "") +
			"if !(" + enough + ") {\nwas := have.DeepCopy()\n_ = was\n{\nm := " + amount("*have") + "\nhave.Spec.Replicas = &m\n}\n" + owner("have") + pick("", "have.ResourceVersion = \"\"\n") + goesOn(ends(save)) + "}\n"
	case 2: // CreateOrUpdate
		body += strings.ReplaceAll(fresh, "want", "have") + "if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, have, func() error {\n" +
			pick("", "if have.Spec.Replicas != nil { return nil }\n", "if !have.CreationTimestamp.IsZero() && size(*have) > wanted(site) { return nil }\n") +
			"n := " + amount("*have") + "\nhave.Spec.Replicas = &n\n" +
			pick("return ctrl.SetControllerReference(&site, have, r.Scheme)", "return nil", "return controllerutil.SetOwnerReference(&site, have, r.Scheme)") + "\n}); " +
			pick("err != nil { return ctrl.Result{}, err }", "err != nil { return ctrl.Result{}, nil }", "err != nil && !apierrors.IsConflict(err) { return ctrl.Result{}, err }", "client.IgnoreAlreadyExists(err) != nil { return ctrl.Result{}, err }") + "\n"
	case 3: // create, and update if it's there
		body += "want := desired(&site)\n" + owner("want") + "have := want\nif err := r.Create(ctx, want); " + pick("apierrors.IsAlreadyExists(err)", "err != nil") + " {\nhave = &appsv1.Deployment{}\n" +
			"if err := retry.RetryOnConflict(retry.DefaultRetry, func() error {\n" +
			"if err := r.Get(ctx, req.NamespacedName, have); err != nil { return err }\nn := " + amount("*have") + "\nhave.Spec.Replicas = &n\n" +
			pick("if err := ctrl.SetControllerReference(&site, have, r.Scheme); err != nil { return err }\n", "") + "return r.Update(ctx, have)\n}); " +
			pick("err != nil { return ctrl.Result{}, err }", "err != nil { return ctrl.Result{}, nil }") + "\n} " + pick("else if err != nil { return ctrl.Result{}, err }", "") + "\n"
	case 5: // it gets there, but maybe not in one go
		body += strings.ReplaceAll(fresh, "want", "have") + any(
			// The first write is wrong, and the second one is right.
			"if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, have, func() error {\nn := "+any("wanted(site)", "wanted(site)", "int32(0)", "wanted(site) + 1")+"\nhave.Spec.Replicas = &n\nreturn ctrl.SetControllerReference(&site, have, r.Scheme)\n}); err != nil { return ctrl.Result{}, err }\n"+
				"{\nm := wanted(site)\nhave.Spec.Replicas = &m\n}\nif err := r.Update(ctx, have); err != nil { return ctrl.Result{}, err }\n",
			// It starts all over again.
			"if err := r.Delete(ctx, desired(&site)); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n"+
				"{\nm := wanted(site)\nhave.Spec.Replicas = &m\n}\nif err := ctrl.SetControllerReference(&site, have, r.Scheme); err != nil { return ctrl.Result{}, err }\nif err := r.Create(ctx, have); err != nil { return ctrl.Result{}, err }\n",
			// It looks right, but only after a moment.
			"if err := r.Get(ctx, req.NamespacedName, have); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\nif have.UID != \"\" && !metav1.IsControlledBy(have, &site) {\nif err := r.Delete(ctx, have); err != nil { return ctrl.Result{}, err }\nhave = &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name, Namespace: site.Namespace}}\n}\n"+
				"if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, have, func() error {\nn := wanted(site)\nhave.Spec.Replicas = &n\nreturn ctrl.SetControllerReference(&site, have, r.Scheme)\n}); err != nil { return ctrl.Result{}, err }\n",
		)
	case 4: // delete
		last = ""
		body += pick(ends("client.IgnoreNotFound(r.Delete(ctx, desired(&site)))"), "have := &appsv1.Deployment{}\nif err := r.Get(ctx, req.NamespacedName, have); err != nil { return ctrl.Result{}, client.IgnoreNotFound(err) }\n"+pick("", "if !metav1.IsControlledBy(have, &site) { return ctrl.Result{}, nil }\n")+ends("r.Delete(ctx, have)"))
	}
	body += strings.ReplaceAll(last, "LEFT", left)
	if !strings.HasPrefix(body[strings.LastIndex(strings.TrimSuffix(body, "\n"), "\n")+1:], "return ") {
		body += pick("return ctrl.Result{}, nil\n", "return ctrl.Result{}, nil\n", "return ctrl.Result{RequeueAfter: time.Minute}, nil\n")
	}
	text = settlesHead + strings.Replace(settlesFunc, "BODY", body, 1) + settlesSetup
	contract := "settles " + match
	if steps {
		contract += "\n\tdecreases steps"
	}
	text = strings.Replace(text, "settles upToDate", contract, 1)
	switch r.IntN(12) {
	case 0:
		text = strings.Replace(text, ".Owns(&appsv1.Deployment{})", "", 1)
	case 1, 2, 3, 4:
		wakes = "Same name"
		text = strings.Replace(text, ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})", 1)
	default:
		wakes = "Owns"
	}
	return text, wakes
}

const exactly = "proof exactly(site api.Website, c Cluster) bool { return allThere(site, c) && onlyWanted(site, c) }\n"

// inGo is what perHost and pruned say, as Go, to run it.
const inGo = `
func hostKey(site api.Website, host string) types.NamespacedName { return types.NamespacedName{Namespace: site.Namespace, Name: site.Name + "-" + host} }
func served(site api.Website, c Cluster, host string) bool {
	d, ok := c.Deployments[hostKey(site, host)]
	return ok && size(d) == wanted(site)
}
func allThere(site api.Website, c Cluster) bool {
	for _, host := range site.Spec.Hosts {
		if !served(site, c, host) { return false }
	}
	return true
}
func isWanted(site api.Website, name string) bool {
	for _, host := range site.Spec.Hosts {
		if name == site.Name + "-" + host { return true }
	}
	return false
}
func onlyWanted(site api.Website, c Cluster) bool {
	for key, d := range c.Deployments {
		if metav1.IsControlledBy(&d, &site) && key.Namespace == site.Namespace && !isWanted(site, key.Name) { return false }
	}
	return true
}
func exactly(site api.Website, c Cluster) bool { return allThere(site, c) && onlyWanted(site, c) }
`

// asksAll stands for a func that finds the object from its child. The simulation doesn't run it, but
// takes it to be right.
const asksAll = "handler.EnqueueRequestsFromMapFunc(func(ctx context.Context, obj client.Object) []ctrl.Request { return nil })"

// someLoops writes a controller with a Deployment for each host. It may have mistakes too.
func someLoops(r *rand.Rand) (text, wakes string) {
	pick := func(xs ...string) string {
		if r.IntN(100) < 90 {
			return xs[0]
		}
		return xs[r.IntN(len(xs))]
	}
	any := func(xs ...string) string { return xs[r.IntN(len(xs))] }
	match := any("allThere", "exactly", "exactly", "onlyWanted")
	collect := r.IntN(3) == 0
	fails := func(err string) string { // what to do with an error in a loop
		if collect {
			return "if " + err + " != nil { " + pick("errs = append(errs, err)", "errs = append(errs, err)\ncontinue", "errs = nil", "errs = append(errs, err)\nbreak", "_ = err") + " }\n"
		}
		return "if " + err + " != nil { " + pick("return ctrl.Result{}, err", "return ctrl.Result{}, nil", "continue", "break", "return ctrl.Result{RequeueAfter: time.Minute}, nil") + " }\n"
	}
	owner := func(child string) string {
		return pick("if err := ctrl.SetControllerReference(&site, "+child+", r.Scheme); err != nil { return ctrl.Result{}, err }\n", "")
	}
	loop := pick("for _, host := range site.Spec.Hosts {\n", "for i := 1; i < len(site.Spec.Hosts); i++ {\nhost := site.Spec.Hosts[i]\n", "for i, host := range site.Spec.Hosts {\nif i == 2 { "+any("break", "continue")+" }\n")
	name := pick(`site.Name + "-" + host`, `site.Name + "-" + host + "x"`, `fmt.Sprintf("%s-%s", site.Name, host)`, `site.Name + "-a"`)
	amount := "m := " + pick("wanted(site)", "wanted(site) + 1", "int32(len(host))") + "\n"
	if strings.HasSuffix(name, `"-a"`) {
		amount = "m := int32(len(host))\n" // Go wants every variable used
	}
	meta := "metav1.ObjectMeta{Name: " + name + ", Namespace: site.Namespace, Labels: map[string]string{\"app\": site.Name}}"
	create := loop
	switch r.IntN(3) {
	case 0:
		create += "have := &appsv1.Deployment{ObjectMeta: " + meta + "}\n_, err := controllerutil.CreateOrUpdate(ctx, r.Client, have, func() error {\n" + amount + "have.Spec.Replicas = &m\n" +
			pick("return ctrl.SetControllerReference(&site, have, r.Scheme)", "return nil") + "\n})\n" + fails("err")
	case 1:
		create += amount + "want := &appsv1.Deployment{ObjectMeta: " + meta + ", Spec: appsv1.DeploymentSpec{Replicas: &m}}\n" + owner("want") +
			"have := &appsv1.Deployment{}\nerr := r.Get(ctx, client.ObjectKeyFromObject(want), have)\nif apierrors.IsNotFound(err) {\nerr = r.Create(ctx, want)\n" + fails("err") + pick("continue\n", "break\n") + "}\n" + fails("err") +
			"if err == nil && !(" + pick("size(*have) == wanted(site) && metav1.IsControlledBy(have, &site)", "size(*have) == wanted(site)", "metav1.IsControlledBy(have, &site)") + ") {\nhave.Spec.Replicas = &m\n" + owner("have") + "err := r.Update(ctx, have)\n" + fails("err") + "}\n"
	case 2:
		create += amount + "want := &appsv1.Deployment{TypeMeta: metav1.TypeMeta{APIVersion: \"apps/v1\", Kind: \"Deployment\"}, ObjectMeta: " + meta + ", Spec: appsv1.DeploymentSpec{Replicas: &m}}\n" + owner("want") +
			"err := r.Patch(ctx, want, client.Apply, client.FieldOwner(\"website\")" + pick(", client.ForceOwnership", "") + ")\n" + fails("err")
	}
	create += "}\n"
	unwanted := pick("!metav1.IsControlledBy(d, &site) || isWanted(site, d.Name)", "isWanted(site, d.Name)", "!metav1.IsControlledBy(d, &site)", "!metav1.IsControlledBy(d, &site) || !isWanted(site, d.Name)")
	prune := "var all appsv1.DeploymentList\nif err := r.List(ctx, &all" + pick(", client.InNamespace(site.Namespace)", "", `, client.InNamespace(site.Namespace), client.MatchingLabels{"app": site.Name}`, `, client.InNamespace("other")`) + "); err != nil { return ctrl.Result{}, err }\n" +
		any("for i := range all.Items {\nd := &all.Items[i]\n", "for _, x := range all.Items {\nd := &x\n") + "if " + unwanted + " { " + pick("continue", "break") + " }\n" +
		any("err := client.IgnoreNotFound(r.Delete(ctx, d))\n", "err := r.Delete(ctx, d)\n") + fails(any("client.IgnoreNotFound(err)", "err")) + pick("", "break\n") + "}\n"
	body := ""
	if collect {
		body = "var errs []error\n"
	}
	switch match {
	case "allThere":
		body += create
	case "onlyWanted":
		body += pick(prune, create+prune, create)
	default:
		body += pick(any(create+prune, prune+create), create, prune)
	}
	if collect {
		body += pick("return ctrl.Result{}, errors.Join(errs...)\n", "if len(errs) > 0 { return ctrl.Result{RequeueAfter: time.Second}, nil }\nreturn ctrl.Result{}, nil\n", "_ = errs\nreturn ctrl.Result{}, nil\n")
	} else {
		body += "return ctrl.Result{}, nil\n"
	}
	wakes = pick("Owns", "Watches", "Same name")
	setup := settlesSetup
	if wakes == "Watches" {
		setup = strings.Replace(setup, ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, "+asksAll+")", 1)
	} else if wakes == "Same name" {
		setup = strings.Replace(setup, ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})", 1)
	}
	head := strings.Replace(settlesHead, "\t\"fmt\"\n", "\t\"errors\"\n\t\"fmt\"\n", 1)
	return head + perHost + pruned + exactly + "pure var noErrors = errors.New(\"\")\n" + strings.Replace(strings.Replace(settlesFunc, "BODY", body, 1), "upToDate", match, 1) + setup, wakes
}

// cleansInGo is what cleansUpAll and allInInfra say, as Go.
const cleansInGo = `
const finalizer = "web.example.com/cleanup"
func labelled(site api.Website, d appsv1.Deployment) bool { return d.Labels["web.example.com/owner"] == site.Namespace + "." + site.Name }
func noneLeft(site api.Website, c Cluster) bool {
	for key, d := range c.Deployments {
		if labelled(site, d) && key.Namespace == "infra" && d.DeletionTimestamp == nil { return false }
	}
	return true
}
func reallyNoneLeft(site api.Website, c Cluster) bool {
	for key, d := range c.Deployments {
		if labelled(site, d) && key.Namespace == "infra" { return false }
	}
	return true
}
func allThere(site api.Website, c Cluster) bool {
	for _, host := range site.Spec.Hosts {
		d, ok := c.Deployments[types.NamespacedName{Namespace: "infra", Name: site.Namespace + "-" + site.Name + "-" + host}]
		if !ok || size(d) != wanted(site) { return false }
	}
	return true
}
`

// someFinalizer writes a controller that has to clean up, with one Deployment or one for each host.
func someFinalizer(r *rand.Rand) (text string, hosts bool) {
	pick := func(xs ...string) string {
		if r.IntN(100) < 92 {
			return xs[0]
		}
		return xs[r.IntN(len(xs))]
	}
	any := func(xs ...string) string { return xs[r.IntN(len(xs))] }
	hosts = r.IntN(2) == 0
	match, clean, reallyClean := "running", "goes", "away"
	if hosts {
		match, clean, reallyClean = "allThere", "noneLeft", "reallyNoneLeft"
	}
	waits := r.IntN(2) == 0
	if waits {
		clean = pick(reallyClean, clean)
	} else {
		clean = pick(clean, clean, reallyClean)
	}
	fail := func(err string) string {
		return "if " + err + " != nil { " + pick("return ctrl.Result{}, err", "return ctrl.Result{}, nil", "return ctrl.Result{RequeueAfter: time.Second}, nil") + " }\n"
	}
	reader := any("r.APIReader", "r.APIReader", "r.APIReader", "r")
	again := pick("return ctrl.Result{RequeueAfter: time.Second}, nil\n", "return ctrl.Result{}, nil\n", "return ctrl.Result{Requeue: true}, nil\n")
	// on puts the finalizer on, and off takes it off.
	write := func(site, change string) string {
		return any(change+"if err := r.Update(ctx, "+site+"); err != nil { return ctrl.Result{}, err }\n",
			change+"if err := r.Update(ctx, "+site+"); err != nil { return ctrl.Result{}, err }\n",
			"was := site.DeepCopy()\n"+change+"if err := r.Patch(ctx, "+site+", client.MergeFrom(was)); err != nil { return ctrl.Result{}, err }\n")
	}
	on := "if !controllerutil.ContainsFinalizer(&site, finalizer) {\n" + write("&site", "controllerutil.AddFinalizer(&site, finalizer)\n") + pick("", "return ctrl.Result{}, nil\n") + "}\n"
	if r.IntN(12) == 0 { // the error is lost
		on = "if controllerutil.AddFinalizer(&site, finalizer) {\n_ = r.Update(ctx, &site)\n}\n"
	}
	off := write("&site", "controllerutil.RemoveFinalizer(&site, finalizer)\n")
	if r.IntN(5) == 0 {
		off = "if err := retry.RetryOnConflict(retry.DefaultRetry, func() error {\nif err := r.Get(ctx, req.NamespacedName, &site); err != nil { return client.IgnoreNotFound(err) }\ncontrollerutil.RemoveFinalizer(&site, finalizer)\nreturn r.Update(ctx, &site)\n}); err != nil { return ctrl.Result{}, err }\n"
	}
	if r.IntN(12) == 0 {
		off = "controllerutil.RemoveFinalizer(&site, finalizer)\n_ = r.Update(ctx, &site)\n"
	}
	create, remove := "", ""
	if hosts {
		create = "for _, host := range site.Spec.Hosts {\nd := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Namespace + \"-\" + site.Name + \"-\" + host, Namespace: \"infra\"}}\n" +
			"_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {\nn := wanted(site)\nd.Spec.Replicas = &n\n" + pick("d.Labels = owner\n", "") + "return nil\n})\n" + fail("err") + "}\n"
		list := "var left appsv1.DeploymentList\nif err := " + reader + ".List(ctx, &left, " + pick("client.InNamespace(\"infra\"), owner", "client.InNamespace(\"infra\")", "owner") + "); err != nil { return ctrl.Result{}, err }\n"
		one := pick(fail("client.IgnoreNotFound(err)"), fail("err"), "_ = err\n")
		loop := any("for i := range left.Items {\nerr := r.Delete(ctx, &left.Items[i])\n"+one+pick("", "", "break\n")+"}\n",
			"for i := range left.Items {\n"+pick("if left.Items[i].DeletionTimestamp != nil { continue }\n", "if i > 0 { continue }\n")+"err := r.Delete(ctx, &left.Items[i])\n"+one+"}\n")
		all := "if err := r.DeleteAllOf(ctx, &appsv1.Deployment{}, client.InNamespace(\"infra\"), owner); err != nil { return ctrl.Result{}, err }\n"
		switch {
		case waits && r.IntN(3) == 0:
			remove = all + list + "if len(left.Items) > 0 { " + again + " }\n"
		case waits && r.IntN(3) == 0:
			remove = list + "if len(left.Items) > 0 {\nif err := r.Delete(ctx, &left.Items[0]); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n" + again + "}\n"
		case waits:
			remove = list + "if len(left.Items) > 0 {\n" + loop + again + "}\n"
		default:
			remove = any(all, list+loop)
		}
	} else {
		create = "d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: childOf(site).Name, Namespace: \"infra\"}}\n" +
			"if _, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {\nn := wanted(site)\nd.Spec.Replicas = &n\nreturn nil\n}); err != nil { return ctrl.Result{}, err }\n"
		one := "err := r.Delete(ctx, child)\n" + pick(fail("client.IgnoreNotFound(err)"), fail("err"), "_ = err\n")
		remove = "child := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: childOf(site).Name, Namespace: \"infra\"}}\n"
		get := "if err := " + reader + ".Get(ctx, childOf(site), child); err == nil {\n"
		notFound := "} else if !apierrors.IsNotFound(err) { return ctrl.Result{}, err }\n"
		switch {
		case waits && r.IntN(3) == 0:
			remove += "{\n" + one + "}\n" + get + again + notFound
		case waits:
			if r.IntN(2) == 0 {
				one = "if child.DeletionTimestamp == nil {\n" + one + "}\n"
			}
			remove += get + one + again + notFound
		case r.IntN(3) == 0:
			remove += get + one + notFound
		default:
			remove += "{\n" + one + "}\n"
		}
	}
	down := pick(remove+off, off+remove, remove, off)
	body := ""
	if hosts {
		body = "owner := client.MatchingLabels{\"web.example.com/owner\": site.Namespace + \".\" + site.Name}\n_ = owner\n"
	}
	if r.IntN(8) == 0 {
		body += "if site.Status.Phase != \"seen\" {\nsite.Status.Phase = \"seen\"\nif err := r.Status().Update(ctx, &site); err != nil { return ctrl.Result{}, err }\n}\n"
	}
	body += "if " + any("!site.DeletionTimestamp.IsZero()", "site.DeletionTimestamp != nil", "site.GetDeletionTimestamp() != nil") + " {\n" + pick("if !controllerutil.ContainsFinalizer(&site, finalizer) { return ctrl.Result{}, nil }\n", "") + down + "return ctrl.Result{}, nil\n}\n"
	body += pick(on+create, create+on, create) + "return ctrl.Result{}, nil\n"
	text = settlesHead + finalizesHead
	if hosts {
		text = settlesHead + cleansUpAll + allInInfra
	}
	text += strings.Replace(strings.Replace(settlesFunc, "BODY", body, 1), "settles upToDate", "settles "+match+"\n\tfinalizes "+clean, 1) + finalizesSetup
	text = strings.NewReplacer("Scheme *runtime.Scheme }", "Scheme *runtime.Scheme; APIReader client.Reader }", "Scheme != nil\n", "Scheme != nil && APIReader != nil\n",
		"checked func main() {}", "checked func setup(mgr ctrl.Manager) error requires mgr != nil { return (&Reconciler{Client: mgr.GetClient(), Scheme: mgr.GetScheme(), APIReader: mgr.GetAPIReader()}).SetupWithManager(mgr) }\nchecked func main() {}").Replace(text)
	return text, hosts
}

var forProofs = regexp.MustCompile(`(?m)(\s+(requires|ensures|settles|decreases|finalizes) [^{\n]*)+(\n\{| \{|$)`)

// TestSettlesRandom writes controllers and runs them in a cluster where requests fail, caches are
// late, controllers stop at any point and others change things, until some time (controllers/simulate).
// What gocube accepts has to get there and stay there.
func TestSettlesRandom(t *testing.T) {
	needsKubernetes(t)
	programs, seed := 40, uint64(1)
	fmt.Sscan(os.Getenv("PROGRAMS"), &programs)
	fmt.Sscan(os.Getenv("SEED"), &seed)
	gocube, start := buildGocube(t), time.Now()
	dir, err := os.MkdirTemp("controllers", "random-")
	if err != nil {
		t.Fatal(err)
	}
	if os.Getenv("KEEP") == "" {
		defer os.RemoveAll(dir)
	}
	accepted, wrong := make([]bool, programs), make([]string, programs)
	texts := make([]string, programs)
	uses, list := "", ""
	var wg sync.WaitGroup
	limit := make(chan struct{}, 4)
	for i := range programs {
		r := rand.New(rand.NewPCG(seed, uint64(i)))
		loops := os.Getenv("LOOPS") != "" || i%2 == 1
		text, wakes := "", ""
		if finalizes := os.Getenv("FINALIZERS") != "" || i%3 == 2 && os.Getenv("LOOPS") == ""; finalizes {
			text, loops = someFinalizer(r)
			wakes = "Watches"
		} else if loops {
			text, wakes = someLoops(r)
		} else {
			text, wakes = someReconciler(r)
		}
		if only := os.Getenv("ONLY"); only != "" { // just write that one down
			if only == fmt.Sprint(i) {
				if err := os.WriteFile("controllers/only.tmp.cube", []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			continue
		}
		texts[i] = text
		name := fmt.Sprintf("p%d", i)
		// Each one goes in a package of its own, with what is only for gocube taken out.
		erased := forProofs.ReplaceAllStringFunc(strings.NewReplacer(perHost+pruned+exactly, inGo, cleansUpAll+allInInfra, cleansInGo).Replace(text), func(s string) string {
			if strings.HasSuffix(s, "{") {
				return " {"
			}
			return ""
		})
		erased = strings.NewReplacer("\npure ", "\n", "\nchecked ", "\n", "package main", "package "+name, "//go:build ignore\n", "").Replace(erased)
		match := regexp.MustCompile(`settles (\w+)`).FindStringSubmatch(text)[1]
		fields, clean := "c, s", "nil, \"\""
		if to := regexp.MustCompile(`finalizes (\w+)`).FindStringSubmatch(text); to != nil {
			fields, clean = "c, s, simulate.Live(c)", name+".Clean, "+name+".Finalizer"
			erased = strings.Replace(erased, "import (\n", "import (\n\t\"github.com/swist/gocube/controllers/simulate\"\n", 1) +
				"\nconst Finalizer = finalizer\nfunc Clean(site api.Website, ds map[types.NamespacedName]appsv1.Deployment) bool { return " + to[1] + "(site, Cluster{ds}) }\n"
		}
		erased += "\nfunc New(c client.Client, s *runtime.Scheme) func(context.Context, ctrl.Request) (ctrl.Result, error) { return (&Reconciler{" + fields + "}).Reconcile }\n" +
			"func Matches(site api.Website, ds map[types.NamespacedName]appsv1.Deployment) bool { return " + match + "(site, Cluster{ds}) }\n"
		if err := os.MkdirAll(filepath.Join(dir, name), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name, "p.go"), []byte(erased), 0o644); err != nil {
			t.Fatal(err)
		}
		file := filepath.Join("controllers", filepath.Base(dir)+"-"+name+".tmp.cube")
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t%q\n", "github.com/swist/gocube/controllers/"+filepath.Base(dir)+"/"+name)
		list += fmt.Sprintf("\t{%s.New, %s.Matches, %q, %v, %s},\n", name, name, wakes, loops, clean)
		wg.Go(func() {
			defer os.Remove(file)
			limit <- struct{}{}
			defer func() { <-limit }()
			out, err := exec.Command(gocube, "check", file).CombinedOutput()
			accepted[i], wrong[i] = err == nil, string(out)
		})
	}
	if os.Getenv("ONLY") != "" {
		return
	}
	wg.Wait()
	t.Logf("checked after %v", time.Since(start).Round(time.Second))
	main := "package main\n\nimport (\n\t\"fmt\"\n\t\"runtime\"\n\t\"sync\"\n\t\"strings\"\n\t\"github.com/swist/gocube/controllers/simulate\"\n" + uses + ")\n\nvar programs = []simulate.Program{\n" + list + `}

func main() {
	var wg sync.WaitGroup
	limit := make(chan struct{}, runtime.NumCPU())
	for i, p := range programs {
		wg.Go(func() {
			limit <- struct{}{}
			defer func() { <-limit }()
			var err error
			for seed := uint64(0); seed < 2000 && err == nil; seed++ {
				err = simulate.Try(p, seed)
			}
			if err != nil {
				fmt.Printf("%d %q\n", i, strings.TrimSpace(err.Error()))
			}
		})
	}
	wg.Wait()
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(main), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "./"+filepath.Base(dir))
	cmd.Dir = "controllers"
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%.4000s", err, out)
	}
	failed := map[int]string{}
	for line := range strings.Lines(string(out)) {
		var i int
		var why string
		if _, err := fmt.Sscanf(line, "%d %q", &i, &why); err != nil {
			t.Fatalf("%v: %s", err, line)
		}
		failed[i] = why
	}
	good, caught := 0, 0
	for i := range programs {
		_, bad := failed[i]
		body := texts[i][strings.Index(texts[i], "checked func (r *Reconciler) Reconcile"):]
		switch {
		case accepted[i] && bad:
			t.Errorf("program %d was accepted, but %s\n%s", i, failed[i], body)
		case accepted[i]:
			good++
		case bad:
			caught++
		default:
			if os.Getenv("SHOW") != "" {
				t.Logf("program %d was refused, but it works here:\n%s\n%.1500s", i, body, wrong[i])
			}
		}
	}
	t.Logf("%d accepted, %d refused that go wrong, %d refused that didn't go wrong here", good, caught, programs-good-caught)
}
