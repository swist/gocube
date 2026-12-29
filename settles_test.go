package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

const settlesHead = `//go:build ignore

package main

import (
	"context"
	"fmt"
	"sync"
	"time"

	"github.com/swist/gocube/controllers/api"
	appsv1 "k8s.io/api/apps/v1"
	corev1 "k8s.io/api/core/v1"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/client-go/util/retry"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/client"
	"sigs.k8s.io/controller-runtime/pkg/controller/controllerutil"
	"sigs.k8s.io/controller-runtime/pkg/handler"
)

pure type all struct { mu sync.Mutex; a time.Duration; b corev1.Pod; c appsv1.Deployment; d api.Website; e handler.EnqueueRequestForObject }
checked func uses(err error) error { _ = apierrors.IsNotFound(err); _ = controllerutil.OperationResultNone; return fmt.Errorf("x: %w", retry.RetryOnConflict(retry.DefaultRetry, func() error { return nil })) }
pure type Reconciler struct { client.Client; Scheme *runtime.Scheme } requires Client != nil && Scheme != nil
pure type Cluster struct { Deployments map[types.NamespacedName]appsv1.Deployment }
pure func nameOf(site api.Website) types.NamespacedName { return types.NamespacedName{Namespace: site.Namespace, Name: site.Name} }
pure func wanted(site api.Website) int32 {
	if site.Spec.Replicas == nil { return 1 }
	return *site.Spec.Replicas
}
pure func size(d appsv1.Deployment) int32 {
	if d.Spec.Replicas == nil { return 1 }
	return *d.Spec.Replicas
}
pure func upToDate(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[nameOf(site)]
	return ok && size(d) == wanted(site)
}
pure func gone(site api.Website, c Cluster) bool {
	_, ok := c.Deployments[nameOf(site)]
	return !ok
}
pure func reported(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[nameOf(site)]
	return ok && size(d) == wanted(site) && site.Status.ReadyReplicas == d.Status.ReadyReplicas
}
pure func steps(site api.Website, c Cluster) int {
	d, ok := c.Deployments[nameOf(site)]
	if !ok { return 2 }
	if size(d) != wanted(site) { return 1 }
	return 0
}
checked func desired(site *api.Website) *appsv1.Deployment requires reads(site) ensures owns(result) {
	n := wanted(*site)
	return &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name, Namespace: site.Namespace}, Spec: appsv1.DeploymentSpec{Replicas: &n}}
}
`

const settlesSetup = `
checked func (r *Reconciler) SetupWithManager(mgr ctrl.Manager) error requires frozen(r) && mgr != nil {
	return ctrl.NewControllerManagedBy(mgr).For(&api.Website{}).Owns(&appsv1.Deployment{}).Complete(r)
}
checked func main() {}
`

const settlesFunc = `
checked func (r *Reconciler) Reconcile(ctx context.Context, req ctrl.Request) (ctrl.Result, error)
	requires reads(r)
	settles upToDate
{
	var site api.Website
	if err := r.Get(ctx, req.NamespacedName, &site); err != nil { return ctrl.Result{}, client.IgnoreNotFound(err) }
	BODY
}
`

// getThenWrite is a reconciler that finds out by itself what to do.
const getThenWrite = `
	want := desired(&site)
	if err := ctrl.SetControllerReference(&site, want, r.Scheme); err != nil { return ctrl.Result{}, err }
	var have appsv1.Deployment
	err := r.Get(ctx, req.NamespacedName, &have)
	if apierrors.IsNotFound(err) { return ctrl.Result{}, r.Create(ctx, want) }
	if err != nil { return ctrl.Result{}, err }
	if size(have) == wanted(site) && metav1.IsControlledBy(&have, &site) { return ctrl.Result{}, nil }
	have.Spec.Replicas = want.Spec.Replicas
	if err := ctrl.SetControllerReference(&site, &have, r.Scheme); err != nil { return ctrl.Result{}, err }
	return ctrl.Result{}, r.Update(ctx, &have)`

const createOrUpdate = `
	d := &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Name: site.Name, Namespace: site.Namespace}}
	_, err := controllerutil.CreateOrUpdate(ctx, r.Client, d, func() error {
		n := wanted(site)
		d.Spec.Replicas = &n
		return ctrl.SetControllerReference(&site, d, r.Scheme)
	})
	return ctrl.Result{}, err`

// change makes one change to a program, given as pairs of what is there and what comes instead.
func changed(t *testing.T, text string, pairs ...string) string {
	for i := 0; i < len(pairs); i += 2 {
		if !strings.Contains(text, pairs[i]) {
			t.Fatalf("not there: %s", pairs[i])
		}
		text = strings.Replace(text, pairs[i], pairs[i+1], 1)
	}
	return text
}

// TestSettles has reconcilers that get there, and some that don't. An empty want is for the first.
func TestSettles(t *testing.T) {
	needsKubernetes(t)
	whole := func(body string) string {
		return settlesHead + strings.Replace(settlesFunc, "BODY", body, 1) + settlesSetup
	}
	manual, util := whole(getThenWrite), whole(createOrUpdate)
	runSettles(t, []settlesCase{
		{"manual", manual, ""},
		{"util", util, ""},
		{"retry", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", `return ctrl.Result{}, retry.RetryOnConflict(retry.DefaultRetry, func() error {
			var d appsv1.Deployment
			if err := r.Get(ctx, req.NamespacedName, &d); err != nil { return err }
			n := wanted(site)
			d.Spec.Replicas = &n
			if err := ctrl.SetControllerReference(&site, &d, r.Scheme); err != nil { return err }
			return r.Update(ctx, &d)
		})`), ""},
		{"only creates", changed(t, manual, "if size(have) == wanted(site) && metav1.IsControlledBy(&have, &site) {", "if true {"), "can't prove that upToDate holds at the end"},
		{"compares wrongly", changed(t, manual, "size(have) == wanted(site)", "size(have) >= wanted(site)"), "can't prove that upToDate holds at the end"},
		{"one more each time", changed(t, util, "n := wanted(site)", "n := size(*d) + 1"), "can't prove that upToDate holds at the end"},
		{"off by one", changed(t, util, "n := wanted(site)", "n := wanted(site) + 1"), "can't prove that upToDate holds at the end"},
		{"no Owns", changed(t, util, ".Owns(&appsv1.Deployment{})", ""), "nothing calls Reconcile again when that changes"},
		{"no For", changed(t, util, ".For(&api.Website{})", ""), "nothing calls this Reconcile when a api.Website changes"},
		{"no owner", changed(t, util, "return ctrl.SetControllerReference(&site, d, r.Scheme)", "return nil"), "Owns(&appsv1.Deployment{}) only looks at"},
		{"owner only when created", changed(t, manual, " && metav1.IsControlledBy(&have, &site)", ""), "Owns(&appsv1.Deployment{}) only looks at"},
		{"swallows an error", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", "_ = r.Update(ctx, &have)\n\treturn ctrl.Result{}, nil"), "if this fails, nothing may call Reconcile again"},
		{"comes back after an error", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", "_ = r.Update(ctx, &have)\n\treturn ctrl.Result{RequeueAfter: time.Minute}, nil"), ""},
		{"ignores a conflict", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", "if err := r.Update(ctx, &have); err != nil && !apierrors.IsConflict(err) { return ctrl.Result{}, err }\n\treturn ctrl.Result{}, nil"), "Owns only wakes this controller for objects that have the owner"},
		{"ignores a conflict but watches", changed(t, manual, ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})", "return ctrl.Result{}, r.Update(ctx, &have)", "if err := r.Update(ctx, &have); err != nil && !apierrors.IsConflict(err) { return ctrl.Result{}, err }\n\treturn ctrl.Result{}, nil"), ""},
		{"changes what is asked for", changed(t, util, "return ctrl.Result{}, err", "if err != nil { return ctrl.Result{}, err }\n\tn := wanted(site)\n\tsite.Spec.Replicas = &n\n\treturn ctrl.Result{}, r.Update(ctx, &site)"), "this may change the Spec"},
		{"labels itself", changed(t, util, "return ctrl.Result{}, err", "if err != nil { return ctrl.Result{}, err }\n\tif site.Labels != nil { return ctrl.Result{}, nil }\n\tsite.Labels = map[string]string{\"seen\": \"yes\"}\n\treturn ctrl.Result{}, r.Update(ctx, &site)"), ""},
		{"writes twice", changed(t, util, "return ctrl.Result{}, err", "if err != nil { return ctrl.Result{}, err }\n\tz := int32(0)\n\td.Spec.Replicas = &z\n\tif err := r.Update(ctx, d); err != nil { return ctrl.Result{}, err }\n\td.Spec.Replicas = site.Spec.Replicas\n\treturn ctrl.Result{}, r.Update(ctx, d)"), "still matches after updating this appsv1.Deployment"},
		{"deletes and creates", whole("want := desired(&site)\n\tif err := ctrl.SetControllerReference(&site, want, r.Scheme); err != nil { return ctrl.Result{}, err }\n\tif err := r.Delete(ctx, desired(&site)); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n\treturn ctrl.Result{}, r.Create(ctx, want)"), "still matches after deleting this appsv1.Deployment"},
		{"paused", changed(t, util, "\td := &", "\tif site.Spec.Paused { return ctrl.Result{}, nil }\n\td := &"), "can't prove that upToDate holds at the end"},
		{"generated name", changed(t, manual, "return ctrl.Result{}, r.Create(ctx, want)", "want.GenerateName, want.Name = \"web-\", \"\"\n\t\treturn ctrl.Result{}, r.Create(ctx, want)"), "gets a name from the server"},
		{"without a version", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", "have.ResourceVersion = \"\"\n\treturn ctrl.Result{}, r.Update(ctx, &have)"), ""},
		{"gone", changed(t, whole("if err := r.Delete(ctx, desired(&site)); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n\treturn ctrl.Result{}, nil"), "settles upToDate", "settles gone"), "somebody else makes this appsv1.Deployment"},
		{"gone, watched", changed(t, whole("if err := r.Delete(ctx, desired(&site)); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }\n\treturn ctrl.Result{}, nil"), "settles upToDate", "settles gone", ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})"), ""},
		{"gone, but creates", changed(t, util, "settles upToDate", "settles gone"), "holds at the end"},
		{"reports", changed(t, util, "settles upToDate", "settles reported", "return ctrl.Result{}, err", `if err != nil { return ctrl.Result{}, err }
	if site.Status.ReadyReplicas == d.Status.ReadyReplicas { return ctrl.Result{}, nil }
	site.Status.ReadyReplicas = d.Status.ReadyReplicas
	return ctrl.Result{}, r.Status().Update(ctx, &site)`), ""},
		{"reports, but also deletes", changed(t, util, "\td := &", "\tif site.Spec.Paused { _ = r.Delete(ctx, desired(&site)) }\n\td := &", "settles upToDate", "settles reported", "return ctrl.Result{}, err", `if err != nil { return ctrl.Result{}, err }
	if site.Status.ReadyReplicas == d.Status.ReadyReplicas { return ctrl.Result{}, nil }
	site.Status.ReadyReplicas = d.Status.ReadyReplicas
	return ctrl.Result{}, r.Status().Update(ctx, &site)`), "can't prove"},
		{"one step at a time", changed(t, manual, "settles upToDate", "settles upToDate decreases steps", "want := desired(&site)", "want := desired(&site)\n\tzero := int32(0)\n\twant.Spec.Replicas = &zero",
			"have.Spec.Replicas = want.Spec.Replicas", "n := wanted(site)\n\thave.Spec.Replicas = &n"), ""},
		{"steps that go back", changed(t, manual, "settles upToDate", "settles upToDate decreases steps", "return ctrl.Result{}, r.Create(ctx, want)", "return ctrl.Result{}, nil"), "nothing calls Reconcile again: this run may have written nothing"},
		{"asks for another run", changed(t, manual, "settles upToDate", "settles upToDate decreases steps", "return ctrl.Result{}, r.Create(ctx, want)", "return ctrl.Result{RequeueAfter: time.Second}, nil"), "steps is smaller than before"},
		{"helper", changed(t, manual, "\nchecked func (r *Reconciler) Reconcile", `
checked func (r *Reconciler) save(ctx context.Context, site *api.Website, d *appsv1.Deployment) error
	requires reads(r) && reads(site)
	preserves owns(d)
{
	d.Spec.Replicas = desired(site).Spec.Replicas
	if err := ctrl.SetControllerReference(site, d, r.Scheme); err != nil { return err }
	return r.Update(ctx, d)
}
checked func (r *Reconciler) Reconcile`, "return ctrl.Result{}, r.Update(ctx, &have)", "return ctrl.Result{}, r.save(ctx, &site, &have)"), ""},
		{"in a goroutine", changed(t, util, "return ctrl.Result{}, err", "var wg sync.WaitGroup\n\twg.Go(func() { _ = r.Delete(ctx, desired(&site)) })\n\twg.Wait()\n\treturn ctrl.Result{}, err"), "with settles, only Reconcile itself"},
		{"waits until it's gone", changed(t, whole(getThenWrite), "if err != nil { return ctrl.Result{}, err }", "if err != nil { return ctrl.Result{}, err }\n\tif have.DeletionTimestamp != nil { return ctrl.Result{}, nil }"), "can't prove that upToDate holds at the end"},
		{"waits until it's gone, Watches", changed(t, whole(getThenWrite), "if err != nil { return ctrl.Result{}, err }", "if err != nil { return ctrl.Result{}, err }\n\tif have.DeletionTimestamp != nil { return ctrl.Result{}, nil }", "Owns(&appsv1.Deployment{})", "Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})"), ""},
		{"in a loop", changed(t, util, "return ctrl.Result{}, err", "for range 3 { if err := r.Delete(ctx, desired(&site)); err != nil { return ctrl.Result{}, err } }\n\treturn ctrl.Result{}, err"), "there may be none at the end of a run"},
		{"goes on in a loop", changed(t, util, "return ctrl.Result{}, err", "if err != nil { return ctrl.Result{}, err }\n\tfor range 3 { var p corev1.Pod\n _ = r.Get(ctx, req.NamespacedName, &p) }\n\treturn ctrl.Result{}, nil"), "if this fails, nothing may call Reconcile again"},
		{"patches", changed(t, manual, "have.Spec.Replicas = want.Spec.Replicas", "was := have.DeepCopy()\n\thave.Spec.Replicas = want.Spec.Replicas", "r.Update(ctx, &have)", "r.Patch(ctx, &have, client.MergeFrom(was))"), ""},
		{"patches too little", changed(t, manual, "have.Spec.Replicas = want.Spec.Replicas", "have.Spec.Replicas = want.Spec.Replicas\n\twas := have.DeepCopy()", "r.Update(ctx, &have)", "r.Patch(ctx, &have, client.MergeFrom(was))"), "can't prove that upToDate holds at the end"},
		{"gives up", changed(t, manual, "return ctrl.Result{}, r.Update(ctx, &have)", "if err := r.Update(ctx, &have); err != nil { return ctrl.Result{}, reconcile.TerminalError(err) }\n\treturn ctrl.Result{}, nil", "\t\"sigs.k8s.io/controller-runtime/pkg/handler\"\n", "\t\"sigs.k8s.io/controller-runtime/pkg/handler\"\n\t\"sigs.k8s.io/controller-runtime/pkg/reconcile\"\n"), "if this fails, nothing may call Reconcile again"},
		{"the name is made", changed(t, util, "n := wanted(site)\n\t\td.Spec", "n := wanted(site)\n\t\td.Spec", "Name: site.Name, Namespace: site.Namespace}}\n\t_, err", "Name: fmt.Sprintf(\"%s-web\", site.Name), Namespace: site.Namespace}}\n\t_, err", "d, ok := c.Deployments[nameOf(site)]", "d, ok := c.Deployments[types.NamespacedName{Namespace: site.Namespace, Name: site.Name + \"-web\"}]"), ""},
		{"starts over", changed(t, whole(`d := desired(&site)
	if err := ctrl.SetControllerReference(&site, d, r.Scheme); err != nil { return ctrl.Result{}, err }
	if err := r.Delete(ctx, desired(&site)); client.IgnoreNotFound(err) != nil { return ctrl.Result{}, err }
	if err := r.Create(ctx, d); err != nil { return ctrl.Result{}, err }
	site.Status.ReadyReplicas = d.Status.ReadyReplicas
	return ctrl.Result{}, r.Status().Update(ctx, &site)`), "settles upToDate", "settles said", "pure func gone", `pure func said(site api.Website, c Cluster) bool {
	d, ok := c.Deployments[nameOf(site)]
	return !ok || site.Status.ReadyReplicas == d.Status.ReadyReplicas
}
pure func gone`), "still matches after creating this appsv1.Deployment"},
		{"one for all", changed(t, util, "Name: site.Name, Namespace: site.Namespace}}\n\t_, err", "Name: \"web\", Namespace: site.Namespace}}\n\t_, err", "types.NamespacedName{Namespace: site.Namespace, Name: site.Name}", "types.NamespacedName{Namespace: site.Namespace, Name: \"web\"}"), "this appsv1.Deployment has the same name for every api.Website"},
		{"semantic diff", changed(t, manual, "if size(have) == wanted(site) && metav1.IsControlledBy(&have, &site) {", "same := have.DeepCopy()\n\tsame.Spec.Replicas = want.Spec.Replicas\n\tif equality.Semantic.DeepEqual(have.Spec, same.Spec) && metav1.IsControlledBy(&have, &site) {", "\tapierrors \"", "\t\"k8s.io/apimachinery/pkg/api/equality\"\n\tapierrors \""), ""},
		{"no such func", changed(t, util, "settles upToDate", "settles wanted"), "pure func(site S, c Cluster) bool"},
	})
}

type settlesCase struct{ name, text, want string }

func runSettles(t *testing.T, tests []settlesCase) {
	t.Helper()
	gocube := buildGocube(t)
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			file := filepath.Join("controllers", "settles-"+strings.ReplaceAll(strings.ReplaceAll(t.Name(), "/", "-"), " ", "-")+".tmp.cube")
			if err := os.WriteFile(file, []byte(test.text), 0o644); err != nil {
				t.Fatal(err)
			}
			if os.Getenv("KEEP") == "" {
				defer os.Remove(file)
			}
			out, err := exec.Command(gocube, "check", file).CombinedOutput()
			switch {
			case test.want == "" && err != nil:
				t.Errorf("refused:\n%.1800s", out)
			case test.want != "" && err == nil:
				t.Errorf("accepted, but want: %s", test.want)
			case !strings.Contains(string(out), test.want):
				t.Errorf("want: %s\ngot: %.1800s", test.want, out)
			}
		})
	}
}
