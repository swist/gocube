package main

import (
	"os"
	"strings"
	"testing"
)

// shapes_test.go: the usual ways to write the same finalizer.

func pattern(t *testing.T, name string) string {
	t.Helper()
	text, err := os.ReadFile("controllers/patterns/" + name + ".cube")
	if err != nil {
		t.Fatal(err)
	}
	return string(text)
}

const patternSetup = `
checked func setup(mgr ctrl.Manager) error requires mgr != nil { return (&Reconciler{Client: mgr.GetClient(), Scheme: mgr.GetScheme(), APIReader: mgr.GetAPIReader()}).SetupWithManager(mgr) }
`

// TestFinalizerShapes has a controller that makes a ClusterRole and its binding.
func TestFinalizerShapes(t *testing.T) {
	needsKubernetes(t)
	usual := pattern(t, "41-cluster-scoped")
	imports := func(text string, paths ...string) string {
		for _, p := range paths {
			text = strings.Replace(text, "import (\n", "import (\n\t"+p+"\n", 1)
		}
		return text
	}
	live := func(text string) string {
		return changed(t, text, "	Scheme *runtime.Scheme\n", "	Scheme *runtime.Scheme\n	APIReader client.Reader\n", "Scheme != nil\n", "Scheme != nil && APIReader != nil\n", "checked func main() {}", patternSetup+"checked func main() {}")
	}
	const (
		add = `	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
`
		remove = `	controllerutil.RemoveFinalizer(site, finalizer)
	if err := r.Update(ctx, site); err != nil {
		return ctrl.Result{}, err
	}
	return ctrl.Result{}, nil
`
		deleteRole = "	if err := r.Delete(ctx, &rbacv1.ClusterRole{ObjectMeta: metav1.ObjectMeta{Name: name}}); err != nil && !apierrors.IsNotFound(err) {\n"
		getRole    = `	var role rbacv1.ClusterRole
	if err := r.APIReader.Get(ctx, types.NamespacedName{Name: name}, &role); err != nil {
		if !apierrors.IsNotFound(err) {
			return ctrl.Result{}, err
		}
	} else if err := r.Delete(ctx, &role); err != nil && !apierrors.IsNotFound(err) {
`
		deleting = `	if !site.DeletionTimestamp.IsZero() {
		return r.reconcileDelete(ctx, &site)
	}
`
		wait = `	var left rbacv1.ClusterRole
	if err := r.APIReader.Get(ctx, types.NamespacedName{Name: name}, &left); err == nil {
		return ctrl.Result{RequeueAfter: 5 * time.Second}, nil
	} else if !apierrors.IsNotFound(err) {
		return ctrl.Result{}, err
	}
`
		book = `	if !site.ObjectMeta.DeletionTimestamp.IsZero() {
		if controllerutil.ContainsFinalizer(&site, finalizer) {
			if err := r.deleteAll(ctx, &site); err != nil {
				return ctrl.Result{}, err
			}
			controllerutil.RemoveFinalizer(&site, finalizer)
			if err := r.Update(ctx, &site); err != nil {
				return ctrl.Result{}, err
			}
		}
		return ctrl.Result{}, nil
	}
`
		deleteAll = `
checked func (r *Reconciler) deleteAll(ctx context.Context, site *api.Website) error
	requires reads(r) && site != nil
	preserves owns(site)
{
	for _, obj := range []client.Object{
		&rbacv1.ClusterRoleBinding{ObjectMeta: metav1.ObjectMeta{Name: nameOf(*site)}},
		&rbacv1.ClusterRole{ObjectMeta: metav1.ObjectMeta{Name: nameOf(*site)}},
	} {
		if err := r.Delete(ctx, obj); client.IgnoreNotFound(err) != nil {
			return err
		}
	}
	return nil
}

`
	)
	last := "holds when this takes the finalizer off"
	strict := changed(t, usual, "(!ok || b.DeletionTimestamp != nil) && (!ok2 || r.DeletionTimestamp != nil)", "!ok && !ok2")
	runSettles(t, []settlesCase{
		{"usual", usual, ""},
		{"GetDeletionTimestamp", changed(t, usual, "!site.DeletionTimestamp.IsZero()", "site.GetDeletionTimestamp() != nil"), ""},
		{"returns after adding", changed(t, usual, add, strings.TrimSuffix(add, "\t}\n")+"\t\treturn ctrl.Result{}, nil\n\t}\n"), ""},
		{"requeues after adding", changed(t, usual, add, strings.TrimSuffix(add, "\t}\n")+"\t\treturn ctrl.Result{Requeue: true}, nil\n\t}\n"), ""},
		{"retries", imports(changed(t, usual, remove, `	return ctrl.Result{}, retry.RetryOnConflict(retry.DefaultRetry, func() error {
		if err := r.Get(ctx, client.ObjectKeyFromObject(site), site); err != nil {
			return client.IgnoreNotFound(err)
		}
		controllerutil.RemoveFinalizer(site, finalizer)
		return r.Update(ctx, site)
	})
`), `"k8s.io/client-go/util/retry"`), ""},
		{"patch", changed(t, usual, remove, `	before := site.DeepCopy()
	controllerutil.RemoveFinalizer(site, finalizer)
	return ctrl.Result{}, r.Patch(ctx, site, client.MergeFrom(before))
`), ""},
		{"status first", changed(t, usual, `	name := "website-"`, `	site.Status.Phase = "Deleting"
	if err := r.Status().Update(ctx, site); err != nil {
		return ctrl.Result{}, err
	}
	name := "website-"`), ""},
		{"status before adding", changed(t, usual, add, `	if site.Status.Phase != "Active" {
		site.Status.Phase = "Active"
		if err := r.Status().Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
`+add), ""},
		{"if removed", changed(t, usual, remove, `	if controllerutil.RemoveFinalizer(site, finalizer) {
		return ctrl.Result{}, r.Update(ctx, site)
	}
	return ctrl.Result{}, nil
`), ""},
		{"logs", imports(changed(t, usual, deleting, `	if site.DeletionTimestamp != nil {
		result, err := r.reconcileDelete(ctx, &site)
		if err != nil {
			log.FromContext(ctx).Error(err, "can't clean up")
		}
		return result, err
	}
`), `"sigs.k8s.io/controller-runtime/pkg/log"`), ""},
		{"Kubebuilder book", imports(changed(t, usual, usual[strings.Index(usual, "checked func (r *Reconciler) reconcileDelete"):strings.Index(usual, "checked func (r *Reconciler) Reconcile(")], deleteAll, deleting, book, `apierrors "k8s.io/apimachinery/pkg/api/errors"`, "", `"fmt"`, "")), ""},
		{"asks the server first", live(changed(t, usual, deleteRole, getRole)), ""},
		{"waits", imports(live(changed(t, usual, remove, wait+remove)), `"time"`), ""},
		{"looks in the cache first", changed(t, usual, deleteRole, strings.Replace(getRole, "APIReader.", "", 1)), last},
		{"gone, not on its way", strict, "Either that's good enough"},
		{"forgets the role", changed(t, usual, deleteRole+"\t\treturn ctrl.Result{}, fmt.Errorf(\"delete role: %w\", err)\n\t}\n", ""), "can't prove that cleanedUp holds at the end"},
		{"no namespace in the name", strings.ReplaceAll(strings.ReplaceAll(usual, `site.Namespace + "-" + `, ""), `"website-" + `, ""), "but not its namespace"},
	})
}

// TestFinalizesOutside is about a bucket, which isn't in the cluster.
func TestFinalizesOutside(t *testing.T) {
	needsKubernetes(t)
	usual := pattern(t, "42-bucket")
	const (
		add = `	if controllerutil.AddFinalizer(&site, finalizer) {
		if err := r.Update(ctx, &site); err != nil {
			return ctrl.Result{}, err
		}
	}
`
		create = `	if err := r.Buckets.Create(ctx, bucket); err != nil {
		return ctrl.Result{}, err
	}
`
		remove = "			if err := r.Buckets.Delete(ctx, bucket); err != nil {\n				return ctrl.Result{}, err\n			}\n"
		helper = `checked func (r *Reconciler) make(ctx context.Context, name string) error
	requires reads(r)
{
	if err := r.Buckets.Create(ctx, name); err != nil {
		return err
	}
	return nil
}

checked func (r *Reconciler) Reconcile(`
	)
	early := changed(t, usual, add+create, create+add)
	inHelper := func(text string) string {
		return changed(t, text, "checked func (r *Reconciler) Reconcile(", helper, "r.Buckets.Create(ctx, bucket)", "r.make(ctx, bucket)")
	}
	again := strings.ReplaceAll("\n"+strings.TrimSuffix(create, "\n"), "\n", "\n\t\t")[1:] + "\n"
	runSettles(t, []settlesCase{
		{"usual", usual, ""},
		{"made too early", early, "Add the finalizer first"},
		{"helper", inHelper(usual), ""},
		{"made too early in a helper", inHelper(early), "Add the finalizer first"},
		{"error ignored", changed(t, usual, remove, "			_ = r.Buckets.Delete(ctx, bucket)\n"), "holds when this takes the finalizer off"},
		{"gives up when that fails", changed(t, usual, remove, strings.Replace(remove, "return ctrl.Result{}, err", "return ctrl.Result{}, nil", 1)), "if this fails, nothing may call Reconcile again"},
		{"other bucket", changed(t, usual, "r.Buckets.Delete(ctx, bucket)", "r.Buckets.Delete(ctx, site.Name)"), "can't prove that cleanedUp holds"},
		{"made again", changed(t, usual, remove, remove+again), "can't prove that cleanedUp holds"},
		{"made again in a loop", changed(t, usual, remove, remove+"			for range site.Spec.Hosts {\n"+again+"			}\n"), "can't prove that cleanedUp holds"},
	})
}
