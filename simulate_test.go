package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// unseen has what is refused and still gets there. The cluster's only Website is called web, so that a fixed name is right.
// Lesson 42 has the other two.
var unseen = map[string]bool{"CreateOrUpdate for another name": true, "replace, deletes it for another image too": true, "replace, with the version alone": true}

var (
	retriedStatus      = retried(readAgain + "	" + statusSet + "		return r.Status().Update(ctx, &site)\n")
	retriedIfDifferent = retried(readAgain + "		if site.Status.ReadyReplicas == deploy.Status.ReadyReplicas {\n			return nil\n		}\n	" + statusSet + "		return r.Status().Update(ctx, &site)\n")
)

// statusLoops are other ways to write the status in controllers/rollout, see TestRollout and TestRolloutPredicate. The ones with
// onlySpec have a GenerationChangedPredicate.
var statusLoops = []struct {
	name, from, to string
	onlySpec       bool
	model          bool
}{
	{"rollout, Update", statusPatch, statusUpdate, false, true},
	{"rollout, Update in every run", statusBefore + statusPatch, statusSet + statusUpdate, false, true},
	{"rollout, ignores an error of Update", statusBefore + statusPatch, statusSet + "	_ = r.Status().Update(ctx, &site)\n	return ctrl.Result{}, nil\n", false, false},
	{"rollout, the predicate", "", "", true, false},
	{"rollout, the predicate and Update if it's different", statusPatch, statusUpdate, true, false},
	{"rollout, the predicate and a patch in every run", statusSame, "", true, false},
	{"rollout, the predicate and Update in every run", statusBefore + statusPatch, statusSet + statusUpdate, true, true},
	{"rollout, tries again", statusBefore + statusPatch, "	return ctrl.Result{}, client.IgnoreNotFound(" + retriedStatus + ")\n", false, true},
	{"rollout, the predicate, and tries again", statusBefore + statusPatch, "	return ctrl.Result{}, " + retriedStatus + "\n", true, true},
	{"rollout, the predicate, and tries again if it's different", statusBefore + statusPatch, "	return ctrl.Result{}, " + retriedIfDifferent + "\n", true, false},
}

// hostLoops are other ways to write controllers/hosts. model says whether gocube accepts it, see TestOneChild, TestOneUpdate
// and TestMergePatch.
var hostLoops = []struct {
	name  string
	edit  func(src string) string
	model bool
}{
	{"hosts, one Update", oneUpdate, true},
	{"hosts, one Update without a look", func(src string) string { return strings.Replace(oneUpdate(src), oneSkip, "", 1) }, false},
	{"hosts, one Update that ignores the error", func(src string) string {
		return strings.Replace(oneUpdate(src), oneSend, "		_ = r.Update(ctx, deploy)\n		return ctrl.Result{}, nil\n", 1)
	}, false},
	{"hosts, one Delete", func(src string) string {
		return strings.Replace(src, "client.IgnoreNotFound(err) != nil {\n			return ctrl.Result{}, err\n		}\n", "client.IgnoreNotFound(err) != nil {\n			return ctrl.Result{}, err\n		}\n		break\n", 1)
	}, true},
	{"hosts, CreateOrPatch", func(src string) string { return strings.Replace(src, "CreateOrUpdate(", "CreateOrPatch(", 1) }, true},
}

// TestSimulate runs the controllers from the .go files in a cluster where requests fail, caches are late,
// controllers stop at any point and others change things, until some time (controllers/simulate). It's
// written in Go, and doesn't know the models: so it's a check of the models themselves. What gocube accepts
// has to get there and stay there. The ones that it refuses are there to see that the cluster is hard enough.
func TestSimulate(t *testing.T) {
	needsKubernetes(t)
	dir, err := os.MkdirTemp("controllers", "model-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	src, err := os.ReadFile("controllers/website/controller.go")
	if err != nil {
		t.Fatal(err)
	}
	whole := string(src)
	from, to := strings.Index(whole, "\tvar deploy appsv1.Deployment\n"), strings.Index(whole, "// SetupWithManager")
	uses, list := "", ""
	good := map[string]bool{"hosts": true, "rollout": true, "website": true}
	for i, c := range websites {
		if c.body == "" {
			continue // that is the one in the directory
		}
		text := strings.Replace(whole[:from], "package website", fmt.Sprintf("package p%d", i), 1) + c.body + "}\n\n" + whole[to:]
		if strings.Contains(c.body, "controllerutil.") {
			text = strings.Replace(text, "import (\n", "import (\n\t\"sigs.k8s.io/controller-runtime/pkg/controller/controllerutil\"\n", 1)
		}
		if !strings.Contains(c.body, "apierrors.") {
			text = strings.Replace(text, "\tapierrors \"k8s.io/apimachinery/pkg/api/errors\"\n", "", 1)
		}
		if !strings.Contains(c.body, "metav1.") {
			text = strings.Replace(text, "\tmetav1 \"k8s.io/apimachinery/pkg/apis/meta/v1\"\n", "", 1)
		}
		if !strings.Contains(c.body, "containers") {
			text = strings.Replace(text, "\tcontainers :=", "\t_ =", 1)
		}
		if !strings.Contains(c.body, "replicas") {
			text = strings.Replace(text, "\treplicas := int32(1)\n", "\treplicas := int32(1)\n\t_ = replicas\n", 1)
		}
		if err := os.MkdirAll(filepath.Join(dir, fmt.Sprint("p", i)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, fmt.Sprint("p", i), "controller.go"), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t\"github.com/swist/gocube/controllers/%s/p%d\"\n", filepath.Base(dir), i)
		list += fmt.Sprintf("\ttry(%q, simulate.Program{Wakes: \"Owns\", Matches: website1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&p%d.Reconciler{Client: c, Scheme: s}).Reconcile }})\n", c.name, i)
	}
	hosts, err := os.ReadFile("controllers/hosts/controller.go")
	if err != nil {
		t.Fatal(err)
	}
	rollout, err := os.ReadFile("controllers/rollout/controller.go")
	if err != nil {
		t.Fatal(err)
	}
	for i, c := range statusLoops {
		pkg := fmt.Sprint("s", i)
		if err := os.MkdirAll(filepath.Join(dir, pkg), 0o755); err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(rollout), c.from) {
			t.Fatalf("%q isn't there", c.from)
		}
		text := strings.Replace(string(rollout), c.from, c.to, 1)
		if c.from != "" && !strings.Contains(c.to, "before") {
			text = strings.Replace(text, "	before := site.DeepCopy()\n"+statusSet+statusUpdate, statusSet+statusUpdate, 1)
		}
		if strings.Contains(text, "retry.") {
			text = strings.Replace(text, "	ctrl \"sigs", "	\"k8s.io/client-go/util/retry\"\n	ctrl \"sigs", 1)
		}
		if err := os.WriteFile(filepath.Join(dir, pkg, "controller.go"), []byte(strings.Replace(text, "package rollout", "package "+pkg, 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t\"github.com/swist/gocube/controllers/%s/%s\"\n", filepath.Base(dir), pkg)
		list += fmt.Sprintf("\ttry(%q, simulate.Program{Wakes: \"Owns\", OnlySpec: %v, Rare: %v, Matches: rollout1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&%s.Reconciler{Client: c, Scheme: s}).Reconcile }})\n", c.name, c.onlySpec, !c.model, pkg)
	}
	for i, c := range hostLoops {
		pkg := fmt.Sprint("h", i)
		if err := os.MkdirAll(filepath.Join(dir, pkg), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, pkg, "controller.go"), []byte(strings.Replace(c.edit(string(hosts)), "package hosts", "package "+pkg, 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t\"github.com/swist/gocube/controllers/%s/%s\"\n", filepath.Base(dir), pkg)
		list += fmt.Sprintf("\ttry(%q, simulate.Program{Wakes: \"Owns\", Hosts: true, Matches: hosts1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&%s.Reconciler{Client: c, Scheme: s}).Reconcile }})\n", c.name, pkg)
	}
	files := map[string]string{"controller.cube": "controllers/replace/controller.go"}
	for i, c := range replaceLoops(t) {
		if c.file != "controller.cube" || c.from == "" {
			continue // it isn't about the controller
		}
		src, err := os.ReadFile(files[c.file])
		if err != nil {
			t.Fatal(err)
		}
		pkg := fmt.Sprint("r", i)
		if err := os.MkdirAll(filepath.Join(dir, pkg), 0o755); err != nil {
			t.Fatal(err)
		}
		if strings.Count(string(src), c.from) != 1 {
			t.Fatalf("%q is there %d times", c.from, strings.Count(string(src), c.from))
		}
		if err := os.WriteFile(filepath.Join(dir, pkg, "controller.go"), []byte(strings.NewReplacer("package replace", "package "+pkg, c.from, c.to).Replace(string(src))), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t\"github.com/swist/gocube/controllers/%s/%s\"\n", filepath.Base(dir), pkg)
		list += fmt.Sprintf("\ttry(%q, simulate.Program{Wakes: \"Owns\", Selectors: true, Matches: replace1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&%s.Reconciler{Client: c, Scheme: s}).Reconcile }})\n", "replace, "+c.name, pkg)
		good["replace, "+c.name] = c.want == ""
	}
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(strings.NewReplacer("// USES\n", uses, "// LIST\n", list).Replace(simulateMain)), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "./"+filepath.Base(dir))
	cmd.Dir = "controllers"
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%.3000s", err, out)
	}
	for _, c := range websites {
		if c.body != "" {
			good[c.name] = c.model
		}
	}
	for _, c := range statusLoops {
		good[c.name] = c.model
	}
	for _, c := range hostLoops {
		good[c.name] = c.model
	}
	seen := 0
	for _, part := range strings.Split(string(out), "\n== ")[1:] {
		head, log, _ := strings.Cut(part, "\n")
		name, result, _ := strings.Cut(head, ": ")
		accepted, known := good[name]
		if !known {
			t.Fatalf("what is %q?", name)
		}
		seen++
		switch fine := result == "fine"; {
		case accepted && !fine:
			t.Errorf("%s is accepted, but: %s\n%s", name, result, log)
		case !accepted && fine != unseen[name]:
			t.Errorf("%s is refused, and the cluster says: %s\n%s", name, result, log)
		default:
			t.Logf("%s: accepted %v, %s", name, accepted, result)
		}
	}
	if seen != len(good) {
		t.Errorf("%d of %d ran:\n%.2000s", seen, len(good), out)
	}
}

const simulateMain = `package main

import (
	"context"
	"fmt"
	"slices"

	"github.com/swist/gocube/controllers/api"
	"github.com/swist/gocube/controllers/hosts"
	"github.com/swist/gocube/controllers/rollout"
	"github.com/swist/gocube/controllers/simulate"
	"github.com/swist/gocube/controllers/website"
	appsv1 "k8s.io/api/apps/v1"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/client-go/util/retry"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/client"
// USES
)

type reconcile = func(context.Context, ctrl.Request) (ctrl.Result, error)
type deployments = map[types.NamespacedName]appsv1.Deployment

func has(d appsv1.Deployment, image string) bool {
	cs := d.Spec.Template.Spec.Containers
	return len(cs) == 1 && cs[0].Image == image
}

func website1(site api.Website, all deployments) bool {
	d, ok := all[client.ObjectKeyFromObject(&site)]
	want := int32(1)
	if site.Spec.Replicas != nil {
		want = *site.Spec.Replicas
	}
	return ok && d.Spec.Replicas != nil && *d.Spec.Replicas == want && has(d, site.Spec.Image) && metav1.IsControlledBy(&d, &site)
}

func replace1(site api.Website, all deployments) bool {
	d := all[client.ObjectKeyFromObject(&site)]
	return website1(site, all) && d.Spec.Selector != nil && d.Spec.Selector.MatchLabels["app"] == site.Name
}

func rollout1(site api.Website, all deployments) bool {
	d, ok := all[client.ObjectKeyFromObject(&site)]
	return site.Spec.Image == "" || ok && has(d, site.Spec.Image) && metav1.IsControlledBy(&d, &site) && site.Status.ReadyReplicas == d.Status.ReadyReplicas
}

func hosts1(site api.Website, all deployments) bool {
	for _, host := range site.Spec.Hosts {
		d, ok := all[types.NamespacedName{Namespace: site.Namespace, Name: site.Name + "-" + host}]
		if !ok || !has(d, site.Spec.Image) || !metav1.IsControlledBy(&d, &site) {
			return false
		}
	}
	for key, d := range all {
		if metav1.IsControlledBy(&d, &site) && !slices.ContainsFunc(site.Spec.Hosts, func(host string) bool { return key.Name == site.Name+"-"+host }) {
			return false
		}
	}
	return true
}

func try(name string, p simulate.Program) {
	seeds := uint64(3000)
	if p.Rare {
		seeds = 6000
	}
	for seed := uint64(1); seed <= seeds; seed++ {
		if err := simulate.Try(p, seed); err != nil {
			fmt.Printf("\n== %s: goes wrong\n%v", name, err)
			return
		}
	}
	fmt.Printf("\n== %s: fine\n", name)
}

func main() {
	retry.DefaultRetry.Duration = 0 // nobody has to wait here
	try("website", simulate.Program{Wakes: "Owns", Matches: website1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&website.Reconciler{Client: c, Scheme: s}).Reconcile }})
	try("rollout", simulate.Program{Wakes: "Owns", Matches: rollout1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&rollout.Reconciler{Client: c, Scheme: s}).Reconcile }})
	try("hosts", simulate.Program{Wakes: "Owns", Hosts: true, Matches: hosts1, New: func(c client.Client, s *runtime.Scheme) reconcile { return (&hosts.Reconciler{Client: c, Scheme: s}).Reconcile }})
// LIST
}
`
