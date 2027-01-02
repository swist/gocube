package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestSimulateBucket runs the variants of TestBucket and TestRetryFinalizer in the simulated cluster, with a service that has
// the bucket. No bucket may be left behind at any time, and in the end there's one if the Website is there.
func TestSimulateBucket(t *testing.T) {
	needsKubernetes(t)
	// These are refused, but nothing goes wrong here.
	fine := map[string]string{
		"a label in every run":                      "it's always the same label",
		"bucket adds it without reading again":      "in the end there's another run",
		"bucket takes it off without reading again": "in the end there's another run",
	}
	dir, err := os.MkdirTemp("controllers", "model-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { os.RemoveAll(dir) })
	src, err := os.ReadFile("controllers/bucket/controller.go")
	if err != nil {
		t.Fatal(err)
	}
	uses, list, want := "", "", map[string]bool{}
	for i, c := range append(bucketEdits(), finalizerEdits("bucket")...) {
		if strings.Contains(c.to, "checked func") || c.want == "Complete requires" {
			continue // it isn't about Reconcile
		}
		if strings.Count(string(src), c.from) != 1 {
			t.Fatalf("%q is there %d times", c.from, strings.Count(string(src), c.from))
		}
		text := strings.Replace(string(src), c.from, c.to, 1)
		for name, path := range map[string]string{"retry.": "k8s.io/client-go/util/retry", "errors.": "errors"} {
			if strings.Contains(c.to, name) {
				text = strings.Replace(text, "import (\n", "import (\n\t\""+path+"\"\n", 1)
			}
		}
		pkg := fmt.Sprint("b", i)
		if err := os.MkdirAll(filepath.Join(dir, pkg), 0o755); err != nil {
			t.Fatal(err)
		}
		text = strings.Replace(text, "package bucket", "package "+pkg, 1) + bucketRest
		if err := os.WriteFile(filepath.Join(dir, pkg, "controller.go"), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		uses += fmt.Sprintf("\t\"github.com/swist/gocube/controllers/%s/%s\"\n", filepath.Base(dir), pkg)
		list += fmt.Sprintf("\ttry(%q, func(c client.Client, s *runtime.Scheme) reconcile { return (&%s.Reconciler{Client: c, Buckets: simulate.BucketsOf(c)}).Reconcile })\n", c.name, pkg)
		want[c.name] = c.want == ""
	}
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(strings.NewReplacer("// USES\n", uses, "// LIST\n", list).Replace(simulateBucketMain)), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "./"+filepath.Base(dir))
	cmd.Dir = "controllers"
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%.3000s", err, out)
	}
	parts := strings.Split(string(out), "\n== ")[1:]
	if len(parts) != len(want) {
		t.Errorf("%d of %d ran", len(parts), len(want))
	}
	for _, part := range parts {
		head, log, _ := strings.Cut(part, "\n")
		name, result, _ := strings.Cut(head, ": ")
		_, harmless := fine[name]
		if (result == "fine") != (want[name] || harmless) {
			t.Errorf("%s: accepted %v, but %s\n%s", name, want[name], result, log)
		} else {
			t.Logf("%s: accepted %v, %s", name, want[name], result)
		}
	}
}

// bucketRest is what the controller has from the other files of its package.
const bucketRest = `
const finalizer = "example.com/bucket"

type Buckets interface {
	Create(ctx context.Context, name string) error
	Delete(ctx context.Context, name string) error
}

func bucketOf(key client.ObjectKey) string { return key.Namespace + "." + key.Name }
`

const simulateBucketMain = `package main

import (
	"context"
	"fmt"

	"github.com/swist/gocube/controllers/simulate"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/client-go/util/retry"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/client"
// USES
)

type reconcile = func(context.Context, ctrl.Request) (ctrl.Result, error)

func try(name string, start func(client.Client, *runtime.Scheme) reconcile) {
	for seed := uint64(1); seed <= 6000; seed++ {
		if err := simulate.Try(simulate.Program{Buckets: true, Finalizer: "example.com/bucket", New: start}, seed); err != nil {
			fmt.Printf("\n== %s: goes wrong\n%v", name, err)
			return
		}
	}
	fmt.Printf("\n== %s: fine\n", name)
}

func main() {
	retry.DefaultRetry.Duration = 0 // nobody has to wait here
// LIST
}
`
