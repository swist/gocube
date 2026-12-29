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
		wakes = "Watches"
		text = strings.Replace(text, ".Owns(&appsv1.Deployment{})", ".Watches(&appsv1.Deployment{}, &handler.EnqueueRequestForObject{})", 1)
	default:
		wakes = "Owns"
	}
	return text, wakes
}

var forProofs = regexp.MustCompile(`(?m)(\s+(requires|ensures|settles|decreases) [^{\n]*)+(\n\{| \{|$)`)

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
	defer os.RemoveAll(dir)
	accepted, wrong := make([]bool, programs), make([]string, programs)
	texts := make([]string, programs)
	uses, list := "", ""
	var wg sync.WaitGroup
	limit := make(chan struct{}, 4)
	for i := range programs {
		text, wakes := someReconciler(rand.New(rand.NewPCG(seed, uint64(i))))
		texts[i] = text
		name := fmt.Sprintf("p%d", i)
		// Each one goes in a package of its own, with what is only for gocube taken out.
		erased := forProofs.ReplaceAllStringFunc(text, func(s string) string {
			if strings.HasSuffix(s, "{") {
				return " {"
			}
			return ""
		})
		erased = strings.NewReplacer("\npure ", "\n", "\nchecked ", "\n", "package main", "package "+name, "//go:build ignore\n", "").Replace(erased)
		match := regexp.MustCompile(`settles (\w+)`).FindStringSubmatch(text)[1]
		erased += "\nfunc New(c client.Client, s *runtime.Scheme) func(context.Context, ctrl.Request) (ctrl.Result, error) { return (&Reconciler{c, s}).Reconcile }\n" +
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
		list += fmt.Sprintf("\t{%s.New, %s.Matches, %q},\n", name, name, wakes)
		wg.Go(func() {
			defer os.Remove(file)
			limit <- struct{}{}
			defer func() { <-limit }()
			out, err := exec.Command(gocube, "check", file).CombinedOutput()
			accepted[i], wrong[i] = err == nil, string(out)
		})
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
