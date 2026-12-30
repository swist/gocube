package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestSites has the conversion webhook of lesson 39, and ways to get it wrong.
func TestSites(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	for _, args := range [][]string{{gocube, "verify", "./sites"}, {"go", "vet", "./sites/..."}, {"go", "test", "./sites/..."}} {
		cmd := exec.Command(args[0], args[1:]...)
		cmd.Dir = "controllers"
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%v: %v\n%s", args[1:], err, out)
		}
	}
	src, err := os.ReadFile("controllers/sites/convert.cube")
	if err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]struct{ old, new, want string }{
		"no clean-up":           {`return New{spec, without(notes, zoneKey)}`, `return New{spec, notes}`, "New requires"},
		"half a clean-up":       {`return Old{spec, without(notes, zoneKey)}`, `return Old{spec, maps.Clone(notes)}`, "Old requires"},
		"forgets the spec":      {`to.Spec = new.Spec`, ``, "what is ensured here"},
		"loses the annotations": {`to.Annotations = old.Annotations`, ``, "what is ensured here"},
		"no copy of the rest":   {`to.ObjectMeta = *from.ObjectMeta.DeepCopy()`, ``, "what is ensured here"},
		"clean-up does more":    {`return New{spec, without(notes, zoneKey)}`, `return New{v2.SiteSpec{Image: spec.Image, Replicas: spec.Replicas}, without(notes, zoneKey)}`, "the same"},
		"another key":           {`old.Annotations[zoneKey]`, `old.Annotations["zone"]`, "the same"},
	} {
		t.Run(name, func(t *testing.T) {
			if !strings.Contains(string(src), c.old) {
				t.Fatalf("that isn't in the file: %s", c.old)
			}
			dir, err := os.MkdirTemp("controllers", "model-")
			if err != nil {
				t.Fatal(err)
			}
			defer os.RemoveAll(dir)
			if err := os.WriteFile(filepath.Join(dir, "convert.cube"), []byte(strings.Replace(string(src), c.old, c.new, 1)), 0o644); err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command(gocube, "build", "./"+filepath.Base(dir))
			cmd.Dir = "controllers"
			out, err := cmd.CombinedOutput()
			if err == nil {
				t.Error("accepted")
			} else if !strings.Contains(string(out), c.want) {
				t.Errorf("wrong error: %s", out)
			}
		})
	}
}

// TestSitesNewField adds fields to the Go types of the webhook, without and with a conversion for them.
func TestSitesNewField(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	const team, hosts = "\tTeam string\n", "\tHosts []string\n"
	for name, c := range map[string]struct{ v1, v2, carry, want string }{
		"only in v1":                  {team, "", "", "the same"},
		"only in v2":                  {"", team, "", "the same"},
		"in both, forgotten":          {team, team, "", "the same"},
		"a list, forgotten":           {hosts, "", "", "SiteSpec has 1 field that this file doesn't mention, or that the checker can't follow: Hosts"},
		"beside a list, only in v1":   {hosts + team, hosts, "Hosts", "can't follow: Team"},
		"beside a list, only in v2":   {hosts, hosts + team, "Hosts", "can't follow: Team"},
		"beside a list, in both":      {hosts + team, hosts + team, "Hosts", "can't follow: Team"},
		"private":                     {"\tsecret string\n", "\tsecret string\n", "", "can't follow: secret"},
		"taken along":                 {team, team, "Team", ""},
		"a list, taken along":         {hosts, hosts, "Hosts", ""},
		"a pointer, taken along":      {"\tLimit *int32\n", "\tLimit *int32\n", "Limit", ""},
		"a list and more, both taken": {hosts + team, hosts + team, "Hosts Team", ""},
		"a whole struct, taken along": {"\tWhen metav1.LabelSelector\n", "\tWhen metav1.LabelSelector\n", "When", ""},
	} {
		t.Run(name, func(t *testing.T) {
			dir, err := os.MkdirTemp("controllers", "model-")
			if err != nil {
				t.Fatal(err)
			}
			defer os.RemoveAll(dir)
			base := filepath.Base(dir)
			copyTo := func(name string, change func(string) string) {
				src, err := os.ReadFile(filepath.Join("controllers/sites", name))
				if err != nil {
					t.Fatal(err)
				}
				to := filepath.Join(dir, name)
				if err := os.MkdirAll(filepath.Dir(to), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(to, []byte(change(string(src))), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			for version, field := range map[string]string{"v1": c.v1, "v2": c.v2} {
				copyTo(version+"/types.go", func(s string) string {
					before, after, ok := strings.Cut(s, "type SiteSpec struct {\n")
					if !ok {
						t.Fatal("no SiteSpec")
					}
					return before + "type SiteSpec struct {\n" + field + after
				})
			}
			copyTo("convert.cube", func(s string) string {
				for _, f := range strings.Fields(c.carry) {
					for _, x := range []string{"old", "new"} {
						s = strings.ReplaceAll(s, "Replicas: "+x+".Spec.Replicas", "Replicas: "+x+".Spec.Replicas, "+f+": "+x+".Spec."+f)
					}
				}
				return strings.ReplaceAll(s, "controllers/sites/", "controllers/"+base+"/")
			})
			cmd := exec.Command(gocube, "build", "./"+base)
			cmd.Dir = "controllers"
			out, err := cmd.CombinedOutput()
			if c.want == "" && err != nil {
				t.Errorf("refused: %s", out)
			} else if c.want != "" && err == nil {
				t.Error("accepted")
			} else if !strings.Contains(string(out), c.want) {
				t.Errorf("wrong error: %s", out)
			}
		})
	}
}

// TestSitesNewPart adds a status, which gocube doesn't see but Go does.
func TestSitesNewPart(t *testing.T) {
	needsKubernetes(t)
	for _, version := range []string{"v1", "v2"} {
		path, err := filepath.Abs("controllers/sites/" + version + "/types.go")
		if err != nil {
			t.Fatal(err)
		}
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		changed := strings.Replace(string(src), "type Site struct {\n", "type Site struct {\n\tStatus string\n", 1)
		if changed == string(src) {
			t.Fatal("no Site")
		}
		dir := t.TempDir()
		other, overlay := filepath.Join(dir, "types.go"), filepath.Join(dir, "overlay.json")
		if err := os.WriteFile(other, []byte(changed), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(overlay, fmt.Appendf(nil, `{"Replace": {%q: %q}}`, path, other), 0o644); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("go", "build", "-overlay", overlay, "./sites")
		cmd.Dir = "controllers"
		if out, err := cmd.CombinedOutput(); err == nil || !strings.Contains(string(out), "cannot convert") {
			t.Errorf("%s: %v\n%s", version, err, out)
		}
	}
}

// TestLosesUnseen takes a struct apart that has a field which the file doesn't mention.
func TestLosesUnseen(t *testing.T) {
	needsKubernetes(t)
	gocube := buildGocube(t)
	const one, many = "metav1.LabelSelector", "func(int) metav1.LabelSelector"
	const want = "this may lose something"
	for name, c := range map[string]struct{ typ, back, want string }{
		"whole":           {one, "q.L", ""},
		"rebuilt":         {one, "metav1.LabelSelector{MatchLabels: q.L.MatchLabels}", want},
		"func":            {many, "q.L", ""},
		"rebuilt in func": {many, "func(i int) metav1.LabelSelector { return metav1.LabelSelector{MatchLabels: q.L(i).MatchLabels} }", want},
	} {
		t.Run(name, func(t *testing.T) {
			dir, err := os.MkdirTemp("controllers", "model-")
			if err != nil {
				t.Fatal(err)
			}
			defer os.RemoveAll(dir)
			src := `package p

import metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"

proof Stay[A any](x A) Path(A, x, x) { return func(i Interval) A { return x } }

pure type P struct { L TYPE }
pure type Q struct { L TYPE }
pure func to(p P) Q { return Q{p.L} }
pure func from(q Q) P { return P{BACK} }
proof There(p P) from(to(p)) == p { return Stay(p) }
proof Back(q Q) to(from(q)) == q { return Stay(q) }
proof Same() Path(any, P, Q) { return PathFromConversion(P, Q, to, from, There, Back) }
`
			src = strings.NewReplacer("TYPE", c.typ, "BACK", c.back).Replace(src)
			if err := os.WriteFile(filepath.Join(dir, "p.cube"), []byte(src), 0o644); err != nil {
				t.Fatal(err)
			}
			cmd := exec.Command(gocube, "build", "./"+filepath.Base(dir))
			cmd.Dir = "controllers"
			out, err := cmd.CombinedOutput()
			if (err == nil) != (c.want == "") || !strings.Contains(string(out), c.want) {
				t.Errorf("%v\n%s", err, out)
			}
		})
	}
}
