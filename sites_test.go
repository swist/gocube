package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestSites has the conversion webhook of lesson 35, and ways to get it wrong.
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
		"no clean-up":           {`return New{image, replicas, zone, without(notes, zoneKey)}`, `return New{image, replicas, zone, notes}`, "New requires"},
		"half a clean-up":       {`return Old{image, replicas, without(notes, zoneKey)}`, `return Old{image, replicas, maps.Clone(notes)}`, "Old requires"},
		"forgets the zone":      {`, Zone: new.Zone}`, `}`, "what is ensured here"},
		"loses the annotations": {`to.Annotations = old.Annotations`, ``, "what is ensured here"},
		"no copy of the rest":   {`to.ObjectMeta = *from.ObjectMeta.DeepCopy()`, ``, "what is ensured here"},
		"clean-up does more":    {`return New{image, replicas, zone, without(notes, zoneKey)}`, `return New{image, replicas, "", without(notes, zoneKey)}`, "the same"},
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
