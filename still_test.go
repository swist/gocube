package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// pattern is one of the programs in controllers/patterns.
func pattern(t *testing.T, name string) string {
	t.Helper()
	text, err := os.ReadFile("controllers/patterns/" + name + ".cube")
	if err != nil {
		t.Fatal(err)
	}
	return string(text)
}

// changed replaces some parts of a text, each once.
func changed(t *testing.T, text string, pairs ...string) string {
	for i := 0; i < len(pairs); i += 2 {
		if !strings.Contains(text, pairs[i]) {
			t.Fatalf("not there: %s", pairs[i])
		}
		text = strings.Replace(text, pairs[i], pairs[i+1], 1)
	}
	return text
}

// patternCase is a program, and what the checker has to say about it. Nothing means that it passes.
type patternCase struct{ name, text, want string }

func runPatterns(t *testing.T, tests []patternCase) {
	t.Helper()
	gocube := buildGocube(t)
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			file := filepath.Join("controllers", "pattern-"+strings.ReplaceAll(strings.ReplaceAll(t.Name(), "/", "-"), " ", "-")+".tmp.cube")
			if err := os.WriteFile(file, []byte(test.text), 0o644); err != nil {
				t.Fatal(err)
			}
			defer os.Remove(file)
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

// TestStillTrue is about a Delete that arrives later than what the controller knows. In
// 43-still-true, a contract on Delete says which pods may go.
func TestStillTrue(t *testing.T) {
	needsKubernetes(t)
	usual := pattern(t, "43-still-true")
	const (
		opts     = "opts := metav1.DeleteOptions{Preconditions: &metav1.Preconditions{UID: &uid}}"
		byUID    = "		uid := pod.UID\n		" + opts
		byName   = "		opts := metav1.DeleteOptions{}"
		version  = "		version := pod.ResourceVersion\n		opts := metav1.DeleteOptions{Preconditions: &metav1.Preconditions{ResourceVersion: &version}}"
		may      = "proof mayGo(p corev1.Pod) bool { return finished(p) }"
		mayOwned = "trusted proof mine(owner string) bool\nproof mayGo(p corev1.Pod) bool { return mine(owner(p)) }\ntrusted func isMine(p *corev1.Pod) bool\n	requires reads(p)\n	ensures !result || mine(owner(*p))"
		phase    = "pod.Status.Phase != corev1.PodSucceeded && pod.Status.Phase != corev1.PodFailed"
		needs    = "can't prove what typedv1.PodInterface.Delete requires"
	)
	owned := changed(t, usual, may, mayOwned, phase, "!isMine(pod)")
	runPatterns(t, []patternCase{
		{"with the UID", usual, ""},
		{"with the version", changed(t, usual, byUID, version), ""},
		{"by name", changed(t, usual, byUID, byName), needs},
		{"by name, as a literal", changed(t, usual, byUID+"\n", "", "pod.Name, opts", "pod.Name, metav1.DeleteOptions{}"), needs},
		{"doesn't look at the phase", changed(t, usual, phase, "pod.DeletionTimestamp != nil"), needs},
		{"looks for the wrong phase", changed(t, usual, phase, "pod.Status.Phase == corev1.PodSucceeded"), needs},
		{"mine, with the version", changed(t, owned, byUID, version), ""},
		{"mine, with the UID", owned, needs}, // a pod can get another owner, and keep its UID
		{"proves nothing false", changed(t, usual, "		uid := pod.UID\n", "		uid := pod.UID\n		assert false\n"), "can't prove this"},
	})
}
