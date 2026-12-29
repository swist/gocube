package main

import "testing"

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
	runSettles(t, []settlesCase{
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
