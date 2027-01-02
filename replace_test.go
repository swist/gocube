package main

import (
	"strings"
	"testing"
)

// replaceLoops are ways to write controllers/replace. TestReplace checks them, and TestSimulate runs them.
func replaceLoops(t *testing.T) []edit {
	const (
		file   = "controller.cube"
		opts   = ", client.Preconditions{UID: &uid}"
		uid    = "		uid := deploy.UID\n"
		sends  = "		if err := r.Delete(ctx, &deploy" + opts + "); err != nil {\n			return ctrl.Result{}, err\n		}\n		missing = true\n"
		update = "	deploy.Spec.Replicas = &replicas\n"
		wrong  = "	if !missing && (deploy.Spec.Selector == nil || deploy.Spec.Selector.MatchLabels[\"app\"] != site.Name) {\n"
		ends   = "what is ensured here"
		delete = "client.Writer.Delete requires"
	)
	return []edit{
		{"as it is", file, "missing = true", "missing = true", ""},
		{"with the version too", file, uid + strings.Split(sends, "\n")[0], uid + "		version := deploy.ResourceVersion\n		if err := r.Delete(ctx, &deploy, client.Preconditions{UID: &uid, ResourceVersion: &version}); err != nil {", ""},
		{"makes the new one in the next run", file, sends, "		err := r.Delete(ctx, &deploy" + opts + ")\n		return ctrl.Result{RequeueAfter: 1}, err\n", ""},
		{"deletes whatever is there", file, uid + strings.Split(sends, "\n")[0], "		if err := r.Delete(ctx, &deploy); err != nil {", delete},
		{"with the version alone", file, uid + strings.Split(sends, "\n")[0], "		version := deploy.ResourceVersion\n		if err := r.Delete(ctx, &deploy, client.Preconditions{ResourceVersion: &version}); err != nil {", delete},
		{"deletes it and waits to hear of that", file, sends, "		err := r.Delete(ctx, &deploy" + opts + ")\n		return ctrl.Result{}, err\n", ends},
		{"never deletes it", file, wrong, strings.Replace(wrong, "!missing", "false && !missing", 1), "client.Writer.Update requires"},
		{"sets the same selector again", file, update, update + "	deploy.Spec.Selector = &metav1.LabelSelector{MatchLabels: map[string]string{\"app\": site.Name}}\n", ""},
		{"changes the selector instead", file, uid + sends, "		deploy.Spec.Selector = &metav1.LabelSelector{MatchLabels: map[string]string{\"app\": site.Name}}\n", ends},
		{"with the UID of the Website", file, "uid := deploy.UID", "uid := site.UID", delete},
		{"makes one with another selector", file, `labels := map[string]string{"app": site.Name}`, `labels := map[string]string{"app": "old"}`, "client.Writer.Create requires"},
		{"deletes it for another image too", file, wrong, strings.Replace(wrong, ") {\n", " || len(deploy.Spec.Template.Spec.Containers) != 1 || deploy.Spec.Template.Spec.Containers[0].Image != site.Spec.Image) {\n", 1), delete},
	}
}

// TestReplace also breaks the model.
func TestReplace(t *testing.T) {
	const (
		model = "model.cube"
		steps = "{ return kube.StepsToNew(c.Site.Wanted, c.There, fitting(c.UID), c.Deploy, goal(c.Site)) }"
		both  = "c.There && (uid == \"\" || uid == c.UID) && (seen"
	)
	edits := append(replaceLoops(t),
		edit{"with only the distance", model, steps, "{ return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) }", "model.cube"},
		edit{"the selector counts like any other field", model, steps, "{ return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) + kube.Pick(c.Site.Wanted && c.There && !fitting(c.UID), 1, 0) }", "client.Writer.Delete requires"},
		edit{"the selector doesn't matter", model, "c.There && fitting(c.UID) && c.Deploy.Scaled", "c.There && c.Deploy.Scaled", "model.cube"},
		edit{"a Delete does nothing", model, "There: false, UID", "There: true, UID", "can't prove"},
		edit{"the UID says nothing about the selector", model, " && fits(*d) == fitting(d.UID) })", " })", "can't prove"},
		edit{"the server doesn't look at the UID", model, both, "c.There && (seen", "can't prove"},
	)
	editPackage(t, "replace", edits)
}
