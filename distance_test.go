package main

import "testing"

// TestDistance has other ways to say how far a Website has to go, and a controller that the distance doesn't fit.
func TestDistance(t *testing.T) {
	const (
		file   = "controller.cube"
		model  = "model.cube"
		goal   = "Image: s.Image} }\n"
		steps  = "{ return kube.StepsTo(c.Site.Wanted, c.There, c.Deploy, goal(c.Site)) }\n"
		update = "	deploy.Spec.Replicas = &replicas\n"
		whole  = `{ return kube.StepsTo(c.Site.Wanted, c.There, Seen{c.Deploy, c.Version}, Seen{goal(c.Site), ""}) }

pure type Seen struct {
	Deploy  Deploy
	Version string
}
`
	)
	editPackage(t, "website", []edit{
		{"as it is", model, steps, steps, ""},
		{"with a field that the server sets", model, steps, whole, "model.cube"},
		{"without the image", model, goal, "Image: \"\"} }\n", "model.cube"},
		{"as if it was always there", model, steps, "{ return kube.StepsTo(c.Site.Wanted, true, c.Deploy, goal(c.Site)) }\n", "model.cube"},
		{"as if it was always needed", model, steps, "{ return kube.StepsTo(true, c.There, c.Deploy, goal(c.Site)) }\n", "model.cube"},
		{"deletes it first if the image is wrong", file, update, `	if len(deploy.Spec.Template.Spec.Containers) != 1 || deploy.Spec.Template.Spec.Containers[0].Image != site.Spec.Image {
		return ctrl.Result{}, r.Delete(ctx, &deploy)
	}
` + update, "client.Writer.Delete requires"},
	})
}
