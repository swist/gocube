package grants

import "k8s.io/apimachinery/pkg/types"

// nameOf is what the ClusterRole for a host is called. It has no namespace, so the one of the Website is part of
// the name. None of the three can have a colon in it, so no two hosts of any Websites get the same one.
func nameOf(site types.NamespacedName, host string) string {
	return site.Namespace + ":" + site.Name + ":" + host
}
