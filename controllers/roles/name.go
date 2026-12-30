package roles

import "k8s.io/apimachinery/pkg/types"

// nameOf is what the ClusterRole and the binding of a Website are called. They have no namespace, so
// theirs is part of the name. It can't have a dot in it, so no two Websites get the same one.
func nameOf(site types.NamespacedName) string { return site.Namespace + "." + site.Name }
