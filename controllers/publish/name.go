package publish

import "k8s.io/apimachinery/pkg/types"

// nameOf is the name of the bucket and of the record for a Website. A namespace can't have a dot in its name,
// so no two Websites get the same one.
func nameOf(key types.NamespacedName) string { return key.Namespace + "." + key.Name }
