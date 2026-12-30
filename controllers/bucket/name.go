package bucket

import "k8s.io/apimachinery/pkg/types"

// bucketOf is the name of the bucket for a Website. A namespace can't have a dot in its name, so no two
// Websites get the same one.
func bucketOf(key types.NamespacedName) string { return key.Namespace + "." + key.Name }
