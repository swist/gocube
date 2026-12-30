package sites

import (
	v1 "github.com/swist/gocube/controllers/sites/v1"
	v2 "github.com/swist/gocube/controllers/sites/v2"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/webhook/conversion"
)

// parts has the fields of a Site that ToV1 and ToV2 take along. If a Site gets another one, such as a
// status, then the lines below don't compile.
type parts[Spec any] struct {
	metav1.TypeMeta
	metav1.ObjectMeta
	Spec Spec
}

var _ = parts[v1.SiteSpec](v1.Site{})
var _ = parts[v2.SiteSpec](v2.Site{})

// Converter is what the webhook uses. It stores v2, and converts all others to and from that.
func Converter(scheme *runtime.Scheme) (conversion.Converter, error) {
	return conversion.NewHubSpokeConverter(&v2.Site{}, conversion.NewSpokeConverter(&v1.Site{}, ToV1, ToV2))(scheme)
}

// SetupWithManager adds the webhook at /convert.
func SetupWithManager(mgr ctrl.Manager) error {
	return ctrl.NewWebhookManagedBy(mgr, &v2.Site{}).WithConverter(Converter).Complete()
}
