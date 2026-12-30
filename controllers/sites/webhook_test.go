package sites

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"math/rand"
	"net/http/httptest"
	"reflect"
	"testing"

	v1 "github.com/swist/gocube/controllers/sites/v1"
	v2 "github.com/swist/gocube/controllers/sites/v2"
	apix "k8s.io/apiextensions-apiserver/pkg/apis/apiextensions/v1"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
	"sigs.k8s.io/controller-runtime/pkg/webhook/conversion"
)

// TestWebhook sends random objects through the handler of controller-runtime, as the API server
// would, and back again.
func TestWebhook(t *testing.T) {
	scheme := runtime.NewScheme()
	if err := v1.AddToScheme(scheme); err != nil {
		t.Fatal(err)
	}
	if err := v2.AddToScheme(scheme); err != nil {
		t.Fatal(err)
	}
	registry := conversion.NewRegistry()
	converter, err := Converter(scheme)
	if err != nil {
		t.Fatal(err)
	}
	if err := registry.RegisterConverter(schema.GroupKind{Group: "sites.example.com", Kind: "Site"}, converter); err != nil {
		t.Fatal(err)
	}
	handler := conversion.NewWebhookHandler(scheme, registry)
	send := func(from any, to string, into any) {
		t.Helper()
		raw, err := json.Marshal(from)
		if err != nil {
			t.Fatal(err)
		}
		review, err := json.Marshal(apix.ConversionReview{
			TypeMeta: metav1.TypeMeta{APIVersion: "apiextensions.k8s.io/v1", Kind: "ConversionReview"},
			Request:  &apix.ConversionRequest{UID: "1", DesiredAPIVersion: "sites.example.com/" + to, Objects: []runtime.RawExtension{{Raw: raw}}},
		})
		if err != nil {
			t.Fatal(err)
		}
		w := httptest.NewRecorder()
		handler.ServeHTTP(w, httptest.NewRequest("POST", "/convert", bytes.NewReader(review)))
		var answer apix.ConversionReview
		if err := json.Unmarshal(w.Body.Bytes(), &answer); err != nil {
			t.Fatalf("%v: %s", err, w.Body)
		}
		if answer.Response == nil || answer.Response.Result.Status != "Success" {
			t.Fatalf("refused %s: %s", raw, w.Body)
		}
		if err := json.Unmarshal(answer.Response.ConvertedObjects[0].Raw, into); err != nil {
			t.Fatal(err)
		}
	}

	r := rand.New(rand.NewSource(1))
	notes := func() map[string]string {
		if r.Intn(4) == 0 {
			return nil
		}
		m := map[string]string{}
		for _, k := range []string{"team", "owner", zoneKey} {
			if r.Intn(2) == 0 {
				m[k] = []string{"", "a", "b"}[r.Intn(3)]
			}
		}
		return m
	}
	meta := func(m map[string]string) metav1.ObjectMeta {
		return metav1.ObjectMeta{Name: "web", Namespace: "shop", UID: "7", ResourceVersion: "3", Labels: map[string]string{"x": "y"}, Annotations: m}
	}
	for range 2000 {
		n := notes()
		old := v1.Site{TypeMeta: metav1.TypeMeta{APIVersion: "sites.example.com/v1", Kind: "Site"}, ObjectMeta: meta(n), Spec: v1.SiteSpec{Image: "nginx", Replicas: int32(r.Intn(5))}}
		want := *old.DeepCopy()
		if want.Annotations[zoneKey] == "" {
			delete(want.Annotations, zoneKey)
		}
		if len(want.Annotations) == 0 {
			want.Annotations = nil
		}
		var up v2.Site
		var back v1.Site
		send(old, "v2", &up)
		if _, there := up.Annotations[zoneKey]; there || up.Spec.Zone != n[zoneKey] {
			t.Fatalf("%v gives %+v", n, up)
		}
		send(up, "v1", &back)
		if !reflect.DeepEqual(back, want) {
			t.Fatalf("there and back:\nhave %+v\nwant %+v", back, want)
		}

		zone := []string{"", "eu", "us"}[r.Intn(3)]
		latest := v2.Site{TypeMeta: metav1.TypeMeta{APIVersion: "sites.example.com/v2", Kind: "Site"}, ObjectMeta: meta(notes()), Spec: v2.SiteSpec{Image: "nginx", Replicas: 1, Zone: zone}}
		wantNew := *latest.DeepCopy()
		delete(wantNew.Annotations, zoneKey)
		if len(wantNew.Annotations) == 0 {
			wantNew.Annotations = nil
		}
		var down v1.Site
		var again v2.Site
		send(latest, "v1", &down)
		send(down, "v2", &again)
		if !reflect.DeepEqual(again, wantNew) {
			t.Fatalf("back and there:\nhave %+v\nwant %+v", again, wantNew)
		}
	}
}

// TestNothingShared makes sure that a change to the new object can't be seen in the old one.
func TestNothingShared(t *testing.T) {
	from := &v1.Site{ObjectMeta: metav1.ObjectMeta{Annotations: map[string]string{"team": "a", zoneKey: "eu"}}}
	before := fmt.Sprint(from)
	var to v2.Site
	if err := ToV2(context.Background(), from, &to); err != nil {
		t.Fatal(err)
	}
	to.Annotations["team"] = "b"
	var back v1.Site
	if err := ToV1(context.Background(), &to, &back); err != nil {
		t.Fatal(err)
	}
	back.Annotations["team"] = "c"
	if fmt.Sprint(from) != before || to.Annotations["team"] != "b" {
		t.Error("the objects share a map")
	}
}
