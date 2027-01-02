// Package simulate has a cluster that goes wrong at random, to try out controllers for a Website.
// It checks the models in the .cube files next door: what gocube accepts there has to get there and stay
// there in this cluster too, and this one was written without looking at the models.
package simulate

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"reflect"
	"slices"
	"strconv"

	jsonpatch "github.com/evanphx/json-patch/v5"
	"github.com/swist/gocube/controllers/api"
	appsv1 "k8s.io/api/apps/v1"
	corev1 "k8s.io/api/core/v1"
	apierrors "k8s.io/apimachinery/pkg/api/errors"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/labels"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
	"k8s.io/apimachinery/pkg/types"
	utilruntime "k8s.io/apimachinery/pkg/util/runtime"
	"k8s.io/client-go/util/retry"
	ctrl "sigs.k8s.io/controller-runtime"
	"sigs.k8s.io/controller-runtime/pkg/client"
)

// Program is a controller, and what it should reach.
type Program struct {
	New     func(client.Client, *runtime.Scheme) func(context.Context, ctrl.Request) (ctrl.Result, error)
	Matches func(api.Website, map[types.NamespacedName]appsv1.Deployment) bool
	Wakes   string // "Owns" or "Watches", if it has one of those for Deployments
	// OnlySpec: it only hears of a Website that comes, goes or has a new spec, as with a GenerationChangedPredicate.
	OnlySpec bool
	Rare     bool // whether it only goes wrong in a few of thousands of runs, so that it needs more of them
	Hosts    bool // whether it has a Deployment for each host, and not just one

	// Buckets: it has a finalizer and a bucket, see BucketsOf, instead of a Deployment. Finalizer is the name.
	Buckets   bool
	Finalizer string

	// Selectors: others also make Deployments with another selector, and the server lets nobody change that.
	Selectors bool
}

type id struct {
	kind string
	key  types.NamespacedName
}
type state map[id]client.Object

// cluster is the server, with everything that it ever had, and what the caches have of that.
type cluster struct {
	client.Client // for what isn't here, which panics
	r             *rand.Rand
	scheme        *runtime.Scheme
	history       []state
	changed       []id           // what history[i] has changed
	seen          map[string]int // for each kind, how far its cache is
	last          int
	wakes         string
	onlySpec      bool
	children      []types.NamespacedName // what others change
	queued        bool
	selectors     bool
	finalizer     string // if there's a bucket
	bucket        bool   // whether it's there
	leaks         string // what has left it behind

	failing, others bool   // whether requests fail and runs stop, and others change things
	written         func() // called after each write
	log             []string
}

const website, deployment = "Website", "Deployment"

var me = types.NamespacedName{Namespace: "shop", Name: "web"}

type crash struct{}

func init() {
	retry.DefaultRetry.Duration = 0
	utilruntime.PanicHandlers = nil // a crash is part of the plan
}

func kind(o runtime.Object) string { return reflect.TypeOf(o).Elem().Name() }
func (c *cluster) now() state      { return c.history[len(c.history)-1] }
func (c *cluster) chance(n int) bool {
	return c.r.IntN(n) == 0
}
func (c *cluster) say(format string, args ...any) {
	c.log = append(c.log, fmt.Sprintf(format, args...))
}

func write(to, from client.Object) {
	reflect.ValueOf(to).Elem().Set(reflect.ValueOf(from.DeepCopyObject()).Elem())
}

// put changes one object, or deletes it if o is nil.
func (c *cluster) put(k id, o client.Object) {
	next := maps.Clone(c.now())
	if o == nil {
		delete(next, k)
	} else {
		c.last++
		o = o.DeepCopyObject().(client.Object)
		o.SetResourceVersion(strconv.Itoa(c.last))
		next[k] = o
	}
	c.history, c.changed = append(c.history, next), append(c.changed, k)
	c.leak("the finalizer came off")
}

// leak notes if there's a bucket that nobody will delete: there's no finalizer that says so.
func (c *cluster) leak(what string) {
	if !c.bucket || c.leaks != "" {
		return
	}
	if site := c.now()[id{website, me}]; site == nil || !slices.Contains(site.GetFinalizers(), c.finalizer) {
		c.leaks = what
		c.say("leaks: %s", what)
	}
}

// Buckets is a service outside of the cluster with one bucket in it.
type Buckets struct{ c *cluster }

// BucketsOf gives the service that belongs to the cluster of a client.
func BucketsOf(c client.Client) Buckets { return Buckets{c.(*cluster)} }

func (b Buckets) Create(_ context.Context, name string) error { return b.set(name, true) }
func (b Buckets) Delete(_ context.Context, name string) error { return b.set(name, false) }

// set may fail before it has done something, or after.
func (b Buckets) set(name string, there bool) error {
	c := b.c
	c.step()
	err := c.fails()
	if err == nil || c.chance(2) {
		if name == me.Namespace+"."+me.Name { // as in bucketOf
			c.bucket = there
		}
		c.say("bucket %q %v: %v: %s", name, there, err, c.show())
		c.leak("the bucket came before the finalizer")
		c.written()
	}
	c.step()
	return err
}

// otherOnWebsite is what others do if there's a bucket. They leave the finalizer of the controller alone.
func (c *cluster) otherOnWebsite() {
	k := id{website, me}
	site, _ := c.now()[k].(*api.Website)
	const theirs = "example.com/theirs"
	switch what := c.r.IntN(6); {
	case site == nil:
		c.create(&api.Website{ObjectMeta: metav1.ObjectMeta{Namespace: me.Namespace, Name: me.Name}, Spec: api.WebsiteSpec{Image: c.image()}})
	case what < 2:
		c.remove(k)
	case what == 2:
		site = site.DeepCopy()
		site.Spec.Image = c.image()
		c.put(k, site)
	case what == 3 && site.DeletionTimestamp == nil && !slices.Contains(site.Finalizers, theirs):
		site = site.DeepCopy()
		site.Finalizers = append(site.Finalizers, theirs)
		c.put(k, site)
	default:
		next := site.DeepCopy()
		next.Finalizers = slices.DeleteFunc(next.Finalizers, func(f string) bool { return f == theirs })
		c.store(k, site, next, next.DeepCopy())
	}
	c.say("others: %s", c.show())
}

// remove is what the server does if somebody deletes an object. It stays while it has finalizers.
func (c *cluster) remove(k id) {
	o := c.now()[k]
	if len(o.GetFinalizers()) == 0 {
		c.put(k, nil)
	} else if o.GetDeletionTimestamp() == nil {
		o = o.DeepCopyObject().(client.Object)
		at := metav1.Unix(1, 0)
		o.SetDeletionTimestamp(&at)
		c.put(k, o)
	}
}

func (c *cluster) create(o client.Object) {
	o.SetDeletionTimestamp(nil)
	c.last++
	o.SetUID(types.UID("uid" + strconv.Itoa(c.last)))
	c.put(id{kind(o), client.ObjectKeyFromObject(o)}, o)
}

// arrive lets a cache see one more change, and that may wake the controller.
func (c *cluster) arrive(kind string) bool {
	if c.seen[kind] == len(c.history)-1 {
		return false
	}
	c.seen[kind]++
	i := c.seen[kind]
	k := c.changed[i]
	switch {
	case k.kind != kind:
	case kind == website:
		was, ok1 := c.history[i-1][k].(*api.Website)
		now, ok2 := c.history[i][k].(*api.Website)
		if !c.onlySpec || !ok1 || !ok2 || was.UID != now.UID || (was.DeletionTimestamp == nil) != (now.DeletionTimestamp == nil) || !reflect.DeepEqual(was.Spec, now.Spec) {
			c.queued = true
		}
	case c.wakes == "Watches":
		c.queued = true
	case c.wakes == "Same name": // EnqueueRequestForObject
		c.queued = c.queued || k.key == me
	case c.wakes == "Owns":
		for _, o := range []client.Object{c.history[i-1][k], c.history[i][k]} {
			if o == nil {
				continue
			}
			if by := metav1.GetControllerOf(o); by != nil && by.Kind == website && by.Name == me.Name {
				c.queued = true
			}
		}
	}
	return true
}

// step is what happens while a controller runs.
func (c *cluster) step() {
	for c.chance(2) {
		c.arrive([]string{website, deployment}[c.r.IntN(2)])
	}
	if c.others && c.chance(3) {
		c.other()
	}
	if c.failing && c.chance(12) {
		c.say("crash")
		panic(crash{})
	}
}

func (c *cluster) fails() error {
	if c.failing && c.chance(6) {
		c.say("fails")
		return errors.New("it failed")
	}
	return nil
}

func (c *cluster) number() *int32 {
	if c.chance(4) {
		return nil
	}
	n := int32(c.r.IntN(4))
	return &n
}

func (c *cluster) image() string { return []string{"", "web:1", "web:2", "web:3"}[c.r.IntN(4)] }

// other is a change by somebody else.
func (c *cluster) other() {
	if c.finalizer != "" {
		c.otherOnWebsite()
		return
	}
	site, _ := c.now()[id{website, me}].(*api.Website)
	child := id{deployment, c.children[c.r.IntN(len(c.children))]}
	d, _ := c.now()[child].(*appsv1.Deployment)
	switch what := c.r.IntN(10); {
	case site == nil:
		c.create(&api.Website{ObjectMeta: metav1.ObjectMeta{Namespace: me.Namespace, Name: me.Name}, Spec: api.WebsiteSpec{Image: c.image(), Replicas: c.number(), Hosts: c.hosts(), Paused: c.chance(4)}})
	case what == 0:
		c.remove(id{website, me})
	case what < 3:
		site = site.DeepCopy()
		site.Spec.Image, site.Spec.Replicas, site.Spec.Hosts, site.Spec.Paused = c.image(), c.number(), c.hosts(), c.chance(4)
		c.put(id{website, me}, site)
	case d == nil:
		d = &appsv1.Deployment{ObjectMeta: metav1.ObjectMeta{Namespace: child.key.Namespace, Name: child.key.Name}}
		if site != nil && len(c.children) > 1 && c.chance(2) { // from before some host went away
			yes := true
			d.OwnerReferences = []metav1.OwnerReference{{APIVersion: "web.example.com/v1", Kind: website, Name: site.Name, UID: site.UID, Controller: &yes}}
			d.Labels = map[string]string{"app": me.Name}
		}
		d.Spec.Replicas = c.number()
		if c.selectors {
			d.Spec.Selector = &metav1.LabelSelector{MatchLabels: map[string]string{"app": []string{me.Name, "old"}[c.r.IntN(2)]}}
		}
		c.create(d)
	case what == 3:
		c.remove(child)
	default:
		d = d.DeepCopy()
		switch what {
		case 4:
			d.Spec.Replicas = c.number()
		case 5:
			d.Spec.Template.Spec.Containers = []corev1.Container{{Name: "web", Image: c.image()}}
		case 6:
			d.OwnerReferences = nil
		case 7:
			d.Labels = map[string]string{"n": strconv.Itoa(c.r.IntN(3))}
		default:
			d.Status.ReadyReplicas = int32(c.r.IntN(4))
		}
		c.put(child, d)
	}
	c.say("others: %s", c.show())
}

func (c *cluster) show() string {
	n := func(p *int32) string {
		if p == nil {
			return "nil"
		}
		return strconv.Itoa(int(*p))
	}
	s := "no site"
	if c.finalizer != "" {
		if o := c.now()[id{website, me}]; o != nil {
			s = fmt.Sprintf("site %s version %s deleted %v %v", o.GetUID(), o.GetResourceVersion(), o.GetDeletionTimestamp() != nil, o.GetFinalizers())
		}
		return fmt.Sprintf("%s, bucket %v", s, c.bucket)
	}
	if o, ok := c.now()[id{website, me}].(*api.Website); ok {
		s = fmt.Sprintf("site %s image %q ready %d", n(o.Spec.Replicas), o.Spec.Image, o.Status.ReadyReplicas)
	}
	if len(c.children) > 1 {
		if o, ok := c.now()[id{website, me}].(*api.Website); ok {
			s += fmt.Sprintf(" hosts %v", o.Spec.Hosts)
		}
	}
	for _, key := range c.children {
		if d, ok := c.now()[id{deployment, key}].(*appsv1.Deployment); ok {
			if c.selectors && d.Spec.Selector != nil {
				s += " " + d.Spec.Selector.MatchLabels["app"]
			}
			s += fmt.Sprintf(", %s has %s image %q ready %d owners %d", key.Name, n(d.Spec.Replicas), images(d), d.Status.ReadyReplicas, len(d.OwnerReferences))
		}
	}
	return s
}

func images(d *appsv1.Deployment) (s string) {
	for _, c := range d.Spec.Template.Spec.Containers {
		s += c.Image
	}
	return s
}

// hosts gives some of a, b and c, and sometimes one of them twice.
func (c *cluster) hosts() (hosts []string) {
	if len(c.children) == 1 {
		return nil
	}
	for range c.r.IntN(4) {
		hosts = append(hosts, string(rune('a'+c.r.IntN(3))))
	}
	return hosts
}

func (c *cluster) matches(p Program) bool {
	site, ok := c.now()[id{website, me}].(*api.Website)
	if p.Buckets {
		if !ok || site.DeletionTimestamp != nil {
			return !c.bucket && (!ok || !slices.Contains(site.Finalizers, c.finalizer))
		}
		return c.bucket && slices.Contains(site.Finalizers, c.finalizer)
	}
	return ok && p.Matches(*site.DeepCopy(), c.deployments())
}

func (c *cluster) deployments() map[types.NamespacedName]appsv1.Deployment {
	ds := map[types.NamespacedName]appsv1.Deployment{}
	for k, o := range c.now() {
		if d, ok := o.(*appsv1.Deployment); ok {
			ds[k.key] = *d.DeepCopy()
		}
	}
	return ds
}

// ---- The client

func (c *cluster) Get(_ context.Context, key client.ObjectKey, o client.Object, _ ...client.GetOption) error {
	c.step()
	k := id{kind(o), key}
	if err := c.fails(); err != nil {
		if old := c.history[c.r.IntN(len(c.history))][k]; old != nil { // whatever
			write(o, old)
		}
		return err
	}
	return found(c.history[c.seen[k.kind]], k, o)
}

func found(s state, k id, o client.Object) error {
	have := s[k]
	if have == nil {
		return apierrors.NewNotFound(schema.GroupResource{Resource: k.kind}, k.key.Name)
	}
	write(o, have)
	return nil
}

func (c *cluster) List(_ context.Context, list client.ObjectList, opts ...client.ListOption) error {
	c.step()
	if err := c.fails(); err != nil {
		return err
	}
	listed(c.history[c.seen[deployment]], list, opts)
	return nil
}

func listed(s state, list client.ObjectList, opts []client.ListOption) {
	var o client.ListOptions
	o.ApplyOptions(opts)
	ds := list.(*appsv1.DeploymentList)
	ds.Items = nil
	for k, d := range s {
		if k.kind == deployment && (o.Namespace == "" || o.Namespace == k.key.Namespace) && (o.LabelSelector == nil || o.LabelSelector.Matches(labels.Set(d.GetLabels()))) {
			ds.Items = append(ds.Items, *d.DeepCopyObject().(*appsv1.Deployment))
		}
	}
}

// apply is server-side apply. Owner references are told apart by their UID, and the other lists are
// taken as they are.
func (c *cluster) apply(o client.Object, opts []client.PatchOption) error {
	var options client.PatchOptions
	options.ApplyOptions(opts)
	if o.GetObjectKind().GroupVersionKind().Kind == "" || options.FieldManager == "" || o.GetResourceVersion() != "" {
		return errors.New("the server doesn't take this")
	}
	return c.change("apply", o, func(k id, have client.Object) error {
		if have == nil {
			made := o.DeepCopyObject().(client.Object)
			clearStatus(made, nil)
			c.create(made)
			write(o, c.now()[k])
			return nil
		}
		if options.Force == nil || !*options.Force {
			return apierrors.NewConflict(schema.GroupResource{Resource: k.kind}, k.key.Name, errors.New("somebody else has set this"))
		}
		next, err := patched(have, o, client.Merge)
		if err != nil {
			return err
		}
		refs := next.GetOwnerReferences()
		for _, old := range have.GetOwnerReferences() {
			if !slices.ContainsFunc(refs, func(r metav1.OwnerReference) bool { return r.UID == old.UID }) && (old.Controller == nil || metav1.GetControllerOf(next) == nil) {
				refs = append(refs, old)
			}
		}
		next.SetOwnerReferences(refs)
		clearStatus(next, have)
		c.store(k, have, next, o)
		return nil
	})
}

// change is a request that changes something. If it fails, then the server may have done it anyway.
func (c *cluster) change(what string, o client.Object, f func(k id, have client.Object) error) error {
	c.step()
	err := c.fails()
	if err != nil && c.chance(2) {
		return err
	}
	k := id{kind(o), client.ObjectKeyFromObject(o)}
	resource := schema.GroupResource{Resource: k.kind}
	have := c.now()[k]
	var refused error
	switch version := o.GetResourceVersion(); {
	case what != "create" && what != "apply" && have == nil:
		refused = apierrors.NewNotFound(resource, k.key.Name)
	case what == "create" && version != "":
		refused = apierrors.NewBadRequest("resourceVersion should not be set on objects to be created")
	case what == "create" && have != nil:
		refused = apierrors.NewAlreadyExists(resource, k.key.Name)
	case (what == "update" || what == "status") && version != "" && version != have.GetResourceVersion():
		refused = apierrors.NewConflict(resource, k.key.Name, errors.New("it has changed"))
	}
	if refused == nil {
		refused = f(k, have)
	}
	c.say("%s %s: %v %v: %s", what, k.kind, refused, err, c.show())
	if refused == nil {
		c.written()
	}
	c.step()
	if err != nil {
		return err
	}
	return refused
}

func (c *cluster) Create(_ context.Context, o client.Object, _ ...client.CreateOption) error {
	return c.change("create", o, func(k id, _ client.Object) error {
		made := o.DeepCopyObject().(client.Object)
		clearStatus(made, nil)
		c.create(made)
		write(o, c.now()[k])
		return nil
	})
}

func (c *cluster) Delete(_ context.Context, o client.Object, opts ...client.DeleteOption) error {
	var options client.DeleteOptions
	options.ApplyOptions(opts)
	return c.change("delete", o, func(k id, have client.Object) error {
		if p := options.Preconditions; p != nil && (p.UID != nil && *p.UID != have.GetUID() || p.ResourceVersion != nil && *p.ResourceVersion != have.GetResourceVersion()) {
			return apierrors.NewConflict(schema.GroupResource{Resource: k.kind}, k.key.Name, errors.New("it's another one"))
		}
		c.remove(k)
		return nil
	})
}

// DeleteAllOf is one request, but it deletes one after the other, and may stop halfway.
func (c *cluster) DeleteAllOf(_ context.Context, o client.Object, opts ...client.DeleteAllOfOption) error {
	c.step()
	err := c.fails()
	var options client.DeleteAllOfOptions
	options.ApplyOptions(opts)
	for k, d := range c.now() {
		if k.kind == kind(o) && k.key.Namespace == options.Namespace && (options.LabelSelector == nil || options.LabelSelector.Matches(labels.Set(d.GetLabels()))) {
			if err != nil && c.chance(2) {
				break
			}
			c.remove(k)
			c.written()
		}
	}
	c.say("delete all: %v: %s", err, c.show())
	c.step()
	return err
}

func (c *cluster) Update(_ context.Context, o client.Object, _ ...client.UpdateOption) error {
	return c.change("update", o, func(k id, have client.Object) error {
		next := o.DeepCopyObject().(client.Object)
		if c.newSelector(have, next) {
			return errors.New("the selector can't be changed")
		}
		clearStatus(next, have)
		c.store(k, have, next, o)
		return nil
	})
}

func (c *cluster) newSelector(have, next client.Object) bool {
	d, ok := have.(*appsv1.Deployment)
	return ok && c.selectors && !reflect.DeepEqual(d.Spec.Selector, next.(*appsv1.Deployment).Spec.Selector)
}

func (c *cluster) store(k id, have, next, o client.Object) {
	next.SetUID(have.GetUID())
	next.SetResourceVersion(have.GetResourceVersion())
	next.SetDeletionTimestamp(have.GetDeletionTimestamp())
	if !reflect.DeepEqual(have, next) { // otherwise nothing happens, and nobody hears of it
		c.put(k, next)
	}
	write(o, c.now()[k])
	if next.GetDeletionTimestamp() != nil && len(next.GetFinalizers()) == 0 {
		c.put(k, nil)
	}
}

// clearStatus gives o the status of from, because only Status() can change that.
func clearStatus(o, from client.Object) {
	status := reflect.ValueOf(o).Elem().FieldByName("Status")
	if from == nil {
		status.SetZero()
	} else {
		status.Set(reflect.ValueOf(from.DeepCopyObject()).Elem().FieldByName("Status"))
	}
}

// patch is what a merge patch does: it leaves out what is the same in o and in what it started from.
func patched(have, o client.Object, p client.Patch) (client.Object, error) {
	data, err := p.Data(o)
	if err != nil {
		return nil, err
	}
	old, err := json.Marshal(have)
	if err != nil {
		return nil, err
	}
	merged, err := jsonpatch.MergePatch(old, data)
	if err != nil {
		return nil, err
	}
	next := reflect.New(reflect.TypeOf(have).Elem()).Interface().(client.Object)
	return next, json.Unmarshal(merged, next)
}

func (c *cluster) Patch(_ context.Context, o client.Object, p client.Patch, opts ...client.PatchOption) error {
	if p == client.Apply {
		return c.apply(o, opts)
	}
	return c.change("patch", o, func(k id, have client.Object) error {
		next, err := patched(have, o, p)
		if err == nil {
			clearStatus(next, have)
			c.store(k, have, next, o)
		}
		return err
	})
}

func (s status) Patch(_ context.Context, o client.Object, p client.Patch, _ ...client.SubResourcePatchOption) error {
	return s.c.change("patch the status", o, func(k id, have client.Object) error {
		with, err := patched(have, o, p)
		if err == nil {
			next := have.DeepCopyObject().(client.Object)
			clearStatus(next, with)
			s.c.store(k, have, next, o)
		}
		return err
	})
}

type status struct {
	client.SubResourceWriter
	c *cluster
}

func (c *cluster) Status() client.SubResourceWriter { return status{c: c} }
func (s status) Update(_ context.Context, o client.Object, _ ...client.SubResourceUpdateOption) error {
	return s.c.change("status", o, func(k id, have client.Object) error {
		next := have.DeepCopyObject().(client.Object)
		clearStatus(next, o)
		s.c.store(k, have, next, o)
		return nil
	})
}

// ---- Runs

// run calls Reconcile once. What a run that stops early would have told the queue is lost, but the
// controller that starts after it looks at everything.
func (c *cluster) run(p Program) (stopped bool) {
	c.queued = false
	defer func() {
		if e := recover(); e != nil {
			if _, ok := e.(crash); !ok {
				panic(e)
			}
			c.queued, stopped = true, true
		}
	}()
	c.say("run")
	result, err := p.New(c, c.scheme)(context.Background(), ctrl.Request{NamespacedName: me})
	if err != nil || result.RequeueAfter > 0 {
		c.queued = true
	}
	return false
}

// Try runs p in a cluster, first with failures and changes by others and then without. It gives an
// error if p doesn't get to a match and stay there.
func Try(p Program, seed uint64) (problem error) {
	c := &cluster{r: rand.New(rand.NewPCG(seed, 1)), scheme: runtime.NewScheme(), wakes: p.Wakes, onlySpec: p.OnlySpec, selectors: p.Selectors, finalizer: p.Finalizer, history: []state{{}}, changed: []id{{}}, seen: map[string]int{}, written: func() {}}
	if err := errors.Join(api.AddToScheme(c.scheme), appsv1.AddToScheme(c.scheme)); err != nil {
		return err
	}
	defer func() {
		if problem == nil && c.leaks != "" {
			problem = errors.New(c.leaks)
		}
		if problem != nil {
			problem = fmt.Errorf("seed %d: %w\n%s", seed, problem, joined(c.log))
		}
	}()
	c.children = []types.NamespacedName{me}
	if p.Hosts {
		first := c.children[0]
		c.children = nil
		for _, host := range []string{"a", "b", "c", "0", "1"} {
			c.children = append(c.children, types.NamespacedName{Namespace: first.Namespace, Name: first.Name + "-" + host})
		}
	}
	c.failing, c.others = true, true
	for range c.r.IntN(25) {
		c.step1(p)
	}
	for c.now()[id{website, me}] == nil && !p.Buckets {
		c.other()
	}

	// From here on nothing fails, and nobody else changes anything. The caches still take time.
	c.failing, c.others = false, false
	done := func() bool { return c.matches(p) }
	c.say("calm: %s", c.show())
	runs, since, reports, calm := 0, 0, c.r.IntN(5), len(c.history)-1
	for ; runs < 200; runs++ {
		child := id{deployment, c.children[c.r.IntN(len(c.children))]}
		if d, ok := c.now()[child].(*appsv1.Deployment); ok && reports > 0 && c.chance(6) {
			// The controller for Deployments goes on, and says how far it is.
			d = d.DeepCopy()
			d.Status.ReadyReplicas = int32(c.r.IntN(4))
			c.put(child, d)
			c.say("ready: %s", c.show())
			reports, since, calm = reports-1, runs, len(c.history)-1
		}
		for c.chance(2) {
			c.arrive([]string{website, deployment}[c.r.IntN(2)])
		}
		if !c.queued {
			if !c.arrive(website) && !c.arrive(deployment) {
				break
			}
			continue
		}
		c.run(p)
		if !done() {
			since = runs
		}
	}
	if !done() || runs == 200 && since > 150 {
		return errors.New("it doesn't get there")
	}

	// Now it's there. More runs can't break it if they fail, or read a Deployment from before one of
	// the changes that the controller itself made.
	c.say("there: %s", c.show())
	c.seen[website] = len(c.history) - 1
	c.failing = true
	c.written = func() {
		if problem == nil && !done() {
			problem = errors.New("it doesn't stay there")
		}
	}
	for range 6 {
		c.seen[deployment] = calm + c.r.IntN(len(c.history)-calm)
		c.run(p)
		if problem != nil {
			return problem
		}
	}
	return nil
}

func (c *cluster) step1(p Program) {
	defer func() {
		if e := recover(); e != nil {
			if _, ok := e.(crash); !ok {
				panic(e)
			}
			c.queued = true
		}
	}()
	c.step()
	if c.queued {
		c.run(p)
	}
}

func joined(log []string) (s string) {
	for _, l := range log[max(0, len(log)-40):] {
		s += "\t" + l + "\n"
	}
	return s
}
