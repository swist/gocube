// Gen writes the contracts for the clients and listers of client-go, which are generated
// themselves and all look the same. Run it as  go run ./gen ../std
package main

import (
	"fmt"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

var groups = []string{"apps/v1", "autoscaling/v1", "autoscaling/v2", "batch/v1", "coordination/v1", "core/v1", "discovery/v1", "networking/v1", "policy/v1", "rbac/v1", "storage/v1"}

func main() {
	// The go command has the types of what it compiled, which is faster than reading the source.
	list := exec.Command("go", "list", "-export", "-deps", "-f", "{{.ImportPath}} {{.Export}}", "k8s.io/client-go/kubernetes", "k8s.io/client-go/informers")
	list.Stderr = os.Stderr
	listed, err := list.Output()
	if err != nil {
		panic(err)
	}
	files := map[string]string{}
	for _, line := range strings.Split(string(listed), "\n") {
		path, file, _ := strings.Cut(line, " ")
		files[path] = file
	}
	imp := importer.ForCompiler(token.NewFileSet(), "gc", func(path string) (io.ReadCloser, error) { return os.Open(files[path]) })
	load := func(path string) *types.Package {
		p, err := imp.Import(path)
		if err != nil {
			panic(err)
		}
		return p
	}
	write := func(path, text string) {
		file := filepath.Join(os.Args[1], path+".cube")
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			panic(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			panic(err)
		}
	}
	const note = "// Written by controllers/gen.\n"
	var all, allImports strings.Builder
	versions := map[string][]string{}
	for _, g := range groups {
		group, version, _ := strings.Cut(g, "/")
		api := group + version
		own := func(p *types.Package) string {
			switch p.Path() {
			case "k8s.io/api/" + g:
				return api
			case "k8s.io/apimachinery/pkg/apis/meta/v1":
				return "metav1"
			}
			return p.Name()
		}
		typed := load("k8s.io/client-go/kubernetes/typed/" + g)
		var out strings.Builder
		fmt.Fprintf(&out, "package %s\n\n%s\nimport (\n\t\"context\"\n\t%s \"k8s.io/api/%s\"\n\tmetav1 \"k8s.io/apimachinery/pkg/apis/meta/v1\"\n\t\"k8s.io/apimachinery/pkg/types\"\n\t\"k8s.io/apimachinery/pkg/watch\"\n\t%s \"k8s.io/client-go/kubernetes/typed/%s\"\n)\n", version, note, api, g, version, g)
		var client string
		var getters []string
		for _, name := range typed.Scope().Names() {
			i, ok := typed.Scope().Lookup(name).Type().Underlying().(*types.Interface)
			if !ok {
				continue
			}
			switch {
			case strings.HasSuffix(name, "V1Interface") || strings.HasSuffix(name, "V2Interface"):
				client = name
			case strings.HasSuffix(name, "Getter"):
				m := i.Method(0)
				sig := m.Signature()
				params := "namespace string"
				if sig.Params().Len() == 0 {
					params = ""
				}
				res := sig.Results().At(0).Type().(*types.Named).Obj().Name()
				getters = append(getters, name)
				fmt.Fprintf(&out, "\ntrusted type %s.%s interface {\n\t%s(%s) %s.%s\n\t\tensures result != nil\n}\n", version, name, m.Name(), params, version, res)
			case strings.HasSuffix(name, "Interface"):
				var body strings.Builder
				rest := false
				for k := range i.NumMethods() {
					m := i.Method(k)
					sig := types.TypeString(m.Type(), own)
					sig = strings.TrimPrefix(sig, "func")
					in, ens := "", ""
					switch m.Name() {
					case "Create", "Update", "UpdateStatus":
						in = "\n\t\trequires reads(" + m.Signature().Params().At(1).Name() + ")"
						ens = "\n\t\tensures err != nil || owns(result)"
					case "Get", "List":
						ens = "\n\t\tensures err != nil || owns(result)"
					case "Patch":
						in = "\n\t\trequires reads(data)"
						ens = "\n\t\tensures err != nil || owns(result)"
					case "Watch":
						ens = "\n\t\tensures err != nil || result != nil"
					case "Delete", "DeleteCollection":
					default:
						rest = true
						continue
					}
					if !m.Exported() {
						rest = true
						continue
					}
					fmt.Fprintf(&body, "\t%s%s%s%s\n", m.Name(), sig, in, ens)
				}
				if i.NumMethods() == 0 || body.Len() == 0 {
					continue
				}
				_ = rest
				body.WriteString("\t...\n") // some versions have more
				fmt.Fprintf(&out, "\ntrusted type %s.%s interface {\n%s}\n", version, name, body.String())
			}
		}
		fmt.Fprintf(&out, "\ntrusted type %s.%s interface {\n", version, client)
		for _, n := range getters {
			fmt.Fprintf(&out, "\t%s.%s\n", version, n)
		}
		out.WriteString("\t...\n}\n")
		write("k8s.io/client-go/kubernetes/typed/"+g, out.String())
		fmt.Fprintf(&allImports, "\t%s \"k8s.io/client-go/kubernetes/typed/%s\"\n", api, g)
		fmt.Fprintf(&all, "\t%s() %s.%s\n\t\tensures result != nil\n", strings.TrimSuffix(client, "Interface"), api, client)

		listers := load("k8s.io/client-go/listers/" + g)
		out.Reset()
		fmt.Fprintf(&out, "package %s\n\n%s\nimport (\n\t%s \"k8s.io/api/%s\"\n\t\"k8s.io/apimachinery/pkg/labels\"\n\t%s \"k8s.io/client-go/listers/%s\"\n)\n\n// What a lister gives is in the cache, and others read it at the same time.\n", version, note, api, g, version, g)
		for _, name := range listers.Scope().Names() {
			i, ok := listers.Scope().Lookup(name).Type().Underlying().(*types.Interface)
			if !ok || !strings.HasSuffix(name, "Lister") || i.NumMethods() == 0 {
				continue
			}
			var body strings.Builder
			for k := range i.NumMethods() {
				m := i.Method(k)
				res := m.Signature().Results()
				switch {
				case m.Name() == "List":
					elem := types.TypeString(res.At(0).Type().(*types.Slice).Elem(), own)
					fmt.Fprintf(&body, "\tList(selector labels.Selector) (ret []%s, err error)\n\t\trequires selector != nil\n\t\tensures err != nil || every(ret, func(i int, x %s) bool { return x != nil && frozen(x) })\n", elem, elem)
				case m.Name() == "Get" && res.Len() == 2:
					fmt.Fprintf(&body, "\tGet(name string) (%s, error)\n\t\tensures err != nil || frozen(result)\n", types.TypeString(res.At(0).Type(), own))
				case res.Len() == 1 && m.Signature().Params().Len() == 1:
					if n, ok := res.At(0).Type().(*types.Named); ok && n.Obj().Pkg() == listers {
						fmt.Fprintf(&body, "\t%s(namespace string) %s.%s\n\t\tensures result != nil\n", m.Name(), version, n.Obj().Name())
					}
				}
			}
			body.WriteString("\t...\n")
			fmt.Fprintf(&out, "trusted type %s.%s interface {\n%s}\n", version, name, body.String())
		}
		write("k8s.io/client-go/listers/"+g, out.String())

		informers := load("k8s.io/client-go/informers/" + g)
		out.Reset()
		fmt.Fprintf(&out, "package %s\n\n%s\nimport (\n\t%s \"k8s.io/client-go/informers/%s\"\n\tlisters%s \"k8s.io/client-go/listers/%s\"\n\t\"k8s.io/client-go/tools/cache\"\n)\n", version, note, version, g, api, g)
		var list strings.Builder
		for _, name := range informers.Scope().Names() {
			i, ok := informers.Scope().Lookup(name).Type().Underlying().(*types.Interface)
			if !ok || !strings.HasSuffix(name, "Informer") {
				continue
			}
			more := ""
			if i.NumMethods() > 2 {
				more = "\t...\n"
			}
			for k := range i.NumMethods() {
				if m := i.Method(k); m.Name() == "Lister" {
					fmt.Fprintf(&out, "\ntrusted type %s.%s interface {\n\tInformer() cache.SharedIndexInformer\n\t\tensures result != nil\n\tLister() listers%s.%s\n\t\tensures result != nil\n%s}\n", version, name, api, m.Signature().Results().At(0).Type().(*types.Named).Obj().Name(), more)
				}
			}
		}
		each := informers.Scope().Lookup("Interface").Type().Underlying().(*types.Interface)
		for k := range each.NumMethods() {
			m := each.Method(k)
			fmt.Fprintf(&list, "\t%s() %s.%s\n\t\tensures result != nil\n", m.Name(), version, m.Signature().Results().At(0).Type().(*types.Named).Obj().Name())
		}
		fmt.Fprintf(&out, "\ntrusted type %s.Interface interface {\n%s}\n", version, list.String())
		write("k8s.io/client-go/informers/"+g, out.String())
		versions[group] = append(versions[group], version)
	}
	var factory, imports strings.Builder
	for _, group := range slices.Sorted(maps.Keys(versions)) {
		var in, list strings.Builder
		for _, v := range versions[group] {
			fmt.Fprintf(&in, "\t\"k8s.io/client-go/informers/%s/%s\"\n", group, v)
			fmt.Fprintf(&list, "\t%s() %s.Interface\n\t\tensures result != nil\n", strings.ToUpper(v), v)
		}
		write("k8s.io/client-go/informers/"+group, fmt.Sprintf("package %s\n\n%s\nimport (\n\t\"k8s.io/client-go/informers/%s\"\n%s)\n\ntrusted type %s.Interface interface {\n%s\t...\n}\n", group, note, group, in.String(), group, list.String()))
		fmt.Fprintf(&imports, "\t\"k8s.io/client-go/informers/%s\"\n", group)
		fmt.Fprintf(&factory, "\t%s() %s.Interface\n\t\tensures result != nil\n", strings.ToUpper(group[:1])+group[1:], group)
	}
	write("k8s.io/client-go/informers", "package informers\n\n"+note+"\nimport (\n\t\"context\"\n\t\"k8s.io/client-go/informers\"\n"+imports.String()+"\t\"k8s.io/client-go/kubernetes\"\n\t\"time\"\n)\n\n"+`// Start gives the goroutines that fill the cache something that says when to stop, and comes
// back at once.
trusted type informers.SharedInformerFactory interface {
	Start(stopCh <-chan struct{})
		requires ends(stopCh)
	StartWithContext(ctx context.Context)
		requires ends(ctx)
	Shutdown()
`+factory.String()+`	...
}
trusted func informers.NewSharedInformerFactory(client kubernetes.Interface, defaultResync time.Duration) informers.SharedInformerFactory
	requires client != nil
	ensures result != nil
trusted func informers.WithNamespace(namespace string) informers.SharedInformerOption
trusted func informers.NewSharedInformerFactoryWithOptions(client kubernetes.Interface, defaultResync time.Duration, options ...informers.SharedInformerOption) informers.SharedInformerFactory
	requires client != nil
	ensures result != nil
`)
	write("k8s.io/client-go/kubernetes", "package kubernetes\n\n"+note+"\nimport (\n\t\"k8s.io/client-go/kubernetes\"\n"+allImports.String()+"\t\"k8s.io/client-go/rest\"\n)\n\ntrusted type kubernetes.Interface interface {\n"+all.String()+"\t...\n}\ntrusted type kubernetes.Clientset shared\ntrusted func kubernetes.NewForConfig(c *rest.Config) (*kubernetes.Clientset, error)\n\trequires c != nil\n\tensures err != nil || result != nil\n")
}
