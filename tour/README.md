# The Tour of Go, checked

These are the programs of [A Tour of Go](https://go.dev/tour), with `checked` before every func, and `pure` before every type and package variable. `gocube check` accepts them. That means that they don't panic, race or hang, and that their loops end. Only what these files need to be accepted was changed:

| Program | Change | Why |
|---|---|---|
| `flowcontrol-for-continued`, `flowcontrol-for-is-gos-while` | `invariant 0 < sum` | `sum += sum` only gets closer to 1000 if `sum` isn't 0 |
| `moretypes-function-values` | `float64(x*x)` | without that, Go may round differently on each machine |
| `methods-methods-pointers` and others with `v *Vertex` | `preserves owns(v)` or `requires reads(v)` | who may change `v`, and who only looks |
| `moretypes-function-closures`, `solutions-fib` | `ensures owns(result)` | the func that comes back has a variable of its own |
| `methods-interface-values` and others with `t *T` in an interface | `requires reads(t)`, or `requires t == nil || reads(t)` | the method looks at its struct, and may have to deal with nil |
| `methods-reader` | `for decreases r.Len()` | a `Read` could give 0 bytes for ever |
| `solutions-readers`, `solutions-rot13`, `solutions-http` | contracts for `Read` and `ServeHTTP`, and `requires` on the struct with an `io.Reader` | they have to keep what the interface says |
| `solutions-slices` | `requires 0 <= dx && 0 <= dy` | `make` panics if the size is negative |
| `solutions-loops`, `solutions-errors` | stop after 100 rounds | it isn't proved that Newton's method always settles |
| `concurrency-channels` | `owed` in the contract of `sum`, `promise owed(c) == 2` | how many values come, so that receiving two doesn't hang |
| `concurrency-range-and-close` | `requires owns(c)` | only the owner may close a channel |
| `concurrency-select` | contracts for `quit`, `promise owed(quit) == 1` | the loop ends because one value comes on `quit` |
| `concurrency-mutex-counter` | `requires shared(c)`, and `v != nil` on the struct | several goroutines use it, and a write to a nil map panics |
| `solutions-binarytrees_quit` | who may read the trees, send and close | `Walk` closes the channel, and `walkImpl` only sends |
| `solutions-webcrawler` | the promise and invariants for `done`, and `requires fetcher != nil` | each child sends once |
| `solutions-webcrawler` | the struct with the lock has a name, `main` locks it too, and the results aren't pointers | gocube has no unnamed structs, nor maps of pointers in a package variable. The lock isn't needed there, but the checker can't tell |

The Tour has 94 programs, not counting the empty exercises. 89 of them are here. Five never will be. `flowcontrol-forever` never ends, `methods-nil-interface-values` and `methods-type-assertions` panic, and `methods-interfaces` doesn't compile, all on purpose. In `solutions-binarytrees`, two goroutines are left waiting for ever if the trees differ. The Tour's own `solutions-binarytrees_quit` fixes that.

The programs are copyright The Go Authors, under the licence in [LICENSE](LICENSE).
