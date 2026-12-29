# The Tour of Go, checked

These are the programs of [A Tour of Go](https://go.dev/tour), with `checked` before every func, and `pure` before every type and package variable. `gocube check` accepts them. That means that they don't panic, race or hang, and that their loops end. Only what these files need to be accepted was changed:

| Program | Change | Why |
|---|---|---|
| `flowcontrol-for-continued`, `flowcontrol-for-is-gos-while` | `invariant 0 < sum` | `sum += sum` only gets closer to 1000 if `sum` isn't 0 |
| `moretypes-function-values` | `float64(x*x)` | without that, Go may round differently on each machine |
| `methods-methods-pointers` and others with `v *Vertex` | `preserves owns(v)` or `requires reads(v)` | who may change `v`, and who only looks |
| `moretypes-function-closures`, `solutions-fib` | `ensures owns(result)` | the func that comes back has a variable of its own |
| `solutions-slices` | `requires 0 <= dx && 0 <= dy` | `make` panics if the size is negative |
| `solutions-loops` | stop after 100 rounds | it isn't proved that Newton's method always settles |

The Tour has 94 programs, not counting the empty exercises. The others aren't accepted yet.

The programs are copyright The Go Authors, under the licence in [LICENSE](LICENSE).
