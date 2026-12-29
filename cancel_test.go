package main

import (
	"strings"
	"testing"
)

const cancelling = `package main
import ("context"; "sync")
trusted type context.Context
trusted type context.CancelFunc
trusted func context.Background() context.Context
trusted func context.WithCancel(parent context.Context) (ctx context.Context, cancel context.CancelFunc) ensures owns(cancel) && (!ends(cancel) || ends(ctx)) && (!ends(parent) || ends(ctx))
trusted func (ctx context.Context) Err() error ensures err != nil || !ended(ctx)
trusted pure func (ctx context.Context) Done() <-chan struct{} ensures !ends(ctx) || ends(result)
trusted func soon(ctx context.Context) context.Context ensures ends(result)
trusted func ready() bool
trusted func step()
checked func Poll(ctx context.Context) { for until ended(ctx) { if err := ctx.Err(); err != nil { return }; step() } }
pure type S struct { ctx context.Context; n int }
checked func (s *S) Run() preserves owns(s) ensures s.ctx == old(s.ctx) {
	for until ended(s.ctx) invariant s.ctx == old(s.ctx) { if err := s.ctx.Err(); err != nil { return }; s.n++ } }
checked func Feed(ctx context.Context, out chan<- int) requires owns(out) {
	defer close(out)
	for { select { case out <- 1: case <-ctx.Done(): return } } }
checked func Later(stop context.CancelFunc) requires owns(stop) { step(); stop() }
checked func Perhaps(stop context.CancelFunc) requires owns(stop) { if ready() { stop() } }
pure type Job struct { ctx context.Context; stop context.CancelFunc } requires owns(stop) && (!ends(stop) || ends(ctx))
checked func Stop(j *Job) requires owns(j) { j.stop() }
checked func Both() { var wg sync.WaitGroup; wg.Go(func() { step() }); wg.Wait() }
func ready() bool { return true }
func step() {}
trusted func made() *S ensures owns(result)
func made() *S { return nil }
func soon(ctx context.Context) context.Context { return ctx }
`

const newCtx = `ctx, cancel := context.WithCancel(context.Background()); `

func TestCancel(t *testing.T) {
	for name, src := range map[string]string{
		"then wait":              `checked func F(p context.Context) { ctx, cancel := context.WithCancel(p); var wg sync.WaitGroup; wg.Go(func() { Poll(ctx) }); step(); cancel(); wg.Wait() }`,
		"defer":                  `checked func F() { NEW defer cancel(); go Poll(ctx); go func() { <-ctx.Done() }(); step() }`,
		"before":                 `checked func F() { NEW cancel(); Poll(ctx); <-ctx.Done() }`,
		"a goroutine does":       `checked func F() { NEW go func() { step(); cancel() }(); Poll(ctx) }`,
		"twice":                  `checked func F() { NEW defer cancel(); go func() { if ready() { cancel() } }(); go Poll(ctx); if ready() { cancel() }; cancel() }`,
		"handed over":            `checked func F() { NEW go Later(cancel); <-ctx.Done() }`,
		"handed over in a func":  `checked func F() { NEW go func() { Later(cancel) }(); Poll(ctx) }`,
		"in a struct":            `checked func F() { NEW defer cancel(); s := &S{ctx, 0}; go s.Run() }`,
		"both in a struct":       `checked func F() { NEW j := &Job{ctx, cancel}; go Poll(ctx); Stop(j) }`,
		"child":                  `checked func F() { NEW defer cancel(); child, stop := context.WithCancel(ctx); go Poll(child); go func() { if ready() { stop() } }() }`,
		"child of a parameter":   `checked func G(ctx context.Context) { child, stop := context.WithCancel(ctx); Poll(child); stop() }; checked func F() { NEW defer cancel(); go G(ctx) }`,
		"child ends itself":      `checked func G(ctx context.Context) { child, stop := context.WithCancel(ctx); defer stop(); go Poll(child) }; checked func F() { G(context.Background()) }`,
		"child of one that ends": `checked func F() { ctx, cancel := context.WithCancel(soon(context.Background())); Poll(ctx); cancel() }`,
		"one that ends":          `checked func F() { Poll(soon(context.Background())); s := &S{soon(context.Background()), 0}; s.Run() }`,
		"workers":                `checked func F(n int) { NEW var wg sync.WaitGroup; for range n { wg.Go(func() { Poll(ctx); cancel() }) }; cancel(); wg.Wait() }`,
		"returned":               `checked func New() (ctx context.Context, cancel context.CancelFunc) ensures owns(cancel) && (!ends(cancel) || ends(ctx)) { c, stop := context.WithCancel(context.Background()); return c, stop }; checked func F() { ctx, cancel := New(); go Poll(ctx); cancel() }`,
		"stop a sender":          `checked func F() int { NEW defer cancel(); out := make(chan int); go Feed(ctx, out); return <-out }`,
		"in a loop":              `checked func F(n int) { for range n { NEW go Poll(ctx); cancel() } }`,
		"on the way out":         `checked func F(in <-chan int) { NEW go Poll(ctx); for { x, ok := <-in; if !ok || x == 0 { cancel(); return } } }`,
		"in a struct, says so": `trusted func good() *S ensures owns(result) && ends(result.ctx)
func good() *S { return nil }
checked func F() { s := good(); s.Run() }`,
		"nobody waits":        `checked func F() { NEW step() }`,
		"with a done channel": `checked func F() { NEW defer cancel(); done := make(chan struct{}); go func() { Poll(ctx); close(done) }(); step() }`,
		"without the duty":    `checked func F(stop context.CancelFunc) requires stop != nil { stop() }`,
	} {
		src = cancelling + strings.ReplaceAll(src, "NEW ", newCtx)
		if err := goCheck(src); err != nil && !unused(err) {
			t.Errorf("%s: %v", name, err)
		}
	}
	for name, c := range map[string][2]string{
		"not always":              {`checked func F() { NEW go Poll(ctx); if ready() { return }; cancel() }`, "without calling the cancel func"},
		"thrown away":             {`checked func F() { ctx, _ := context.WithCancel(context.Background()); go Poll(ctx) }`, "without calling the cancel func"},
		"too late":                {`checked func F() { NEW defer cancel(); Poll(ctx) }`, "possible deadlock"},
		"too late, group":         {`checked func F() { NEW defer cancel(); var wg sync.WaitGroup; wg.Go(func() { Poll(ctx) }); wg.Wait() }`, "possible deadlock"},
		"too late, receive":       {`checked func F() { NEW <-ctx.Done(); cancel() }`, "possible deadlock"},
		"never ends":              {`checked func F() { Poll(context.Background()) }`, "nothing says who surely ends it"},
		"never ends, received":    {`checked func F() { ctx := context.Background(); <-ctx.Done() }`, "nothing says who surely ends it"},
		"a goroutine may":         {`checked func F() { NEW go func() { if ready() { cancel() } }(); Poll(ctx) }`, "possible deadlock|without calling"},
		"a goroutine, stuck":      {`checked func F() { NEW go func() { <-ctx.Done(); cancel() }(); Poll(ctx) }`, "possible deadlock"},
		"handed over, maybe":      {`checked func F() { NEW go Perhaps(cancel); <-ctx.Done() }`, "without calling the cancel func"},
		"without the duty":        {`checked func F(stop context.CancelFunc) { stop() }`, "isn't nil"},
		"duty twice":              {`checked func F() { NEW Later(cancel); Later(cancel) }`, "called already"},
		"in a struct, too late":   {`checked func F() { NEW s := &S{ctx, 0}; s.Run(); cancel() }`, "possible deadlock"},
		"in a struct, never":      {`checked func F() { s := &S{context.Background(), 0}; go s.Run() }`, "nothing says who surely ends it"},
		"put in a struct":         {`checked func F() { NEW defer cancel(); s := &S{ctx, 0}; s.ctx = context.Background(); go s.Run() }`, "nothing says who surely ends it"},
		"in a struct by others":   {`checked func Make(ctx context.Context) *S ensures owns(result) { return &S{ctx, 0} }; checked func F() { s := Make(context.Background()); s.Run() }`, "nothing says who surely ends it"},
		"in a struct, trusted":    {`checked func F() { s := made(); s.Run() }`, "nothing says who surely ends it"},
		"in a loop, not always":   {`checked func F(n int) { for i := range n { NEW go Poll(ctx); if i == 3 { continue }; cancel() } }`, "without calling the cancel func"},
		"drained for ever":        {`checked func F() { NEW out := make(chan int); b := make(chan int); go Feed(ctx, out); go func() { for range out { }; close(b) }(); <-b; cancel() }`, "possible deadlock"},
		"requires that it ends":   {`checked func G(ctx context.Context) requires ends(ctx) { Poll(ctx) }; checked func F() { NEW go G(ctx); cancel() }`, "leave it out"},
		"both in a struct, never": {`checked func Drop(j *Job) requires owns(j) { }; checked func F() { NEW j := &Job{ctx, cancel}; go Poll(ctx); Drop(j) }`, "without calling the cancel func"},
		"child of a parameter":    {`checked func G(ctx context.Context) { child, stop := context.WithCancel(ctx); Poll(child); stop() }; checked func F() { G(context.Background()) }`, "possible deadlock|nothing says"},
		"workers, maybe none":     {`checked func F(n int) { NEW for range n { go func() { cancel() }() }; <-ctx.Done() }`, "possible deadlock|without calling"},
		"maybe no round":          {`checked func F(n int) { NEW for range n { cancel() }; <-ctx.Done() }`, "possible deadlock|without calling"},
		"returned without":        {`checked func New() context.Context { c, _ := context.WithCancel(context.Background()); return c }; checked func F() { go Poll(New()) }`, "without calling the cancel func"},
		"returned, dropped":       {`checked func New() (ctx context.Context, cancel context.CancelFunc) ensures owns(cancel) && (!ends(cancel) || ends(ctx)) { c, stop := context.WithCancel(context.Background()); return c, stop }; checked func F() { ctx, cancel := New(); go Poll(ctx) }`, "without calling the cancel func"},
		"stop a sender, maybe":    {`checked func F() int { NEW out := make(chan int); go Feed(ctx, out); x := <-out; if x == 0 { cancel() }; return x }`, "without calling the cancel func|maybe nobody does"},
		"other one":               {`checked func F() { NEW ctx2, cancel2 := context.WithCancel(context.Background()); defer cancel(); go Poll(ctx); go Poll(ctx2) }`, "without calling the cancel func"},
		"each waits for another":  {`checked func F() { NEW ctx2, cancel2 := context.WithCancel(context.Background()); go func() { <-ctx.Done(); cancel2() }(); <-ctx2.Done(); cancel() }`, "possible deadlock"},
		"another in the loop":     {`checked func F() { NEW go Poll(ctx); for ready() { ctx, cancel = context.WithCancel(context.Background()) }; cancel() }`, ""},
	} {
		src := cancelling + strings.ReplaceAll(c[0], "NEW ", newCtx)
		err := goCheck(src)
		if err == nil || unused(err) {
			t.Errorf("%s: accepted", name)
			continue
		}
		ok := false
		for _, want := range strings.Split(c[1], "|") {
			ok = ok || strings.Contains(err.Error(), want)
		}
		if !ok {
			t.Errorf("%s: want %q, got: %v", name, c[1], err)
		} else {
			t.Logf("refused %s: %v", name, err)
		}
	}
}
