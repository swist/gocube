package events

import (
	"context"
	"errors"
	"sync"
	"testing"
)

func TestLog(t *testing.T) {
	ctx := context.Background()
	l, err := New(func(o *Options) { o.MaxSize = 3 })
	if err != nil {
		t.Fatal(err)
	}
	data := []byte("one")
	n, err := l.Append(ctx, data)
	if err != nil {
		t.Fatal(err)
	}
	data[0] = 'x' // the log has a copy
	if e, err := l.Get(ctx, n); err != nil || string(e.Data) != "one" {
		t.Errorf("got %q, %v", e.Data, err)
	}
	if _, err := l.Append(ctx, []byte("four")); !errors.Is(err, ErrTooBig) {
		t.Errorf("got %v", err)
	}
	l.Forget()
	if _, err := l.Get(ctx, n); !errors.Is(err, ErrNotFound) {
		t.Errorf("got %v", err)
	}
	if n, err := l.Append(ctx, nil); err != nil || n != 1 {
		t.Errorf("got %d, %v", n, err)
	}
}

func TestLogTogether(t *testing.T) {
	l, _ := New()
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for range 100 {
				n, err := l.Append(context.Background(), []byte("x"))
				if err != nil {
					t.Error(err)
				}
				if _, err := l.Get(context.Background(), n); err != nil {
					t.Error(err)
				}
			}
		})
	}
	wg.Wait()
}
