package stock

import (
	"slices"
	"sync"
	"testing"
)

func TestStock(t *testing.T) {
	s := New()
	var wg sync.WaitGroup
	for range 100 {
		wg.Go(func() {
			if err := s.Add("tea", 2); err != nil {
				t.Error(err)
			}
			if err := s.Take("tea", 1); err != nil {
				t.Error(err)
			}
			s.Low(10)
		})
	}
	wg.Wait()
	if n := s.Count("tea"); n != 100 {
		t.Errorf("there are %d", n)
	}
	if err := s.Take("tea", 101); err == nil {
		t.Error("took more than there are")
	}
	if err := s.Add("milk", 3); err != nil {
		t.Error(err)
	}
	if low := s.Low(10); !slices.Equal(low, []string{"milk"}) {
		t.Errorf("low on %v", low)
	}
	if err := s.Take("milk", 3); err != nil || s.Count("milk") != 0 {
		t.Error("milk isn't gone", err)
	}
}

func TestShelf(t *testing.T) {
	for _, hash := range []uint32{0, 1, 1 << 31, 1<<32 - 1} {
		if _, err := Shelf([]string{"a", "b", "c"}, hash); err != nil {
			t.Error(err)
		}
	}
	if _, err := Shelf(nil, 1); err == nil {
		t.Error("expected an error")
	}
}
