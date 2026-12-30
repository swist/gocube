package pool

import "testing"

func TestWatch(t *testing.T) {
	at := func(have int, moved bool) Pool { return Pool{Want: 3, Have: have, Moved: moved} }
	for name, c := range map[string]struct {
		log   []Seen
		still int
		wrong string
	}{
		"it gets there": {[]Seen{{at(1, false), Scales(at(2, true))}, {at(2, true), Finishes(true)}, {at(2, false), Scales(at(3, true))}, {at(3, true), Finishes(true)}, {at(3, false), Nothing()}, {at(3, false), Nothing()}}, 0, ""},
		// The server said yes, and then a machine went away. The proof assumes that nobody does that.
		"a machine is lost": {[]Seen{{at(1, false), Scales(at(2, true))}, {at(2, true), Nothing()}, {at(1, true), Finishes(true)}, {at(1, false), Nothing()}}, 1, "event 1: there were 2 steps left, and then 3"},
		// Every run fails. That's allowed, but the proof assumes that it doesn't go on for ever.
		"no good run":        {[]Seen{{at(1, false), Finishes(false)}, {at(1, false), Finishes(false)}, {at(1, false), Finishes(false)}, {at(1, false), Nothing()}}, 3, ""},
		"others start again": {[]Seen{{at(3, false), Others(at(0, false))}, {at(0, false), Nothing()}, {at(0, false), Nothing()}}, 1, ""},
	} {
		still, err := Watch(c.log)
		if got := ""; err != nil && err.Error() != c.wrong || err == nil && got != c.wrong || still != c.still {
			t.Errorf("%s: %d, %v", name, still, err)
		}
	}
}

// TestReconcile runs the controller against the server in server.go.
func TestReconcile(t *testing.T) {
	a := &API{Now: Pool{Want: 7, Have: 2}}
	for run := range 5 {
		if settled(a.Now) {
			t.Fatalf("there after %d runs", run)
		}
		if err := Reconcile(a); err != nil {
			t.Fatal(err)
		}
	}
	if !settled(a.Now) {
		t.Fatal(a.Now)
	}
}
