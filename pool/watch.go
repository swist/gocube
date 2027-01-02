package pool

import "fmt"

// The checker doesn't look at this file.

// Seen is one line of a log: what there was, and what happened then.
type Seen struct {
	Now  Pool
	What Event
}

// Watch replays a log against the countdown that the proof is about. If a step doesn't follow it, then
// something that the proof assumes isn't true here. A log ends, so it can't show that a good run never
// comes. For that, Watch only says how many events ago the countdown last moved.
func Watch(log []Seen) (still int, err error) {
	for i := 0; i+1 < len(log); i++ {
		now, next := log[i], log[i+1]
		if !isCalm(now.What) {
			still = 0 // somebody else did something, and it starts again
			continue
		}
		n, m := steps(now.Now), steps(next.Now)
		if !Follows(n, acts(now.Now, now.What), m) {
			return still, fmt.Errorf("event %d: there were %d steps left, and then %d", i, n, m)
		}
		if still++; m < n || m == 0 {
			still = 0
		}
	}
	return still, nil
}
