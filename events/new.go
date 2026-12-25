package events

import "fmt"

// New makes an empty log. This file is ordinary Go, which nobody checks: it may do
// what it likes, as long as it only uses what the checked files give it.
func New(options ...func(*Options)) (*Log, error) {
	o := Options{MaxSize: 1024}
	for _, set := range options {
		set(&o)
	}
	if o.MaxSize < 0 {
		return nil, fmt.Errorf("max size %d is negative", o.MaxSize)
	}
	return newLog(o.MaxSize), nil
}

// Options can be changed by the arguments of New.
type Options struct {
	MaxSize int // of the data of one event
}
