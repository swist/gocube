package main

import (
	"maps"
	"os"
	"regexp"
	"strings"
	"testing"
)

// countdownFor is countdown.cube for another package.
func countdownFor(t *testing.T, dir string) string {
	src, err := os.ReadFile(dir + "/countdown.cube")
	if err != nil {
		t.Fatal(err)
	}
	return string(regexp.MustCompile(`(?m)^package \w+$`).ReplaceAll(src, []byte("package p")))
}

// TestCountdownIsOne: a package can't use the proofs of another one yet, so each has a copy.
func TestCountdownIsOne(t *testing.T) {
	want := countdownFor(t, "pool")
	for _, dir := range []string{"controllers/website", "controllers/tenant", "controllers/bucket", "controllers/roles", "controllers/hosts"} {
		if countdownFor(t, dir) != want {
			t.Errorf("%s/countdown.cube isn't the same as pool/countdown.cube", dir)
		}
	}
}

// TestCountdownMistakes breaks the theorem, the model or the controller in one place each.
func TestCountdownMistakes(t *testing.T) {
	files := map[string]string{}
	for _, name := range []string{"countdown.cube", "model.cube", "time.cube", "controller.cube"} {
		src, err := os.ReadFile("pool/" + name)
		if err != nil {
			t.Fatal(err)
		}
		files[name] = string(src)
	}
	check := func(files map[string]string) error {
		var all []*source
		for name, src := range files {
			s := &source{path: name, src: []byte(src)}
			if err := s.scan(); err != nil {
				return err
			}
			all = append(all, s)
		}
		_, err := processPackage(".", all, nil)
		return err
	}
	if err := check(files); err != nil {
		t.Fatal(err)
	}
	for name, c := range map[string]struct{ file, from, to string }{
		"it may stand still":           {"countdown.cube", "(n == 0 || !acted || next < n)", "(n == 0 || !acted || next <= n)"},
		"it may go up":                 {"countdown.cube", "next <= n && (", "("},
		"it may go below zero":         {"countdown.cube", "0 <= n && 0 <= next && ", ""},
		"nothing has to come":          {"countdown.cube", "return was == 0 || now != was || acted", "return true"},
		"it's there at once":           {"countdown.cube", "\t\t\t\tFrom: t,\n", "\t\t\t\tFrom: Start(),\n"},
		"zero at the start":            {"countdown.cube", "\t\tFrom:  s.From,\n", "\t\tFrom:  Start(),\n"},
		"one room is enough":           {"countdown.cube", "RoomFor(Left(from))", "Start()"},
		"counting wraps":               {"countdown.cube", "\tif n < n+1 { // or it would wrap around\n\t\treturn n + 1\n\t}\n\treturn n\n", "\treturn n + 1\n"},
		"fair once":                    {"time.cube", "\t\tfair)\n", "\t\tfunc(t Moment) Sometime[func(u Moment) bool { return moves(steps(H.At(Later(t, from))), steps(H.At(Later(u, from))), acts(H.At(Later(u, from)), H.What(Later(u, from)))) }, t] { return fair(Start()) })\n"},
		"zero isn't settled":           {"time.cube", "\t\treturn far(p) + 1\n", "\t\treturn far(p)\n"},
		"always zero":                  {"time.cube", "\tif p.Moved {\n\t\treturn far(p) + 1\n\t}\n\treturn far(p)\n", "\treturn 0\n"},
		"every event helps":            {"time.cube", "bool { return isGood(e) }", "bool { return true }"},
		"a run may go away from it":    {"model.cube", "&& far(to) < far(p)", ""},
		"a good run may do nothing":    {"model.cube", "return !good || p.Moved || settled(p)", "return true"},
		"others are calm":              {"model.cube", "\tcase Others(to):\n\t\treturn false\n\t}\n}\n", "\tcase Others(to):\n\t\treturn true\n\t}\n}\n"},
		"it never forgets the request": {"model.cube", "Moved: false}", "Moved: p.Moved}"},
		"the wrong way":                {"controller.cube", "seen.Have+1", "seen.Have-1"},
		"it only adds":                 {"controller.cube", "\tif seen.Have > seen.Want {\n\t\treturn a.Scale(seen.Have, seen.Have-1)\n\t}\n", ""},
		"it adds too many":             {"controller.cube", "seen.Have+1", "seen.Have+2"},
	} {
		if !strings.Contains(files[c.file], c.from) {
			t.Errorf("%s: %q isn't there", name, c.from)
			continue
		}
		broken := maps.Clone(files)
		i := strings.LastIndex(files[c.file], c.from)
		broken[c.file] = files[c.file][:i] + c.to + files[c.file][i+len(c.from):]
		err := check(broken)
		if err == nil {
			t.Errorf("%s: accepted", name)
			continue
		}
		t.Logf("%s: %.200s", name, err)
	}
}
