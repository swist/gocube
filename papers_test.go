package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestPapers puts mistakes into papers/. The ones that are marked real are what a library has.
func TestPapers(t *testing.T) {
	gocube := buildGocube(t)
	const (
		never   = "	assert 1 == 2\n"
		ends    = "what is ensured here"
		asserts = "can't prove this"
	)
	for _, e := range []struct{ name, pkg, file, from, to, want string }{
		{"as it is", "follower", "etcd.cube", "last = m.Prev + len(m.Entries)", "last = len(m.Entries) + m.Prev", ""},
		{"real: commit up to its own last entry", "follower", "hashicorp.cube", "least(a.Commit, a.Prev+len(a.Entries))", "least(a.Commit, len(r.logs))", ends},
		{"etcd with that mistake", "follower", "etcd.cube", "least(m.Commit, last)", "least(m.Commit, len(l.entries))", ends},
		{"no check of the term before", "follower", "etcd.cube", " || m.Prev > 0 && l.entries[m.Prev-1].Term != m.PrevTerm", "", "invariant"},
		{"keep a conflict", "follower", "etcd.cube", " || l.entries[at].Term != e.Term", "", "invariant"},
		{"the contract can hold", "follower", "etcd.cube", "	last = m.Prev", never + "	last = m.Prev", asserts},

		{"real: the term first", "vote", "hashicorp.cube", "	if err := s.SetVoteFor(candidate); err != nil {\n		return err\n	}\n	if err := s.SetVoteTerm(term); err != nil {", "	if err := s.SetVoteTerm(term); err != nil {\n		return err\n	}\n	if err := s.SetVoteFor(candidate); err != nil {", "what Stable.SetVoteTerm requires"},
		{"a second vote", "vote", "etcd.cube", "canVote := vote == m.From || vote == 0", "canVote := true", "what Stable.SetHardState requires"},
		{"for an old log", "vote", "etcd.cube", "if canVote && isUpToDate(m, lastIndex, lastTerm) {", "if canVote {", "what Stable.SetHardState requires"},
		{"only the index counts", "vote", "hashicorp.cube", "	if lastTerm > req.LastTerm {\n		return false\n	}\n", "", "persistVote requires"},
		{"the contract can hold", "vote", "hashicorp.cube", "	if lastTerm > req.LastTerm {", never + "	if lastTerm > req.LastTerm {", asserts},

		{"half is enough to win", "quorum", "quorum.cube", "2*forA > len(votes) && 2*forB > len(votes)", "2*forA >= len(votes) && 2*forB >= len(votes)", ends},
		{"commit an older term", "quorum", "quorum.cube", " && quorumMatchIndex >= c.startIndex", "", ends},
		{"half is enough to commit", "quorum", "quorum.cube", "quorumMatchIndex := matched[(len(matched)-1)/2]", "quorumMatchIndex := matched[len(matched)/2]", ends},

		{"drop what a snapshot needs", "compaction", "goleveldb.cube", "!newest && lastSeq <= minSeq", "!newest", "invariant"},
		{"drop a delete that hides something", "compaction", "goleveldb.cube", " && below.baseLevelForKey(lastKey)", "", "invariant"},
		{"drop a delete that is too new", "compaction", "goleveldb.cube", "r.Delete && r.Seq <= minSeq && ", "r.Delete && ", "invariant"},
		{"the contract can hold", "compaction", "goleveldb.cube", "	hasLast := false\n", never + "	hasLast := false\n", asserts},

		{"real: bbolt goes on after a failed fsync", "meta", "lmdb.cube", "		db.fatal = true\n", "", ends},
		{"go on although it's fatal", "meta", "lmdb.cube", "	if db.fatal {\n		return errFatal\n	}\n", "", "what File.writePages requires"},
		{"always the same slot", "meta", "lmdb.cube", "tx := last(db.file) + 1", "tx := last(db.file) + 2", "what File.writePages requires"},
		{"the contract can hold", "meta", "lmdb.cube", "	tx := last(db.file) + 1\n", "	tx := last(db.file) + 1\n" + never, asserts},
	} {
		t.Run(e.pkg+"/"+e.name, func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			if err := os.CopyFS(dir, os.DirFS(filepath.Join("papers", e.pkg))); err != nil {
				t.Fatal(err)
			}
			mod, _ := os.ReadFile("papers/go.mod")
			os.WriteFile(filepath.Join(dir, "go.mod"), mod, 0o644)
			src, err := os.ReadFile(filepath.Join(dir, e.file))
			if err != nil {
				t.Fatal(err)
			}
			if n := strings.Count(string(src), e.from); n != 1 {
				t.Fatalf("%q is there %d times", e.from, n)
			}
			os.WriteFile(filepath.Join(dir, e.file), []byte(strings.Replace(string(src), e.from, e.to, 1)), 0o644)
			cmd := exec.Command(gocube, "build", ".")
			cmd.Dir = dir
			out, err := cmd.CombinedOutput()
			if (err == nil) != (e.want == "") || !strings.Contains(string(out), e.want) {
				t.Errorf("want: %q\ngot: %.900s", e.want, out)
			}
		})
	}
}
