# Lesson 46: does the code do what the paper says?

```sh
cd papers
gocube build ./...
```

Raft, LSM trees and copy-on-write B+trees come from papers and designs that say why they work. Go libraries implement them, and here and there they do something else. [`papers/`](papers) has the rules of these papers as contracts, and cut-down code of the libraries that has to keep them. Where it can't, gocube refuses it, and that's a place to look at.

## One word of difference

A follower in Raft gets new entries from the leader, and is told how far the leader has committed. Figure 2 of [the paper](https://raft.github.io/raft.pdf) says how far the follower may commit then: up to what the leader says, but not past the last new entry. This is hashicorp/raft:

```go
idx := min(a.LeaderCommitIndex, r.getLastIndex())
```

`getLastIndex` is the follower's own last entry. That can be an old one from another leader that nobody ever committed:

```
leader    a1  b1  x2        committed: 3
follower  a1  b1  s1        s is left over from term 1
message   "after b1: nothing new. I have committed 3."
```

The paper says `min(3, 2)`. The library says `min(3, 3)`, and the follower applies `s`. This is known, as [issue 733](https://github.com/hashicorp/raft/issues/733).

The contract doesn't repeat the rule. It says what the rule is for:

```go
ensures safe(r.logs, leader, r.commitIndex)
```

So everything up to `commitIndex` is what the leader has there. `leader` is the whole log of the leader. The follower never sees it, so it's an argument that's only there for the proof. The code of etcd-io/raft passes. The code of hashicorp/raft passes if you change that one line.

What the proof may assume is the Log Matching property, which the paper proves for the system as a whole:

```go
proof agrees(log, leader []Entry, upTo int) bool {
	return 0 <= upTo && upTo <= len(log) && upTo <= len(leader) &&
		every(log, func(i int, e Entry) bool { return i >= upTo || e == leader[i] }) &&
		every(log, func(i int, e Entry) bool { return i < upTo || i >= len(leader) || e.Term != leader[i].Term })
}
```

The paper says it with two quantifiers: if two entries have the same term at the same place, then everything before them is the same. Here `upTo` is where the two logs part. That's the same fact with a witness, so it needs only one `every` at a time.

## The theory: a step is a step, or nothing

To show that a program does what a model does, you don't compare the two line by line. You need three things:

1. A function from what the program has to what the model has. This is the refinement map from [lesson 33](LESSON-33.md).
2. The model starts where the program starts.
3. Whenever the program does something, the model does one of its steps, or stands still.

```lean
structure Refines (C A : Type) (stepC : C → C → Prop) (stepA : A → A → Prop) where
  abs  : C → A
  step : ∀ c c', stepC c c' → stepA (abs c) (abs c') ∨ abs c = abs c'
```

Then whatever holds at all times in the model holds in the program.

What is "something" in the third point? That's where the next mistake hides. If others can see a state, it has to fit the model. On a disk, a power cut shows every state between two writes.

## A vote is two writes

A server in Raft votes once per term. The paper has one variable for that, `votedFor`. hashicorp/raft has two things on disk, the term of the last vote and who got it. So the map is:

```go
pure func votedFor(d Disk) int {
	if d.VoteTerm == d.Term {
		return d.VoteFor
	}
	return 0
}
```

The library writes the term first, and then the candidate:

```
                          VoteTerm  VoteFor   votedFor
before                    4         old       nobody
after the first write     5         old       old        nobody asked for that
after the second write    5         new       new
```

In the middle there's a vote for `old` in term 5 that never happened. After a crash there, `old` gets a yes without a look at its log. This is [issue 746](https://github.com/hashicorp/raft/issues/746).

In `papers/vote`, every write requires that it's a step of the paper. So the first write is refused:

```
can't prove what Stable.SetVoteTerm requires
```

The other way round works. If you write the candidate first, `votedFor` still says nobody, because the term is an old one. The second write is then the vote. etcd-io/raft gives the application both at once, as one `HardState`.

## When fsync fails

Bolt began as a port of LMDB. Both have two meta pages that take turns, and the newest valid one says where the tree starts. If the fsync of a meta page fails, the program sees the new page, because it's in the page cache. But the disk may still have the old one.

The next transaction reuses pages that only old trees have. It counts from what it sees. So it writes over the tree that the disk still points to, and after a power cut there's no whole tree left.

LMDB knows that. It sets `MDB_FATAL_ERROR`, and then no later transaction can begin. bbolt returns the error and goes on. In `papers/meta`, LMDB's way passes. Without that flag, it's refused. bbolt has two issues about this, [1311](https://github.com/etcd-io/bbolt/issues/1311) and [1335](https://github.com/etcd-io/bbolt/issues/1335).

The refused contract is about the state after the error, and not about a wrong result. The transaction that failed has done nothing wrong yet. But it leaves something that the next one can't work with.

## The two that pass

- **When a leader may commit** (`papers/quorum`). The paper says that a majority has to have the entry, and that it's from the leader's own term. hashicorp/raft never looks at the term. It remembers where its own term starts, and that's enough.
- **What a compaction may drop** (`papers/compaction`). goleveldb drops old versions of a key, and sometimes a delete. The proof has one reader, with any key and any snapshot that's still open. It reads what goes in and what comes out, and gets the same answer.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| `requires votes(s.disk, next, ...)` on a write | each write is a step of the model | `stepA (abs c) (abs c')` | none |
| `votedFor(d)` | what the model sees in the program's state | `abs c` | a getter that is computed from other fields |
| an argument that's only for the proof | something that no part of the program has | an argument in `Prop`, or an erased one | `declare const leader: Entry[]` |

## What isn't proved

- **That Raft works.** Each proof is about one rule, and believes the rest of the paper. Log Matching is assumed, for example, and only shown to stay true for one message.
- **The libraries themselves.** These are short copies that I cut down by hand. Terms, messages and locks are numbers and arguments here. A mistake in something that I left out doesn't show.
- **Snapshots, new members, reads, and the goroutines around all this.** hashicorp/raft has more open issues there than in the rules above.
- **`model.cube`** in each package says what a disk or an fsync does. It's believed.

Correct code can be refused too. The last entry of the follower is a fine limit if nothing old can be left after the message. The library would have to show that, and the contract has no place for it.

## Does it work?

`TestPapers` changes the code in 22 places. Three of these are what the libraries really have. All but one have to be refused, and that one only swaps two numbers in a sum. Four put in an `assert 1 == 2`, to see that the contracts don't rule out everything.
