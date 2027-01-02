package compaction

// The checker doesn't look at this file. It has tables in memory, to run the rest with.

var (
	input  []Record
	output []Record
)

func (in *Input) Next() (Record, bool) {
	if len(input) == 0 {
		return Record{}, false
	}
	r := input[0]
	input = input[1:]
	in.any, in.last, in.seen, in.left = true, r, look(in.seen, r, in.key, in.snap), len(input)
	return r, true
}

func (out *Output) append(r Record) {
	output = append(output, r)
	out.seen = look(out.seen, r, out.key, out.snap)
}

// Levels has the newest value of each key.
type Levels map[int]int

func (l Levels) older(key int) int            { return l[key] }
func (l Levels) baseLevelForKey(key int) bool { _, ok := l[key]; return !ok }
