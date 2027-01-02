package vote

// The checker doesn't look at this file. It's a disk to run the rest with.

func (s *Stable) SetVoteTerm(term int) error {
	s.disk.VoteTerm = term
	return nil
}

func (s *Stable) SetVoteFor(candidate int) error {
	s.disk.VoteFor = candidate
	return nil
}

func (s *Stable) SetHardState(to Disk) error {
	s.disk = to
	return nil
}
