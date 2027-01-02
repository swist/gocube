package meta

// The checker doesn't look at this file.

func (f *File) writePages(tx int) error {
	f.whole = newest(f.whole, tx-1)
	return nil
}

func (f *File) writeMeta(tx int) error {
	if tx%2 == 0 {
		f.cached0, f.disk0 = tx, tx
	} else {
		f.cached1, f.disk1 = tx, tx
	}
	return nil
}
