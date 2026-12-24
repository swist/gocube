package shop

//go:generate go run gocube build .

// Receipt is in an ordinary Go file, and uses the checked code like any other.
func Receipt(prices ...int) string {
	return FromSlice(prices).String()
}
