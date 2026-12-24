package shop

import "testing"

func TestReceipt(t *testing.T) {
	if got := Receipt(3, 4, 5); got != "basket of 12" {
		t.Error(got)
	}
	if Receipt(5, 3, 4) != Receipt(3, 4, 5) {
		t.Error("the order matters")
	}
	if First(nil) != 0 || First([]int{7, 8}) != 7 {
		t.Error("wrong first price")
	}
}
