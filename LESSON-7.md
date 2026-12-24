# Lesson 7: .cube files in a normal Go package

Put `basket.cube` next to your `.go` files. `gocube build` checks it and writes `basket.go`. From then on `go build`, `go test` and everyone who imports the package see ordinary Go.

`shop/` is a working example:

```
shop/
  bag.cube          data Bag, and plain Go that fills one
  basket.cube       Total, a proof about it, PriceAt, First
  bag.go            generated
  basket.go         generated
  receipt.go        ordinary Go that calls Total through String
  receipt_test.go   an ordinary test
```

## Try it

In the folder with the checker:

```sh
go install .             # puts gocube in Go's bin folder
gocube build ./shop
go test ./shop
```

In your own module it's the same: write a `.cube` file, then run `gocube build ./...`.

Commit the generated files, so that people without `gocube` can build your code. In CI, run this:

```sh
gocube verify ./...      # checks the proofs, and that the generated Go is current
go test ./...
```

With `//go:generate gocube build .` in one of your `.go` files, `go generate` works too.

## What you can rely on

- **Files see each other.** All `.cube` files of a package are checked together. `basket.cube` uses `Bag` from `bag.cube`.
- **Line numbers are yours.** Compiler errors and panics point at the `.cube` file:

  ```
  shop/basket.cube:39:23: cannot use "x" (untyped string constant) as int value in return statement
  ```

- **Your files are safe.** `gocube` only replaces a `.go` file that it generated. If a proof fails, the old Go stays as it was.
- **Nobody can change the meaning of `int`.** Go lets another file in the package write `type int string`. The proofs would then be about something else, so the checker refuses.

## Limits

- Checked code can call checked code from the same package. For anything else, such as your `.go` files and other packages, you first have to say what you believe about it: see `trusted` in [lesson 13](LESSON-13.md). The plain Go part of a `.cube` file can call anything.
- Plain Go isn't held to `requires`. If `receipt.go` calls `PriceAt(nil, 2)`, it panics. `First` checks for itself, so it's safe from anywhere.
- Types and pure funcs can't use each other in a circle. Checked funcs can.
- Build tags don't work in `.cube` files, except `//go:build ignore`. A file that starts with it stands on its own, like the ones in `examples/`.
- `go test -cover` gives percentages, but `go tool cover -html` can't read `.cube` files.

## How it works

It's mostly `pkg.go`. It puts the files in order, joins them with a `//line` comment in front of each, checks the result as one file, and splits the output again. Go's own scanner understands `//line`, so positions come out right without extra work.

## Next

[Lesson 8](LESSON-8.md): colours and errors in your editor.
