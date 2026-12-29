# Lesson 23: interfaces, and who may use what is in them

```sh
go run . check examples/lesson23.cube
```

A func that takes an `io.Reader` doesn't know which method it calls. So the interface has to say what every one of them does, and whoever puts a type in it has to prove that. With this, embedded fields and constraints such as `comparable`, 81 of the 94 programs in [`tour/`](tour) pass.

## The contract goes in the interface

```go
pure type Store interface {
	Put(key string, n int) error
		preserves owns(self)
	Total() (n int)
		requires reads(self)
		ensures 0 <= n
}
```

`self` is the value that the method is called on. A call `s.Total()` may rely on `0 <= n`, and needs `s != nil`.

There's no `implements` to write. The first time that a `*Memory` is used as a `Store`, the checker looks at each method, and tells you if one of them does less than the interface says, or needs more:

```
P can't be used as io.Reader, because its method Read doesn't keep the contract of io.Reader.Read:
can't prove what is ensured here
    need  0 <= result of P.Read
```

Go's own `io.Reader` and `io.Writer` come with contracts. A `Read` that returns more than `len(p)` is refused, and callers don't have to check for it.

## Two kinds of interfaces

- **It says who has the memory**, as `Store` and `io.Reader` do with `owns(self)`. Then the interface is like a pointer: one func has it at a time, and may lend it.
- **It says nothing about memory**, as `error`, `any` and `fmt.Stringer`. Then everybody may copy it, keep it, and look at it at any time, in any goroutine. So what is in there must never change again.

That's why this is refused:

```go
pure type Refused struct { Key string; N int }
checked func (r *Refused) Error() string requires reads(r) { return "refused " + r.Key }
```
```go
e := &Refused{"a", 1}
var err error = e
e.N = 2
```
```
can't write to e any more: it was put in an interface on line 2, and whoever has that may look at it at any time
```

In turn, whoever gets the error may read it, without any contract:

```go
var r *Refused
if errors.As(err, &r) {
	return r.Key // it can't be nil, as Error needs reads(r), and nobody is writing to it
}
```

A pointer to a struct with a mutex may go in any interface, because its methods lock.

## What is in there?

`v, ok := x.(T)`, `x.(T)` and `switch v := x.(type)` work. Without `ok` you have to prove that it's a `T`, because it would panic. In each case of a switch the checker knows the type, and what follows from it.

A nil pointer in an interface isn't `nil`, which is a mistake that everybody makes once:

```go
var r *Refused
return r // as an error, this isn't nil
```
```
can't prove that this pointer isn't nil. In an interface, it wouldn't be equal to nil any more, which is a common mistake
```

If all methods of the type say that they can deal with nil (`requires r == nil || ...`), it's accepted.

## Memory that nobody changes any more

`frozen(p)` means that nobody ever writes to `*p` again, nor to what belongs to it. Everybody may have it, so there's nothing to give back. It's what is in an `error`, and it's how trees and lists work for now:

```go
pure type Tree[T cmp.Ordered] struct {
	Left  *Tree[T]
	Value T
	Right *Tree[T]
} requires (Left == nil || frozen(Left)) && (Right == nil || frozen(Right))
```

If `t` is frozen, so is all of the tree. You own a new node until you hand it out with `ensures frozen(result)`.

| gocube | Meaning | Closest in Lean | Closest in TypeScript |
|---|---|---|---|
| a contract in an interface | every type in it keeps this | a `structure` with fields for the proofs | none |
| `self` | what the method is called on | the instance | `this` |
| `owns(self)` | one func has it at a time | none | none |
| `frozen(p)` | nobody writes to it again | any value | `Readonly<T>`, if it went all the way down and nobody could cast it away |
| `x.(T)` | a proof is needed that it's a `T` | a cast along `h : α = β` | `x as T`, which isn't checked |
| `[T comparable]` | `==` on two `T` means that they are the same | `[DecidableEq α]` | none |
| `[T cmp.Ordered]` | `<` works | `[LT α] [DecidableRel (· < ·)]` | none |

## The price

### 1. What you have to write

- **A contract for each method of your interfaces** that promises or needs something. What you leave out, callers don't know.
- **`owns(self)` or nothing**: that decides whether values in it can change, and goes for all methods together.
- **`requires reads(r)` for a method such as `Error`**, if it has a pointer. Without it, the method can't look at its own fields.

### 2. Correct code is refused

- **A pointer that goes in an `error` or `any`, and is changed later.** Even if nobody looks at it again. That includes a `map[string]any` that you want to change values in.
- **Going from one kind of interface to the other**, such as an `io.Reader` in an `any`, or `x.(io.Reader)` on an `any`.
- **A nil pointer in an interface**, except as above.
- **A func in an interface**, and a value whose type is a type parameter.
- **A struct (not a pointer to one) in an interface, if its requires is about memory.**
- **`==` on two interfaces, if a type with a slice, a map, a func or a float goes in one somewhere in the package.** Go panics if both hold such a slice.
- **`fmt.Println(x)` for an interface, if a struct with a mutex goes in one.** It would be read without the lock. A method `String` helps.
- **`f = x.M`, if there's an `f` already and M changes x.** `f := x.M` works.
- **A float for a `[T comparable]`**, as a float can differ from itself. With `cmp.Ordered` it's fine, but then nothing can be proved about `<` in the generic func.
- **A struct that owns another one of its own type**, such as a list that you change in place. `frozen` works.

### 3. What isn't proved

- **That a value of a type that isn't in the package keeps the contract.** If an ordinary `.go` file puts something in your interface, nobody looks at it.
- **What a method does beyond its contract**, even if you know the type.

### 4. What is trusted

- **That `Error()` and `String()` always give the same text for the same value.**
- **The contracts for Go's library**, now also parts of `io`, `os`, `log`, `image`, `net/http` and more of `strings` and `errors`. The Go compiler compares their types with the real ones, and nobody checks the rest.
- **`trusted type pkg.T struct { ... }`** lists only the fields that you use. Then `==` on it is refused, because there may be more.

## Does it work?

`TestInterfacesRandom` writes random programs with interfaces, embedded structs and method values, runs them with Go, and asks for the result. In 75 programs it could prove 567 of 896 values, and never a wrong one. If I let the checker forget what a call did through an interface, or which type is in there, the test fails, as it should. While I wrote this it found several mistakes, among them two crashes.
