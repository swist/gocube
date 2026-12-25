# Lesson 10: pointers, and who owns them

```sh
go run . check examples/lesson10.cube
go run . erase examples/lesson10.cube
```

Until now, nothing ever changed. This lesson adds pointers and assignment to fields, and proves that no two parts of a program can get in each other's way. It covers one goroutine at a time. The rule is the one that goroutines will need too.

## You can only touch what you own

```go
checked func Deposit(acc *Account, n int)
	preserves owns(acc)
	ensures acc.Balance == old(acc.Balance) + n
{
	acc.Balance += n
}
```

- **`checked func`** may change memory. A `pure func` still can't.
- **`owns(acc)`** is the right to use what `acc` points to. Only one part of the program can have it.
- **`preserves`** is a `requires` and an `ensures` in one: the caller hands it over, and gets it back.
- **`old(x)`** is `x` as it was when the function was called.

What you write in the contract decides who has the memory afterwards. Rust makes the same choices:

| Contract | Meaning | Closest in Rust | Closest in Lean | Closest in TypeScript |
|---|---|---|---|---|
| `preserves owns(p)` | borrow it, and maybe change it | `p: &mut T` | none, values don't change | none |
| `requires reads(p)` | borrow it, only to read | `p: &T` | any argument | `Readonly<T>`, but others can still change it |
| `requires owns(p)` | take it for good | `p: Box<T>` | none | none |
| `ensures owns(result)` | hand over something new | returns `Box<T>` | none | none |

Unlike in Rust, a contract can also say what the values are, as `ensures` does above.

## Owning isn't a fact

`0 <= n` is a fact, and you can use a fact as often as you like. Ownership gets used up:

```go
checked func Oops(acc *Account)
	requires owns(acc)
{
	total := Close(acc)     // requires owns(acc), and doesn't give it back
	same := acc
	same.Balance = total
}
```

```
26:2: can't prove that acc may be written to here
    holds  nothing
    Close took acc on line 24, and its ensures doesn't give it back
```

The other name, `same`, doesn't help. Ownership belongs to the memory and not to the variable.

That is also why this is refused, and needs no `from != to`:

```go
Move(acc, acc, 5)    // Move has: preserves owns(from) && owns(to)
```

```
can't prove what Move requires: owns(acc)
    the same call already uses acc, and what is owned can't be used twice
```

Inside `Move`, the same rule tells you that `from` and `to` are different. In papers, this `&&` between two things you own is written `∗`, and the subject is called separation logic.

## A struct keeps its promise

`Ring` has `requires 0 <= Next && Next < Size`. Each assignment to a field has to keep that true, also behind a pointer. So `xs[r.Next]` in `Pick` can't panic, however often `Advance` ran before.

## How it fits with the theory

The theory knows nothing about memory. That is on purpose, because a proof about something that changes could stop being true.

Read `owns.go`. The checker keeps a list next to the variables: what we hold, and the value it has right now. Such a value is an ordinary one, so pure funcs and the prover work on it as before. `acc.Balance += n` puts a new `Account` in the list. Everything that happens to ownership is one of two steps:

- **`take`** proves a contract and hands over what it owns.
- **`give`** assumes a contract and gets what it owns.

A call is a `take` of the `requires` and then a `give` of the `ensures`. [DESIGN-MEMORY.md](DESIGN-MEMORY.md) shows how goroutines, locks and channels are made of the same two.

As a test, 1,500 random programs full of aliases are run both here and by the checker, and they agree.

## Limits

- **One goroutine.** More come in [lesson 11](LESSON-11.md). Locks are in [lesson 12](LESSON-12.md). Channels aren't supported yet.
- **Ordinary Go isn't checked.** It can keep a copy of a pointer that it gave to a checked func, and nothing stops it.
- **A checked func may run forever.** What it ensures is true if it returns. A loop only has to end if you write `decreases`.
- **No methods yet.** Make the receiver the first parameter.
- **A slice's elements can't be assigned to.** A pointer can point to a struct with a slice in it.
- **No linked lists.** A struct can't contain a pointer to its own type yet, and `owns(p)` is only about what `p` itself points to.
- **`owns` can't be conditional**, as in `p == nil || owns(p)`.
- **A call that can change memory needs a line of its own**, so that the order is clear: `x := Close(acc)`.
- **More to trust:** the prover now also simplifies sums and compares pointers. As before, it is tested and not proved.

## Your turn

`examples/exercise8.cube`: `Swap` is right, but promises too little. Complete its contract.
