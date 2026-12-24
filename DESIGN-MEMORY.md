# Memory and goroutines

How checked code deals with memory that changes. Lessons 10 to 12 work today. **Everything under "Later" is a plan, and its syntax isn't settled.**

## The shape

1. **The theory stays pure.** Ownership can't be copied, and facts and proofs can. So ownership isn't a type or a proposition of the theory. It lives in a separate layer, which only `checked func` uses.
2. **The layer holds values of the theory.** For each pointer that a function holds, the checker knows its current contents as an ordinary value. Pure funcs, struct invariants and the prover work on that without knowing about memory. That is also where paths come back in: "the parallel version equals the simple one" is an equation between two such values.
3. **Two operations.** `take` proves a contract and removes what it owns. `give` assumes a contract and adds what it owns. All ways to pass on ownership are made of these.
4. **Errors name both ends.** `take` records who took the memory, and on which line. A refused access shows that line next to its own.

| Go | take | give | |
|---|---|---|---|
| call `f(p)` | what `f` requires | what `f` ensures | works |
| `return` | what is ensured | | works |
| `&T{...}` | | the new memory | works |
| `go f(p)`, `wg.Go(...)` | what the body uses | | works |
| `wg.Wait()` | | what the goroutines leave behind | works |
| `mu.Lock()` | | what `mu` guards | works |
| `mu.Unlock()` | what `mu` guards | | works |
| `ch <- x` | what `ch` promises about `x` | | later |
| `x := <-ch` | | what `ch` promises about `x` | later |

## Choices made in step 1

- **`owns(p)` is about the whole struct**, and only what `p` points to directly. Following a pointer inside it needs its own `owns(p.Next)`.
- **`reads(p)` is a loan for the length of a call.** Two readers may share, also under different names. The caller keeps what it knew about the value.
- **A pointer has to be certainly the one we own.** `p == q` in an `if` is enough.
- **What is known after a call is what the `ensures` says.** Everything else about the memory it took is forgotten.
- **Ownership may be dropped.** Go has a garbage collector, so forgetting memory is safe. For locks and goroutines it isn't, and there a leftover duty has to be an error.
- **Checked funcs may run forever.** Servers do. A pure func must still end, because proofs rely on it.
- **Slices are frozen.** Nothing in checked code writes to their elements, so reading them needs no ownership.

## Choices made for goroutines

- **The body of a goroutine needs no contract.** The checker runs it where it's started, to see what memory it uses. Gobra asks for a contract here.
- **It runs again at `Wait`**, with the values from when it started. Nobody else could change them, so this gives the same result as any real schedule. The results aren't known before that, because the goroutine may never finish.
- **Readers are counted, without fractions.** Memory remembers which goroutines may be reading it, and can't be changed until they are all waited for.
- **A goroutine in a `WaitGroup` has to be waited for** before the function returns. With `go`, nobody can wait, so what it took never comes back.
- **Variables that a goroutine uses can't change.** So they need no ownership.

## Choices made for mutexes

- **A mutex guards all other fields of its struct**, and the struct's `requires` is what they promise. So it needs no new syntax. The price is that fields can't be left out, and that the promise has to hold after every assignment.
- **`shared(p)` is a fact, `owns(p)` means locked.** A new struct with a mutex is shared at once, so nobody has to say when sharing begins.
- **`shared(p)` in a `requires` also means "not locked by the caller".** That catches a func that locks what its caller has locked. It refuses some calls that would be fine.
- **An unlock can't be forgotten**, although other memory can.

## Later

**A `WaitGroup` that is passed on**, and one goroutine per element. The first needs a contract for what a group still owes, and the second needs slices you can write to.

**More about mutexes.** Letting a struct say which fields its mutex guards, for example `mu guards n, items`. Then `owns` has to work per field. Also how a shared value changes over time, such as a counter that only goes up.

**Channels.** A channel's type says what comes with each value, as `Lock` does for a mutex. Closing needs the right to send, so that nobody sends afterwards.

**Slices you can write to.** `owns(xs)` for its elements. Two slices can overlap, so `xs[:k]` and `xs[k:]` split it. A slice that is owned can be frozen for good, which turns it into the kind we have now. A pure func may look at an owned slice, but its result mustn't contain that slice, because it could change later.

**Linked structures.** A name for "all the memory of this list", defined by recursion.

**Deadlocks.** Locking something twice is found, but two goroutines that lock in a different order aren't. That takes an order on locks, and comes last.

## What others do

- **[Gobra](https://viperproject.github.io/gobra-book/02/permission-write.html)** (ETH) checks Go with contracts in comments. `acc(p)` is our `owns(p)`, and it has `old` and `preserves`. [Reading](https://viperproject.github.io/gobra-book/02/fractional-permissions.html) uses fractions: `acc(p, 1/2)` can be split further, and a caller who keeps some of it knows that the value stays. For step 1 a loan does the same with less to write. [Slices](https://viperproject.github.io/gobra-book/slices.html) have a permission per element, and overlapping ones need an extra hint. [`go`](https://viperproject.github.io/gobra-book/05/goroutine.html) takes the precondition and gives nothing back, and a wait group [moves permissions](https://link.springer.com/chapter/10.1007/978-3-030-81685-8_17) back to whoever waits.
- **[Goose](https://tchajed.github.io/sys-verif-fa25/notes/ownership.html)** (MIT) translates Go to a language inside a proof assistant, where you prove things by hand in Iris. A struct splits into its fields there, which is what mutexes need here. It also treats a slice's spare capacity as separate memory, because `append` may write to it.
- **[Iris](https://6826.csail.mit.edu/2020/lec/l16-iris.md)** is the logic under Goose. A lock there gives you what it guards, and wants it back when you unlock. As there, ownership here is a separate kind of statement, and ordinary facts are the special case that can be copied.

The main difference is what the memory layer sits on. There it is a program logic of its own, checked by an SMT solver or built inside a proof assistant. Here it is a thin layer over a cubical checker, and it isn't proved sound.
