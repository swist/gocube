# Memory and goroutines

How checked code deals with memory that changes. Lessons 10 to 17 work today. **Everything under "Later" is a plan, and its syntax isn't settled.**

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
| `ch <- x` | what the type of `x` says about memory | | works |
| `x := <-ch` | | the same | works |
| `close(ch)` | the right to send | | works |

## Choices made in step 1

- **`owns(p)` is about the whole struct**, and only what `p` points to directly. Following a pointer inside it needs its own `owns(p.Next)`, unless the struct's `requires` says that it owns that too.
- **`reads(p)` is a loan for the length of a call.** Two readers may share, also under different names. The caller keeps what it knew about the value.
- **A pointer has to be certainly the one we own.** `p == q` in an `if` is enough.
- **What is known after a call is what the `ensures` says.** Everything else about the memory it took is forgotten.
- **Ownership may be dropped.** Go has a garbage collector, so forgetting memory is safe. For locks and goroutines it isn't, and there a leftover duty has to be an error.
- **Checked funcs may run forever.** Servers do. A pure func must still end, because proofs rely on it.
- **Slices are frozen** as soon as anybody else can have them, so reading them needs no ownership.

## Choices made for goroutines

- **The body of a goroutine needs no contract.** The checker runs it where it's started, to see what memory it uses. Gobra asks for a contract here.
- **It runs again at `Wait`**, with the values from when it started. Nobody else could change them, so this gives the same result as any real schedule. The results aren't known before that, because the goroutine may never finish.
- **Readers are counted, without fractions.** Memory remembers which goroutines may be reading it, and can't be changed until they are all waited for.
- **A goroutine in a `WaitGroup` has to be waited for** before the function returns. With `go`, nobody can wait, so what it took never comes back.
- **Variables that a goroutine uses can't change.** So they need no ownership.

## Choices made for mutexes

- **A mutex guards all other fields of its struct**, and the struct's `requires` is what they promise. So it needs no new syntax. Since lesson 25, fields above the mutex that nobody writes to are left out.
- **`shared(p)` is a fact, `owns(p)` means locked.** A new struct with a mutex is shared at once, so nobody has to say when sharing begins.
- **`shared(p)` in a `requires` also means "not locked by the caller".** That catches a func that locks what its caller has locked. It refuses some calls that would be fine.
- **An unlock can't be forgotten**, although other memory can.

## Choices made for real Go

- **`trusted` is separate from the proofs.** Each is a declaration of its own, so that you can read all of them in one place. It is erased to a line that makes the Go compiler compare the signature.
- **What a struct owns is in its `requires`**, next to the other conditions. `owns(s)` gives all of it, and it's put back together when somebody else gets `s`: at a call, a `return` and an `Unlock`. In between, the promise may be broken. A loop has it as an invariant, if a round keeps it.
- **A call that only reads can be anywhere in an expression.** The checker takes it out first, which makes no difference, as nothing changes.
- **A pointer that is one of several** makes the checker look at each case.
- **A slice variable is yours until it's used as a value.** That goes by the text of the func: any earlier use that lets somebody else have it stops you from writing. `reads(xs)` and `owns(xs)` borrow a slice from the caller.
- **`append` freezes the field instead of the slice.** Two slices can share the room behind their last element. So nobody can take the slice out of a field that is appended to, and `cap` isn't part of its value.
- **Two readers of a struct may assume that its parts are different**, so whoever lends it has to prove that.

## Choices made for maps

- **A map is a value too**, with a length, and for each key whether it's there. `put` and `delete` give a new one. Two maps are the same if they agree at every key.
- **It's borrowed and handed over like a slice.** Everyone who has a Go map sees it change, so a field that something writes to never lets go of its map.
- **`every` is the only statement about all keys.** The prover tries it for each key that comes up in the facts and the goal, and makes up a new key to prove one. So it always ends, but it can miss a proof that needs a key nobody mentioned.
- **A loop over a map takes some key that is in it now.** That is all that Go promises if the loop also changes the map.
- **Numbers of other sizes are ints that get cut.** `uint32(x)` is an operation on an `int`, and the prover knows its range and when it changes nothing. That needs at least as many bits as the type has, so there is no `int64`.

## Choices made for channels

- **What comes with a value goes by the type of the elements.** `chan *T` hands over `owns(p)`, and a struct brings what its `requires` says about memory. So channels have no contracts of their own, and code with `<-chan T` stays as it is. The price is that a pointer can't be sent without handing it over.
- **The promise is about one value at a time.** Nothing is known about how many come, or in which order. A protocol for the whole channel could say that, but it has to be written for each channel, and followed at each send.
- **The right to send is a cell with nothing in it.** `owns(ch)` is the whole of it, and `sends(ch)` is a loan, like `reads(p)`. So "wait for all senders, then close" is the same rule as "wait for all readers, then write", with the same code.
- **A receive has two cases**, a value or a closed channel, unless the func has a right to the channel and so knows that it's open. Each case is followed to the end, which takes longer to check but gives simpler errors.
- **In a goroutine, new memory may be something that the code around it had.** So nothing says that the two differ, unless the goroutine has used the old one itself.
- **Goroutines from a loop are kept as one that stands for many.** The loop is checked once more with these already running. What they leave behind isn't known, only that they are done.

## Choices made for counts

- **Two counts that go down, one for each end.** They need no word for the total, and a worker's promise is short: `owed(out) == coming(todo)`.
- **Only a channel with a promise has them.** Others stay as they were, and receiving from them needs no right. The price is that the two kinds don't mix: a channel with a promise can only go where a contract says who receives.
- **The promise is one number, made before anybody else has the channel.** Everyone may rely on it from then on, because `close` has to prove it.
- **A goroutine's share is taken off when it starts**, although it hasn't done anything yet. Nobody can use a count for anything final while somebody else has a part of that end. So a loop that starts workers only needs an ordinary invariant, and nothing has to be added up at `Wait`.
- **That something is drained needs somebody who saw it.** With no workers at all, nobody did. So the checker keeps track of whether a loop has surely started one.
- **It all counts what happens if the channel is closed.** That it will be isn't part of the promise. The check for hanging uses both.

## Choices made for hanging

- **It's a second check, after the first.** Ownership is checked one func at a time, by contracts. Who waits for whom is worked out for the whole package afterwards, from what the first check wrote down. So there are no levels or orders to write, as in [Chalice](https://doi.org/10.1007/978-3-642-11957-6_22). The price is that an error can be about lines that are far apart, and that a contract doesn't tell you what a func may wait for.
- **Two questions: is there anybody, and can they get there?** The first goes by what is left undone at the end of each func and goroutine. The second is a graph without circles.
- **A channel has two sides in the graph.** Without that, any two goroutines with a channel between them would be a circle. A blocked send and a blocked receive on one channel can't exist together, which is why it's sound to leave those arrows out.
- **Mutexes go by type.** One order for all structs of the same type is simple to follow, and Linux's [lockdep](https://docs.kernel.org/6.7/locking/lockdep-design.html) also goes by classes of locks. The price is that nobody can hold two of one type.
- **Goroutines that are left behind count too**, even if nobody waits for them.
- **One case of a select has to be enough.** Nothing is known about two cases that only work together, such as "somebody receives, or else the context is cancelled". But while somebody receives from a channel until it's closed, all those are left out who could send on it, also if a `WaitGroup` is in between. That covers workers whose receiver leaves early.
- **`cancel` is like the right to close a channel**, with one difference: calling it twice is fine. So `owns(cancel)` is only a duty. Anybody may call `cancel`, and a goroutine takes the duty over only if it calls it on every path.
- **Who ends a context is found, not written.** A contract with `ends` on every func would say it for each caller, but `defer cancel()` can't prove it at the time of the call. So it's part of the second check. The price is that ordinary Go that calls such a func isn't warned.
- **Waiting for a value isn't waiting for the end.** Somebody who sends in every round makes a receiver happy, but not a `range`. Treating the two alike in the graph lets a sender and a `range` keep each other busy for ever.

## Choices made for ordinary Go

- **Constants are kept apart from values.** They have no size, so `1 << 100 >> 98` is worked out with Go's own `go/constant`, and only the result becomes a value of some type.
- **Floats are opaque, except for constants and order.** Go's float operations run in the checker if both sides are known. Nothing is assumed about the rest but how `<` and `<=` go together, and that NaN is outside of that. Real numbers would prove more, and it would be wrong.
- **`x*y + z` is unknown**, because the Go spec allows a fused operation, and the compiler takes it on some machines.
- **`==` in contracts is identity**, also for floats. Without that, `result == x` couldn't be used to replace one with the other.
- **`int64` turns off the proof for 32 bits.** The checker runs each proof for ints of 32 and of 64 bits. With an `int64` as well, each needs its own size, and the prover has one. The generated code refuses to compile for 32 bits, so this can't be missed.
- **A package variable that nobody assigns to is a constant**, and finding out is a search through the syntax. The word `pure` is there because that's a promise about code that isn't written yet.

## Choices made for memory with several names

- **There's one owner, and the rest are ways to it.** `p := &xs[1]` doesn't get a cell of its own. The checker keeps the path from the owner to it, and every use of `p` becomes a use of `xs[1]`. That needs no notation, and no splitting of ownership inside a func. The price is that two goroutines can't have a part each.
- **A path ends when the place may get other memory.** After `xs = append(xs, 4)`, nobody can say if `p` still is a part of `xs`. Both answers would be wrong sometimes, so `p` can't be used.
- **A call takes the part, not the whole.** A func that gets `xs[1:3]` sees a slice of its own. After the call, what it ensures is put back into `xs`.
- **A variable is only memory if it has to be.** `x := 1` stays a value, unless there's a `&x`, or a closure that changes it.
- **A func value with variables is memory too**, with one owner. It could be allowed to be shared if it locks, and that case is there: such a func has nothing of its own.
- **`calls(f)` is a loan and not a right to keep.** Most Go funcs that take a func only call it. Those that keep it are few, and the default has to be safe for them.
- **Package variables belong to `main`.** The alternative is that each func says nothing, and the checker works out who uses what. That would be shorter, but then a contract doesn't tell you what a func changes.

## Choices made for interfaces

- **An interface is either like a pointer, or free for all.** If its methods say `owns(self)`, one func has it. If not, everybody may have it, and what goes in is frozen. A right that is counted in fractions would allow more, and nobody would want to write it.
- **What is frozen stays frozen.** So nobody has to give anything back, and an `error` needs no contract. The price is a program that changes something after it was in an `any`.
- **Frozen goes down**: all that a struct owns is frozen along with it. It's worked out one level at a time, when somebody looks, so recursive types need nothing special.
- **Trees and lists are frozen for now.** Owning a part of the same type would need a name for "all the memory of this list".
- **A nil pointer doesn't go in an interface**, unless all methods can deal with it. Go allows it, but it's nearly always a mistake.
- **`==` and printing are checked for the whole package.** `a == b` panics if both hold a slice. So the checker writes down what goes in interfaces, and what gets compared. The alternative is a contract on each `any`.
- **A type parameter with `<` is opaque.** Floats and NaN are allowed for `cmp.Ordered`, so nothing is known about the order until the type is.

## Choices made for ordinary concurrency

- **Old spellings are turned into the ones that are known.** `wg.Add(1)` with `go` and `wg.Done()` becomes `wg.Go` before the check, and a `go func(x int) { ... }(a)` gets a variable. Only the checker sees that, and the Go that comes out is what you wrote. The price is that it's all or nothing: if the pattern isn't clear, `Add` is refused.
- **Promises are filled in if they can be seen.** If every path sends the same number of values, the checker adds the `promise`. If the paths differ but the channel has room for the most, no send can wait, and that's enough.
- **A value that's coming can end a loop**, just like a close. The count goes down when it's received, so it can't be used twice.
- **A timer is a channel with a trusted contract**, and nothing in the checker knows about time.
- **A goroutine waits only for the group of the code right around it.** Deeper down, it could be waiting for itself.

## Choices made for controllers

- **Types are read from compiled packages, and contracts aren't guessed.** What Go has compiled can't be wrong about a type. What a func does to memory can only be believed, so somebody has to write that down. The one exception is `DeepCopy`, which is generated from the type.
- **An optional pointer is a value.** The other way would be to own it, and then no struct with a `*int32` could be copied. So the checker gives up writing through it, which hardly any controller does.
- **A fixed pointer in a contract is told apart from its contents.** `a == b` for two pointers is about the address, also in a deep copy.
- **What's in a cache is frozen**, with the same word that an `error` uses. A right that ends when the cache changes would be more exact, but Kubernetes itself never changes such an object. It puts a new one there.
- **A generic type that is only trusted is copied for each use**, as text. Then all that works for ordinary trusted types works for these.
- **`errgroup` is turned into a `WaitGroup` and a `cancel`** before the check, as with `wg.Add`. The hang check then needs nothing new. A limit is taken as waiting for all of the group, which is more than needed.
- **A type can say that it's `shared`.** Before, the checker worked that out from its methods, and a type without any was refused.
- **Reading a flag gives something unknown each time**, instead of a rule about when `Parse` runs.
- **Which fields of a mutex's struct are steady is worked out**, from all writes in the package. It could be a word on the field, but there's nothing to choose.

## Choices made for controllers that get there

- **No temporal logic.** Anvil proves its claim about all behaviours of a state machine, and most of its proof is about how a run goes on from one step to the next. Here the claim is split into two that are each about one run, and the text of `Reconcile` is that run. That's possible because a `Reconcile` keeps nothing. A controller that remembers something between two runs, and depends on it, doesn't fit.
- **The two checks start differently.** A good run starts from one state of the cluster and changes it. Any run knows no state at all, and each write is compared with a state that nobody knows anything about, except through a version.
- **What a controller never does is a fact.** The checker keeps a list of what it writes to each kind. If the second check finds something that isn't on it, it starts again. That's how it knows that the status of a child stops changing.
- **Helpers are looked at where they're called**, instead of saying in a contract what they do to the cluster. That costs time in the checker, and nothing in the source.
- **`Cluster` is yours**, and not a type with everything in it. So the match can only talk about kinds that you named, and that's also the list of what has to wake the controller.
- **An object from the server is a deep copy.** What its pointers point to is equal, and the pointers themselves never are.

## Choices made for lists and finalizers

- **One item stands for all.** The model has one Deployment, for a name that nobody chose. So it needs no map, and the prover never has to guess for which item it needs something.
- **A good run believes that requests about other names succeed.** Otherwise the proof about one name would need the state of all the others. The proof for each of those shows it.
- **You write what a loop keeps.** gocube used to look for that itself, but only for a few shapes that made sense for controllers. A general way to find invariants would be welcome here.
- **One claim, and not a list of steps.** "If the finalizer is off, there's no child" also says that it has to be on before anything is made. A rule about the order of calls would refuse other orders that are fine.
- **Reads from the cache say nothing about children that are gone.** It would be easier to believe them, and most controllers do. But then the most common mistake would be accepted.
- **Things outside of the cluster are a part of the model like any other.** They have a state, and requests that change it.

## Choices made for the cluster as a file

[Lesson 29](LESSON-29.md) has a small cluster in a `.cube` file, and the argument about time as a proof.

- **Histories, but still no temporal logic.** `eventually` and `always` are a pair and a func, so the checker needs no words for them.
- **Events are whole requests and whole good runs.** Anvil's steps are smaller, and it proves that a good run comes to an end. Here the contract of `Reconcile` says what's true when it ends, and that it does end some time is assumed.
- **A proof can make a pair, but a pair is never an ordinary type.** So nothing that holds one can be there when the program runs.
- **`ByLogic` only proves bools.** Two proofs that a bool is true are always equal, so nobody can depend on how the prover found one.

[Lesson 30](LESSON-30.md) does it for an ordinary controller.

- **`proof var` is memory.** Then all the rules for who may change what are there already, and a goroutine can't use it at the same time as somebody else.
- **An interface may hide that a method uses one**, if only code outside of the package calls that method through it. The manager needs that. Otherwise the caller would believe that nothing has changed.
- **`whenIs` is only for contracts**, and it says nothing if the type isn't known. Code has a type switch for that.
- **The package's own contracts replace those in `std`.** So the model needs no support from the checker, and two packages can have different ones.
- **A `trusted func` can have a body.** `CreateOrUpdate` calls your func in the middle, and a contract for that would have to say everything about both halves. So a call is checked as if the body stood there. That's slower, because each call has all the ways through it.
- **What `Reconcile` has to promise is a contract of an interface.** Then a controller that leaves out a part can't be handed to the manager, and no new rule is needed for that.
- **The queue is one bool**, which also counts changes that the watch hasn't delivered yet. So the model needs no list of events, and an old read is fine if the controller will hear of it.

[Lesson 33](LESSON-33.md) has one proof about time for all of them.

- **The small model is a number, and not a controller.** A state machine for a typical controller would be the other choice. But then each controller has to be like that one, and the Tenant isn't like the Website. All of them have a distance.
- **An event may do nothing, as often as it likes.** So nobody has to say how many events do nothing. In exchange, what the countdown waits for has to come again and again.
- **That it comes is proved from what the controller writes.** The caches only catch up if things stop changing. So each request that changes something has to lower the number, and that's a limit on how often it can happen.
- **It only has to come while the number stays the same.** So a stage can wait for something else than a run, such as a Namespace that goes.

## Choices made for Z3

- **Z3 answers yes or no, and the rest stays here.** gocube still decides what has to be proved, and paths, transport and the like never get to Z3. It only sees conditions: numbers, equalities and cases.
- **An int is a whole number that wraps, and not 64 bits.** Z3 can also compute with bits, but then a single `x < y && y < z` is a circuit. In return, `x & y` still only has a few rules.
- **Z3 gets no `every`.** It could, and would then guess for which index it needs one. That often ends without an answer, and a proof that works today may fail after a small change elsewhere. So `smt.go` puts in each index and each key that comes up. What is left is a kind of question that Z3 can always answer, if it gets the time.
- **It's a program of its own, and gocube has no dependencies.** The other way is to link its C library, which needs a C compiler. A question takes less than a millisecond, or about 20 for the largest ones about controllers.
- **The limit is on steps, not on time.** So a proof that works on one computer works on another one, with the same version of Z3.
- **Nothing rechecks a yes.** Z3 can write down why, and in Lean, the steps of `omega` and `grind` are checked. That would be the way to have less to trust.

## Proofs from another package

`kube.GetsThere(controller(), ...)` in `controllers/website` uses a proof in `controllers/kube` ([lesson 36](LESSON-36.md)).

- **The other package is read and checked again**, from its `.cube` files. The alternative is to believe its generated Go, which has no proofs in it, or to write down what was checked. Then something would have to notice when that is old. Checking `kube` takes less than a tenth of a second, so I didn't.
- **The name of the package becomes a part of each name.** `Moment` is `kube.Moment` everywhere, also in errors. So the checker has one list of declarations, as before, and didn't need to learn about packages.
- **Only packages of the same module.** For others, gocube would have to know what `go.mod` and the module cache say.
- **What a package trusts, its users trust too.** If two packages say something about the same func, then using both is refused.
- **An import that only proofs use isn't in the Go that comes out**, because Go doesn't allow one that nothing uses.

## Later

**Views of an object, and "for each field of `T`".** The controllers share the queue, the runs and the proof about time, but each one says for itself what `Create` does to a Deployment, and which of its fields matter. To share that too, a proof would have to be about any type with a name, labels and owners, and a view would have to go over the fields of `T`.

**ByLogic for each kind of request.** `ByLogic(P(w))` doesn't try each case of a `data` value `w`, so you write a `switch` with the same line in every case.

**Counting what's left in the cluster.** A controller that scales up and down by the length of a list needs the number of objects with some property.

**What a channel says about all its values.** The count is there now. The next step is which values they are, for example all of `nums`, in any order. Also a `done` channel that gives memory back when it is closed.

**A `WaitGroup` that is passed on**, and one goroutine per element. The first needs a contract for what a group still owes, and the second needs to split a slice.

**More about controllers.** That each item from a queue gets its `Done`, that a finalizer stays until the cleanup worked, and that a second reconcile writes nothing.

**More about mutexes.** Two locks of the same type at once need an order. Also how a shared value changes over time, such as a counter that only goes up.

**A part of a slice for each goroutine.** `xs[:k]` and `xs[k:]` would have to split `owns(xs)`, and be joined again after `Wait`.

**Linked structures that change.** A name for "all the memory of this list", defined by recursion.

## What others do

- **[Anvil](https://github.com/anvil-verifier/anvil)** proves that controllers in Rust reach what they are for, with Verus. It has a model of the whole cluster, with the scheduler of all controllers in it, so it can also say what two controllers do to each other. Its controllers are written as state machines for its own framework, where one step does one request.
- **[Gobra](https://viperproject.github.io/gobra-book/02/permission-write.html)** (ETH) checks Go with contracts in comments. `acc(p)` is our `owns(p)`, and it has `old` and `preserves`. [Reading](https://viperproject.github.io/gobra-book/02/fractional-permissions.html) uses fractions: `acc(p, 1/2)` can be split further, and a caller who keeps some of it knows that the value stays. For step 1 a loan does the same with less to write. [Slices](https://viperproject.github.io/gobra-book/slices.html) have a permission per element, and overlapping ones need an extra hint. [`go`](https://viperproject.github.io/gobra-book/05/goroutine.html) takes the precondition and gives nothing back, and a wait group [moves permissions](https://link.springer.com/chapter/10.1007/978-3-030-81685-8_17) back to whoever waits.
- **[Goose](https://tchajed.github.io/sys-verif-fa25/notes/ownership.html)** (MIT) translates Go to a language inside a proof assistant, where you prove things by hand in Iris. A struct splits into its fields there, which is what mutexes need here. It also treats a slice's spare capacity as separate memory, because `append` may write to it.
- **[Iris](https://6826.csail.mit.edu/2020/lec/l16-iris.md)** is the logic under Goose. A lock there gives you what it guards, and wants it back when you unlock. As there, ownership here is a separate kind of statement, and ordinary facts are the special case that can be copied.

The main difference is what the memory layer sits on. There it is a program logic of its own, checked by an SMT solver (Gobra uses Z3 too) or built inside a proof assistant. Here it is a thin layer over a cubical checker, and it isn't proved sound.
