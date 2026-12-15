# Starting point and negative controls

These notes use the independent queue proof on
[2383660](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/2383660b3492d17202fb7bb29f25ed88eeb00b0e).
The links point to the existing arguments. Only the small controls
and the [new obstruction](README.md) belong to this branch's work.

## Recovering the order-seven argument (C203)

A binary controller starts with an empty first-in, first-out queue.
A put appends a bit. A get must match and remove the oldest bit.
A run succeeds if it stops in a final state with an empty queue.
A plan records writes and uses earlier names to identify reads.

* The data game stores the bit written and moves the controller.
* The order game allows the tail bit to switch from 0 to 1 once
  or stay unchanged. A write stores its before/after pair, one of
  00, 01 and 11. A read must start at the current head bit and moves
  the head to the second bit. Stop compares head and tail.

For n writes all cuts c from 0 to n occur. Number positions j from
the most recent write, starting at zero. The pair at j is
`([j+1 < c],[j < c])`. With k pending, the head is `[k < c]`.
Equality at every cut forces `j+1 = k` at a read. The updated head
then has the same invariant for k−1. Stop forces k = 0. This uses one
choice of position across all branches. See
[commonPlan](../undecidability/AdvQueueMachine.lean#L446) and the
[board translation](../undecidability/AdvArenaBridge.lean#L755).

The register is a guarded operation on one Church argument per
colour. On positive arguments it multiplies the selected entries.
The answer is `A = C → C`. Each of three moves takes two registers
and a child receiving two more. The [direct proof](../undecidability/direct.md)
uses the following numerical requirements.

| Mode | Requirement | Function |
| --- | --- | --- |
| KILL | send 2 to 1 | require a stopping factor |
| HIGH, LOW | fix 1 and 2 | expose competing factors, exclude raw register gates |
| MIX | fix 1 and 2 | test all singleton assignments |
| SAME(c) | fix 1 | check the homogeneous assignment |
| GROUP(c) | fix 1 | check agreement on the positions of c |
| Both games | fix 1 and 2 | enforce defined entries and winning descendants |

For arbitrary substitutions the [logical relation](../undecidability/AdvDirectWorld.lean)
works under extra registers, numbers and ground endpoints. At a genuine
positive sample it supplies one circuit across rows, with a positive
polynomial predicting each row's small answers. The guard blocks
improper numerical arguments or makes their effect uniform. One cannot
assume the term respects the intended boundary of a callback.

In particular a child F can save older z and ignore its fresh y.
Use `F(z,1)² F(z,y)`. At z = y = 2, identity gives 2 and returning
z gives 8. More generally, if the product is 1 or 2, the first call
is 1. Every variable used by its positive polynomial then has value
1 there. Replacing the captured inputs by ones is safe at the second
call. The actual proof only requires agreement for small outputs,
using [support and removal](../undecidability/AdvDirectPolynomial.lean#L72)
and the common circuit. Using one unrelated polynomial per row would
lose the common plan.

In a product fixing both probes, HIGH identifies a unique live
factor. In a composition fixing the probes both factors fix them,
and KILL forces a shut factor. The comparisons with LOW and the
negative rows pass the required checks to the selected factor.
MIX, SAME and GROUP force a single name for each register use.
In outline, a successful colour c depends only on the set of positions
carrying c. Any two winning sets meet and their intersection contains
a winning set, using a third colour. Finiteness gives a common
position. The step tests propagate the requirements to a child
for all the required supplies at once. These are the
[gate argument](../undecidability/gates.md) and
[unrestricted converse](../undecidability/AdvDirectWitness.lean#L114).
Conversely a winning plan gives a pure term. On the required rows
the extra square contributes one. The [finite printer and machine
theorem](../undecidability/AdvDirectMachine.lean#L245) complete C203.

## Why passing the same masks fails (C216 and C217)

At order at most three a closed pure register takes only ground
operations. When those operations select a coordinate or return an
older endpoint, a candidate can supply the corresponding projections
or constants. This gives a finite table of choices. For C216 the
[two-trial comparison](../undecidability/factor.md) tracks endpoint,
positivity and growth under a change of numeral from one to two.
Equal choice tables imply equal sensitivity for any fixed decoder.
A finite decision tree over the tables therefore computes any bit
detected by that change. The candidate can use it to select arbitrary
ground outputs. Conversely a selector chooses between `n f x` and
`f x`. The order-four guard can pass a positive numeral or reset it
to one while agreeing on the Boolean observations, so a selector
cannot distinguish those two values. This is the
[exact threshold](../undecidability/selector.md).

For C217 take three colours, spare 0, both games with no accepting
state and no move. In the [exposed order-three code](../undecidability/AdvSelectorQueue.lean#L292)
the spare register a can be queried at slot 1. The entire answer is

```text
λa b halt write1 write0 read n f x.
  a (λu v w. v) (halt a n f x) (n f x)
```

KILL enables slot 1. Neither game does. On the other rows either
branch suffices. The [script](../undecidability/AdvScore.lean#L207)
has one closing row, two comparison rows, two games, nine mixed
profiles, and three groups each with one SAME and nine GROUP rows.
For a row with wire w, square its answer at 2 in KILL or at 1
otherwise. Multiply by w applied to the tail on positive rows, by
the tail itself elsewhere. Start the fold at two. On these positive
numerals the preliminary check always passes.

| Answer | Failed row numbers, from zero | Capped score |
| --- | --- | ---: |
| Identity | 0 | 3 |
| Stop on a | 3, 4 | 1 |
| Query slot 1 | none | 2 |

[baseline.py](../../experiments/queue_five/baseline.py) reconstructs
those 44 rows separately. The candidate never uses a move. In the
general [bypass theorem](../undecidability/AdvSelectorQueue.lean#L219),
one can instead use any term meeting the non-game requirements and
any readable separation of KILL from each game. Neither a common
encoder nor a complete mask is necessary.

## A concrete failure at five

Move the numeral input out of the child. Pass three Boolean selectors
per register, curried, without any product types. Let `D = o → o → o`
and write `D^k → T` for k curried arguments.

```text
K = D^6 → C
H = D^3 → C
V = D^6 → K → C
Y = D^6 → H → V → V → V → C → C
```

Use the same dead board, masks and 44 rows. A set bit is the first
projection. For the probe n of a row let halt ignore its three
arguments and give one in KILL and GAME, n otherwise. These are the
literal spare-register stop answers on that board. For the move use
the forwarder `λa₀ a₁ a₂ b₀ b₁ b₂ k. k a₀ a₁ a₂ b₀ b₁ b₂`. The wire
w maps n to X on the six mask bits, this halt, three moves and n.
Use Church multiplication directly for the squared mark and tail
described above. This score omits the preliminary guard. The left
term is the fold of the 44 steps over two. The right term is two.

```text
λa₀ a₁ a₂ b₀ b₁ b₂ halt write1 write0 read n f x.
    a₁ (halt a₀ a₁ a₂ f x) (n f x)
```

The argument at slot 1 selects halt in KILL and the input in both
games. Every other row gives the input either way. Thus the term
solves the equation by β reduction even with arbitrary well-typed
moves. It would also survive any non-game halt behavior meeting the
same calibration. Identity gives 8 and always stopping gives 1.

K and H have order three, V four and Y five. The row wrapper binds
a wire of type `C → C`, so its order is five. Church multiplication
has order four. The left side and witness both attain five, the target
three. [five.py](../../experiments/queue_five/five.py) constructs them,
checks application domains, free variables and maximum subterm orders
before substitution, and evaluates all controls. This is a false
positive for a proposed lower interface. It does not assert a queue
simulation on other boards.

## Attempts to change the interface

**Closed positive counts.** Replacing a slot by Church one or two
hides it from projection tests. But it cannot control the sensitivity
of an independent numerical probe. Normalization with the numerals
left symbolic gives a polynomial with nonnegative coefficients on
positive inputs. Whether the varying argument occurs in a nonzero
monomial does not depend on the other positive inputs. The
[obstruction](proof.md) goes further and permits a score that does
not ask for this particular behavior.

**Order by first appearance.** Try a word of read references, newest
read first. Substituting a constant function for a letter cuts the
word at its first visit. Testing all such cuts can compare the order
of first visits. Even if every write appears and every reported bit is
correct for its reference, this test misses multiplicity. Write 0 then
1 and read references 0, 0, 1 in chronological order, numbering writes
from the oldest in this example. The reversed word 1, 0, 0 has exactly
the required first appearances 1, 0. The second read is already illegal.
This refutes the proposed order test, without excluding other word
tests.

## Where the proof stops

* **Copies.** Give a first register Church two and copy it as a
  second register. Return the second. Shortening either at entry
  changes two to one. The single global exception from [§2](proof.md#2-one-site-can-preserve-every-repeat-that-matters)
  fails when the second argument is the previous placeholder.
  [Successive subtree tests](cuts.md) can nevertheless preserve the
  required name at each step in a literal plan.
* **Order four.** On positive inputs consider two slots that either
  pass n or return one, composed at two. The answers are 1, 1, 1, 2.
  Starting with both enabled, resetting either loses two. The guarded
  versions agree on projection tests. These slots change which costs
  count at all. The first-order walk in the proof cannot represent
  a code taking Church numerals as arguments.
* **An open operation.** Under a still-bound `f : o → o`, the argument
  `λz. f (f z)` has order two and is not a projection. Treating it as
  the only closed unary projection loses both letters. A binder
  receiving such a term cannot in general be logged as closed.
* **Reentry.** A parent could call the same child on an argument
  computed from a previous result of that child. Exposing a subtree
  as one fixed list of incoming closed values then needs a new proof.
  This is distinct from merely composing child answers on arbitrary
  inputs after supplying the registers.
