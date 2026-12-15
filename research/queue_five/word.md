# The delimiter and the queue

The [structural checks](extraction.md) give a list of moves ending
with a stop. Every reference has a nonempty word of tag names
introduced strictly earlier. There is no requirement yet that a
word has length one, that its letters have the expected colour
or even that a state reference uses state tags.

## Why an open marker works

For two selected binders and a single list of uses after them,
let 0 mean the older name. A correct order needs 0 before 1 and
one use of each.

| Uses | Score | Reason |
| --- | ---: | --- |
| `0 1` | 1 | Both tests of each name give one |
| `1 0` | 0 | No 0 before the first 1 |
| `0 1 0` | 2 | The two counts for 0 are two and one |
| `0 0 1` | 4 | The two counts for 0 are both two |

These are exact counts for the order test. The easier all-colours
test ignores order. The new [binder expression](protocol.md#word-rows)
uses a delimiter d to avoid counting copies of an old name created
by the tests themselves. Compare [the closed case](cuts.md).
Here a callback can receive a function involving a second call
to itself, with an **open** parameter. Neither that parameter nor
the supplied constant function with an open value can be assumed
a closed projection.

## The invariant

It is enough to do the calculation on a sequence of individual
binders and individual references. Expand lists in order. Erase
unselected references and treat unselected tags as the identity.
For each remaining reference include its list of letters, deleting
letters of unselected tags. Number the remaining binders 0 through
N−1 in order of introduction. Write R for the resulting chronological
read word. A use can only follow its own binding.

Before entries in the sequence, keep one fresh unary variable for
each earlier selected tag, in addition to g,d,s. In a sort or
single-colour row, normalizing the computation of the remaining
entries gives

```text
P d S x.
```

Application of a word is outside first. P is the part of the
remaining read word on the earlier tags, with the **first selected
future binder** also kept as g if there is one. S is a word over
the older tags, g and s only. It can contain many copies of the
older tags. There is exactly one d and every s is to its right.
Initially at the very end P is empty and S is the single s.
A reference just prepends its letters to P. This does not change
the counts for any binder later in time, since none of those
letters can refer to it.

Consider the binder for i. Call its new tag letter p. In its
child's word write P for the prefix including p and, if present,
the following binder as g. Let m be the number of p's in P and
h their number strictly before the first g, taking all of P
if g is absent. Evaluate the four uses of the child.

1. In `before y` the role of p is played by s. Both g and d stop
   the word at y. This leaves exactly h letters s among old
   letters, with endpoint y.
2. In `both y` the role of p is played by before, g is erased
   and d stops at y. Each of the m uses of before preserves
   its endpoint and contributes h. This gives mh letters s.
3. In rest erase p,g,d and replace each s of the child's suffix
   by both. This multiplies its s-count by mh. It leaves no d.
4. In the outside call erase the child's g, replace p by the
   caller's g and replace the delimiter by the constant at
   `d rest`. This preserves precisely the required prefix,
   then inserts the one delimiter and the new suffix. In
   particular copies made in the preceding three steps cannot
   change the next prefix test.

These are equalities of open terms. Using a constant at y in the
first two calls makes the suffix endpoint y even though the only
private ground end of the script is x. At the root g and d are
erased and s is f. Thus the exact numeral is

```text
∏ over i of (number of i in R) · (number of i before the first i+1 in R).
```

Use the whole word when i+1 is absent. No occurrences of i or
i+1 can have been lost by looking only after the binder for i.
The empty product is one. The product is one precisely for
`R = 0 1 ... (N−1)`. In the all-colours row the outside call
erases p instead of renaming it g. No g remains in a prefix,
so h always equals m. This row gives one exactly when every
tag occurs once, regardless of order.

## From the counts to a run

The all-colours row gives one occurrence of every tag across all
reference lists. Consider a tag of colour c. Its single-colour
row counts it once, so that unique occurrence has to be in a
reference expecting c. Thus **all** letters of a reference have
its expected colour. This also excludes state and data confusion.
Consequently, filtering the claims by expected sort keeps exactly
the names with the matching binding sort. The two sort rows now
give the state sequence and the data sequence in binding order.
The [colour proof](QFColour.lean) establishes equality of the two
lists of numbered, coloured pairs for each sort.

For n moves there are n+1 state tags including the initial one
and n+1 nonempty state references including the stop. They must
each have length one. In order, each instruction consumes precisely
its predecessor's state. Hence the given initial state, transitions,
parity changes and final state agree with the listed instructions.

The data words in order partition the data tags into contiguous
blocks in binding order. This contiguity matters. With three
puts of the same bit the first and third have the same colour.
Parity on a list with no order constraint would not exclude
taking these two together.
Consecutive tags have opposite put parity by the state calculation.
One nonempty get word cannot contain two of them, since it expects
one colour. Each therefore contains one tag. That tag was already
bound and its bit is the one being read. Every get takes the oldest
pending bit, no get can occur on the empty queue, and the stop
leaves the queue empty. This is exactly
[Runs](../undecidability/AdvQueueMachine.lean#L346).

Conversely, take a run and use the literal variables described
in [the witness](protocol.md#a-pure-witness). Get number i and
put number i have the same parity and bit. The references are to
earlier tags of the expected colours. Both complete sequences and
each single-colour subsequence are in order, with every tag used
once. All products are one, including for unused colours and
the run of length zero when the initial state is final.

## Two ways to break the read test

These are counterexamples to simpler word tests on scoped plans.
They do not change the equation or the formal proof.

* **Drop the data-order row.** Write 1, 0, 0 and read 0, 0, 1,
  claiming the third, second and first writes. The three data
  colours are distinct. Each single-colour row sees its one
  correct claim, and all tags are used once. Only the data-order
  row fails. Its score is zero. The first read is impossible in
  the actual queue.
* **Drop the data parity.** Write 1 twice, then claim both names
  in a single get of 1, in order. Use `λl r. z₁ (z₂ l r) r` for
  the data reference. The left path uses both tags and the right
  path reaches `r`. With parity erased from the data colours,
  all word tests pass. A real get would leave the second bit
  pending.

One can use a separate state at each step, a stop only at the
end and a nonfinal sink for all other actions. The state references
are the immediate predecessors. The
[executable examples](../../experiments/queue_five/queue_rows.py)
check the projected word tests and compare with a separate queue
check. Run `python3 -B experiments/queue_five/queue_rows.py`.
These are ordinary examples with finite checks, outside Lean.
