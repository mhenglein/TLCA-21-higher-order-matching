# Binary queue runs as matching with a script restriction

**One positive βη equation has a script solution exactly when a
given binary queue machine accepts.** [Lean checks the equivalence](AdvQueueReduction.lean#L297).
The state table changes with the machine. The number of interpretations,
the result type of the equation and its target stay fixed.

This proves a result about *restricted* witnesses. It does **not** prove
undecidability of TLCA 21. [Lean also checks](AdvQueueReduction.lean#L338)
that dropping the restriction gives a solution on **every** machine.
A [later equation](control.md) overcomes this problem.

## Example

Write 0 and then 1. The history is now [1,0], newest first. To empty
the queue, read position 1 and then position 0. The reads do not erase
the history. They advance the front of the queue. If a third write occurs
between the reads, the next correct read moves to position 1.
[QueueExample](AdvQueueReduction.lean#L380) checks a controller for
the four actions and rejects the reverse reading.

We use the following grammar for the body of the one unknown.

```text
X = λwrite1 write0 read stop. script

script ::= stop
         | write0 (λv. script)
         | write1 (λv. script)
         | read t script
```

Each write binds a new variable v. In each read, t is **any** simply
typed term of type P over the earlier v's. Constants are allowed. The
restriction excludes using the four operations or state variables inside
t. It also excludes changing the outer control structure, including
passing a different state to a continuation. See [Script and program](AdvQueueScript.lean#L5).

## Why this is an undecidable source

A [machine](AdvQueueMachine.lean#L331) is a deterministic finite automaton over
four actions, put 0, put 1, get 0 and get 1. A run can choose its next
action. It starts and ends with an empty queue. A get removes the oldest
pending bit, which must match the action. The last state must be final.

Here is a reduction from directed word reachability for finite semi-Thue
systems, the undecidable problem in
[Theorem 23.4](https://www.rose-hulman.edu/class/cs/csse474/textbook/Part4-%28Chapters_17-26%29.pdf#page=121).
For start word a, target word b, alphabet Σ and rules u → v, take a
fresh separator #. Extend put and get to words in order. Build a finite
controller for the regular language

```text
copy    = union over c in Σ of (get(c) put(c))
rewrite = union over rules u → v of (get(u) put(v))
step    = copy* rewrite copy* get(#) put(#)
control = put(a#) step* get(b#)
```

At a step boundary the queue holds the current word followed by #.
Before consuming # the controller can read only the old word. It copies
a prefix, replaces one factor u by v and copies the suffix. The test
get(#) forces the suffix to end exactly there. This also covers empty
sides of rules. The final get(b#) forces the last word to be b. In the
other direction, any sequence of rewrites gives the indicated actions.
Use a common positive block length and distinct binary codes for Σ and #,
replace each action by the corresponding block of bit actions and
determinize. The queue is block-aligned at each encoded action boundary,
so this preserves acceptance in both directions.

The [checked source reduction](source.md) uses a self-delimiting
binary code instead of fixed-length blocks. The Lean equivalence
below starts with the finite binary machine.

## Nine interpretations of one script

The [seven colour trials](colours.md) force every read to select a fixed
write on all singleton assignments, on every triple of positive Church
numerals. A **plan** records the writes and these read positions.
[extract](AdvQueueScript.lean#L351) extracts one plan shared by all
interpretations. Literal variables suffice to realize any plan.

The two remaining interpretations carry finite state. Both supply only
single colours. At a write they must win on both choices of a branch bit.

1. **Data.** A write supplies the bit as a colour. A read uses the
   colour at the selected position as the read bit. The controller moves
   on each action and tests the final state at stop.
2. **Order.** Start with tail and head bits both 0. At each write
   the tail may change from 0 to 1 exactly once, or stay unchanged.
   Store the old and new tail bits as one of three colours 00, 01, 11.
   To read a colour, require its first bit to be the current head, then
   replace the head by its second bit. Mismatch enters a permanent
   rejecting state. Stop requires equal head and tail.

For a fixed history of n writes, the possible branches in the second
game are exactly the cuts c from 0 to n. The c most recent writes have
new bit 1. At position j, counting from 0 at the newest, the stored bits
are [j+1 < c] and [j < c]. When k writes are pending, the tail is
[0 < c] and the head is [k < c]. Therefore a read works at **every**
cut only if j+1 = k. It advances the head to [k-1 < c]. Stop works
at every cut only if k = 0. A write extends the family of cuts precisely
to 0 through n+1 and increments k. The same plan must pass *all* cuts.
This gives FIFO order, including under interleaved writes.

* [QueueCut](AdvQueueMachine.lean#L163) and [QueueOrder](AdvQueueMachine.lean#L256)
  prove the three transitions. [commonPlan](AdvQueueMachine.lean#L446)
  proves exact correspondence with machine runs, in both directions.
* [QueueSelector](AdvQueueReduction.lean#L6) represents a finite state
  as a projection on C arguments. Both games use the same type S with
  m+5 slots for a machine with m states. C is the Church numeral type
  (o → o) → o → o, and P is C → C → C → C.
* [QueueOps](AdvQueueReduction.lean#L137) defines each operation. At stop
  return 1 for success and 2 otherwise. At a write multiply the two
  successor results. At a read give the term t the three successor results
  as arguments. The result type of a script is S → C → C. In these two
  games the extra C input is passed along and ignored at stop.
* [QueuePlay](AdvQueueReduction.lean#L215) checks positivity of every successor,
  so the projection law applies. The result equals 1 precisely on a win.
  [QueuePack](AdvQueueScript.lean#L233) combines all nine tests into one
  positive equation using composition and a pair of numeral tests.

## The unrestricted counterexample

The same equation accepts the following term even for a controller
with no final state.

```text
λwrite1 write0 read stop s x. x
```

The seven trials each see identity. The two game tests start with x = 1
and get 1 back. The theorem [mismatch](AdvQueueReduction.lean#L375) checks
a negative source and a positive unrestricted problem. The open step
is to obtain a common plan from *every* solution of an improved equation.
Excluding just this particular term would not suffice.

[Reproduce the checks](README.md#reproduce-the-checks).
