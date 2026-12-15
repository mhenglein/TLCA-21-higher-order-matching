# Following the first predecessor at J

**Ordinary draft theorem.** At the same types as the
[ordered graph construction](graph.md) we can force a
particular walk. Start at the first used site of one reader
word. Follow just the **first** entry of one designated list at
each step. No step can choose another entry, even when lists
have many distinct entries or repeated names.

We can test each vertex on this walk separately. The test
can read all vertices in the old visit order, or only the
strictly later vertices of the walk in **reverse allocation
order**. The latter uses the same callback both to start a
test and to carry its result. It needs a check on overlapping
restarts, given below.

This gives more control over where local returns go. It
does **not** force every vertex onto the walk, or say that the
first *recipient* of a sender is the next vertex on the walk.
Consequently it does not yet give the extra condition of the
[clock argument](clock.md#3-with-the-clock-condition-the-reduction-is-exact).
There is no claim here of a general bound or a proof ruling one out.

## 1. The specification

Use finite nonempty ordered graphs as in
[section 1 of the graph construction](graph.md#1-a-finite-specification).
Positions are allocated from left to right. There are letters,
a visit order V, and lists `P(i,a)` of earlier sites at each
position i and port a. Allow all the existing tests. Also choose
a second order H of the same sites. For one new test designate
one port a as the control. All other ports are data. Write W
for the following list, in decreasing allocation order.

1. Take the first site of H.
2. At i, if `P(i,a)` is nonempty, take its first member.
   Otherwise end the walk.

A choice of control port fixes W for **all** tests on that
port. Each test selects the letters to be checked and gives
ordinary body lists B and continuation lists G of data ports.
As before, reading a port at i goes through its list. At each
referenced j on port c read `G(letter(j),c)` there. The lists
can be recursive since references go strictly backwards.
For each selected d in W give instructions by its letter.
On a visit to d override its body or individual port operations
by +, −, skip or leave them ordinary. Give a default + or −.

There are two choices of bodies to read, in the indicated order.

* **V.** Visit all the sites in V order, with the indicated
  instruction on the body at d itself.
* **Walk.** Visit just the sites in W strictly **before** d
  in this list, in W order. Thus they were allocated **after** d.
  In this case no body at d is visited, but its data ports can
  be reached. Data references may run through sites outside W.

Require the first sign, or the default if absent, to be +
for every selected d in W. All tests use the same graph and H.
We may also restrict the first letter of W and its last letter.
Which site has the first letter in H is a choice in the model.

## 2. The equation

Use one atom o of order one, arrow order
`max(1+domain order, range order)` and αβη equality. With m
ports and s letters the types are

```text
S = o → o             P = o → o → o                order 2
C = Pᵐ → S → S → S → o     R = S → S → S → o       order 3
Y = Pᵐ → C → o                                      order 4
X : Yˢ → R → o                                       order 5
J = λg.g (λx.x)                                      order 4
```

Use the original Prefix, Word, Ring, selector guards and
selector rings, including those for the control port. Use the
nonempty support requirement. The extraction and the unrestricted
[scope of readout](graph.md#4-extract-the-backward-lists) give
the following facts in one common long solution.

* The active sites occur in a prefix of calls of the letter
  parameters. Their callbacks bind m binary operations and
  unary V,T,H slots. The three words at the final reader use
  just those sites with common support. Take the order of
  first appearances in H as the new H order.
* Each selector argument `pᵢc` at an active site i has a
  recorded path. With binary operations using only the first
  argument this path acts as the indicated list of operations
  of earlier active sites followed by the first selector input.
  In particular, if all those binary operations are constants,
  the first one supplies the answer. An empty list gives the
  input unchanged.
* The same readout applies on re-entry. The new supplies
  always enter the callback, and all binary operations ignore
  their second argument. No change to the untested branch of
  an arbitrary selector is assumed.

These structural rows use the word and ring idea of
[Takeshi Tsukada, pp. 33–34](https://hexagonmath.org/pdf/2612.02069v1#page=33).
Use [the J product](../../../research/fixed_target/child.md) to
eliminate the spare b and combine the tests as in
[the graph equation](graph.md#2-types-and-syntax).
The new rows call X under `g (λx. ...)`. They must produce the
fresh ground x, and b is failure. Write I for unary identity,
`K y = λz.y` with z fresh.

### The control

At a site i let Φ be the callback and p the tuple of selector
arguments. Write

```text
previous = pₐ x b.
```

Both on entry and on restart give out a control operation
`K (K value)` on a and `K value` on H, for a ground expression
value to be specified. Therefore `H x` at the reader gives
value at the first member of W. At each site on W, previous is
value at the next member of W, or x at the end. Crucially it
is computed with the bindings of the **earlier** sites.
A call of Φ inside value does not bind anything in previous.

To test the starting letter take value x on allowed letters,
b elsewhere, and use the reader `H x`. To test the final letter
take `pₐ z b` with z equal to x on allowed letters and b elsewhere.
Use dead operations in unused slots. These two claims follow
directly from the control calculation.

### A test in order V

Use reader `V (T (H x))`. Normally give I on T, give V
the unary operation for B, and on data port c give the binary
operation applying the unary operation for G at c to its first
input. An operation for a list folds the selectors `λz.pⱼ z b`
with the first on the outside. All these V and data operations
are identity on their first input in an unmarked run, by
induction on allocation order.

At an unselected site let value be previous. At a selected
site take value to be a restart of Φ. In the restart use
previous for +, b for − and identity on the first input for
skip. Leave ordinary operations as indicated in the test.
Use the default result for the restarted value and give
T the constant at that result. This is a finite term. The
restarted value does not itself specify a further restart.

On the initial run H starts the walk. Each selected d re-enters
its suffix. V now gives exactly the first sign computation.
If none is present then T encounters d and supplies the default,
before H could run again. Thus a failed test returns b.
A successful one evaluates previous at d, in the original
environment. This continues down W. This argument needs no
claim about the order of H beyond its first member.

### A test in order W

Use reader `H x`. The other two unary slots can be dead.
Write `B(z)` for the ordinary body operation on z. Supply
the ordinary data operations as above. Use these values.

| Situation | value |
|---|---|
| Ordinary, unselected | `B(previous)` |
| Ordinary, selected | `B(restart of Φ)` |
| Restarted | default result, without a body or a further restart |

The restart has the prescribed data operations with + giving
previous and − giving b. Again the default gives previous or b.
There is no T barrier. A later site can restart its own callback
while an earlier test is still in progress. Section 3 proves
that this is safe.

In all these formulas expand by substitution, renaming bound
variables apart. All references to x are in the row supply.
The solution cannot mention x or the spare. For the converse
print the [ordinary graph witness](graph.md#6-converse) with
the H word in the specified order. Each printed selector folds
its earlier binary operations in the given list order, including
repetitions. Thus every passing model gives a closed pure answer.


## 3. Why overlapping restarts do not change the answer

Here is the argument for W tests. Treat each sign as an exit
to its marked site's previous or to b. An unmarked data event
only descends to earlier sites. For a body, consider its whole
expansion with all data operations ordinary. At a marked site,
a sign at a port would cause an exit, a skip would suppress
a sublist. Skipping at d does not suppress *another* event
at d inside that sublist. It contains only earlier positions.
Thus in a run with the sole mark d, one can find the first
sign for d directly in the full ordinary expansion. A run may
also have marks on strictly earlier vertices, so we give the
stronger induction below.

In W order start with the most recently allocated site.
Assume that every selected site strictly before j in W
has passed its own test. The following calculation holds
on entering j with older sites fixed. Consider the restart
of j if selected. It runs from the beginning of W back to
j. For this calculation we assume that any older marks
have produced **no exit** on the preceding bodies including
the body at j, with j ordinary. This is the situation when
the restart is reached. If we start with no older marks
the assumption is vacuous.

**Claim.** The restart returns previous at j if the separate
test of j passes and b otherwise.

Prove the claim by induction in W order. In the restart,
read each strictly preceding body k in W order. Unchanged
earlier marks cannot have a new exit in such a body.
The changes at j can only cut off old expansions, not add
new data visits. Nor can an older mark have suppressed a
sign at j, since its skipped sublist goes strictly earlier
than j in allocation order. So the first visible exit,
if any, is exactly the first sign of the test at j.

Until such an exit, if k is selected it starts its own
nested restart. **All** the marks now older than k,
including j, have had no exit on the prefix through k.
This holds for the plain body readings just considered.
Applying the induction claim at k and its assumed success
returns previous at k. That is the next control value
in this very scan with the older marks still in place.
In particular this return does not jump back to a later
site or erase j. The argument applies repeatedly to the
finite prefix. If no exit occurs, the scan reaches the
restarted value at j, exactly its default. For an empty
prefix this is immediate. This proves the claim.

Finally follow the unmarked walk. Every ordinary body passes
its input. At each selected site whose predecessors in W
passed, apply the claim with no older marks. The first
failure gives b. If none fails, the last previous gives x.
Hence the compiled row succeeds **exactly** under the stated
universal requirement. The proof counts a site by the
walk, not by the number of times some term is evaluated.

## 4. Example and a precise limitation

Take vertices 0 through 4 in allocation order. Select
0 and 1 by their letter. Let V begin at 3 and H at 4.
Here are the full lists in the example.

| Site | Control a | Data c | Data e |
|---|---|---|---|
| 0 | empty | empty | empty |
| 1 | 0 | 0 | empty |
| 2 | 1,0 | 1,0 | 1,1 |
| 3 | 1 | empty | 0 |
| 4 | 2,3,2 | 0 | 3 |

At each body read c then e, without recursion. Use +
for a c event at the marked site, − for e and − by
default. Both modes test just 1 and 0.

* W is `4,2,1,0`. For 1 the first event comes from c
  at 2. For 0 it comes from c at 4. Both are positive.
  The common test in V fails at 0 through e at 3.
* Change just the control list at 4 to `3,2,2`. The same
  selector members, even with the same multiplicities, now
  give W equal to `4,3,1,0`. No event at 1 appears in its
  W test. This fails by default.
* In the original example the control edge 0 to 2 skips 1.
  Moreover a data reference from 4 to 3 can enter a site
  not on W. Replacing a data list by its first entry or
  restricting intermediate data events to W would change
  the test.

This construction reads a first **incoming** reference in
the original allocation order. The clock construction asks
about first **outgoing** recipients in visit order. Even when
V respects all selected edges there may be other recipients
interposed between consecutive walk members. A conversion
between these two uses of first would need another argument.

## 5. Checks

Run from the root with Python 3.9.6 and the standard library.

```sh
python3 -B experiments/closed_children_overnight/j_five/walk.py
```

The [checks](walk.py) construct closed terms and compare
a direct graph calculation, β-normal η-long readback and
a separate finite evaluation. There are 12 examples with
three ports, including an empty control for vacuous universal
tests without the separate nonempty requirement. All 228
structural rows pass. Of 528 V tests 266 pass. Of 528 walk
tests 256 pass. The two modes disagree in 42 comparisons.
The controls include all sites selected with no data
exits through length six. They exercise nested restarts
with both defaults. Seven small positive and six negative
products are checked by normalization. These bounded checks
do not prove the general extraction or the induction.
No independent review or Lean verification is claimed.
