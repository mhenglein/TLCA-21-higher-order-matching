# A reference may move across a selected position

A correction to the [saved-word proof](saved_words.md#ordinary-child-at-s-or-higher)
as used in the [proposed order-five bound at J](two_pass.md).
This is an ordinary argument for review.

## Which position moves?

An added end selection reserves an unused part q just
before its new block containing the mark m. If the reading
of m survives, this physical part survives too. The
**displayed first** q need not stay next to m. In particular
it need not stay on the same side of every later selection.

Suppose a later call puts a gap l before a position b.
The letter b here denotes a position, not the ground spare.
Identify l with q by common filling in the base diagram.
This is a minimum. Here are the two lists before a scan at b.

```text
physical          l b q m
first positions   q b   m
```

The displayed q moved across b. The newly inserted l need
not have existed at the earlier snapshot. So treating the
two sides of b as separate descendants and claiming that
the displayed reference must be on the very side of m
would be wrong. The physical reserve alone does not prove
that stronger claim. The example does not refute the
comparison on the whole word.

## One piece across a bounded scan

Use a piece for each appearance at a concatenation.
In every scan here, **keep each input piece on one track**
up to a possible prefix cut. The scan can split the
diagram's ordered entries at the bounded selection, inserting
new lines at the triggering positions in their actual orders.
Concatenate those entries within the same piece. Use a fresh
initial piece for initial emissions if needed. There is no
requirement that the different intervals between selected
positions become different tracks or different descendants.

This is available for the exact [bounded operators](bounded_choices.md#computing-the-outer-word)
at J. They concatenate whole ordered words and impose
unions on sets. The other bounded steps are prefix cuts
or [individual scans](word_joins.md#one-exceptional-scan).
In particular there is no operation lifting out a middle
interval and dropping an earlier one from the same word.
The diagram can always refine entries within a track by
the [cut rule](runs.md#operations-on-these-descriptions).
Track the [corresponding pieces](piece_filter.md) on
all prefix copies too.

## Invariant and payment

At the birth of the added m record the triggering point q
on its piece. On every surviving appearance from that piece,
the displayed first reading of the reference is still
present **no later** than the physical reserve preceding m,
whenever that m survives. No other selection cuts between
the reserve and the added block. To see the invariant use
the following induction.

1. Reserve all final requested positions in advance, with
   an adjacent spare at each constituent used in the added
   selection. At a later common filling, a constituent can
   move the first reading only earlier on that piece. At
   later subdivisions reserve the indicated residual part
   in the same order at every constituent.
2. A scan keeps the order of all unselected positions
   up to the cut. The reserve is not selected elsewhere.
   An earlier displayed reading remains in this same piece
   even if the scan inserts positions between it and m.
   A cut removing the earlier reading would also remove m.
3. A whole-list join transports each piece in order on
   every copy. Even if an earlier occurrence in a different
   piece supplies a name on the whole word, we retain
   first occurrences **per piece**. There is no obligation
   to use the other piece as reference for this one.

When a later payment has a slot strictly before every
retained first reference on the indicated pieces of a
word, it is therefore before every surviving m there.
Presence on these pieces gives the needed upper estimates
for subsequent set and bit updates. In the coverage proof
separate reserved positions are used with their own
orders, without imposing a later identification with an
unrelated earlier gap. Copies representing one old position
must give its old first comparisons on each piece.

This repairs the location argument without increasing the
count of pieces. It uses the whole-word joins in this
application. It gives no proof for a calculus able to take
a proper middle segment as the input of a later join.

## Checks

Run `python3 -B reference_piece.py`.
The [test](reference_piece.py) finds 30 orders straddling
the selected b in 120 orders of five blocks. Across
36,720 tests with scans, cuts and repeated pieces, 15,120
retain a mark. The strict comparison implies the actual
payment in every case, with 9,048 payments of a retained
mark. The test can be strictly stronger than comparing
to the mark. This does not test the full matching algorithm.
