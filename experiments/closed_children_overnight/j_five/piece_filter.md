# Prefix tests when a word repeats a piece

A precision for the [prefix calculation](payment_tracks.md#boundary-filter),
the [saved readings](saved_words.md#rules-on-a-saved-track) and
[their use through the next interval](cut_bound.md#5-earlier-certificates-later-tests-and-termination).
Use it in the [proposed proof for J](two_pass.md).
This is an ordinary argument for review.

## Keep the piece number

Use one track per **appearance** of a piece. Pad a prefix P of
a real word W with empty final pieces to use the same piece
numbers. In each track retain the first reading of each name.
Across tracks of W retain repeats. Read the ordered lists as
pairs (piece number, gap name). This convention is for the
prefix test. A real scan still uses the first occurrence of
each selected index in the **whole** word.

At the filter require, on each demanded point, presence on
P in a piece to imply presence on W in that **same** piece.
For clearing a flag on a shortenable word require also
the converse in every piece. This specifies the position
tests in the earlier calculation. Equality of sets of
gap names in the two concatenations would be too weak.

For instance, let # stand for a pending mark, and | for the
piece boundary.

```text
W   x | #x
P   x |
```

The same name occurs on both lists, but cutting W before #
loses its reading in piece 2. That reading can occur in a
request still to be saved. With both positions required,
the per-piece test refuses to clear the flag. This refutes
a shortcut about retaining the positions. It is not an
example of a matching input decided incorrectly.

## Why the test suffices

At entry, for one label, take P through its intended
prefix and no farther. A clear flag starts it as a full
copy of W. The two concatenations of pairs remain
comparable by prefix. If a real mark of this label
survives, P ends no later than the real portion
strictly before the first such mark.

* An insertion uses identical placements on the common
  part. The first index on the whole word is known
  from that part up to each retained event. A new
  emission goes into the triggering piece. The copy
  stops before the first new mark of this label if
  reached, even inside an emission list. An old mark
  carried through a scan keeps the upper limit on
  the old prefix. The copy can outlive a cut of W,
  but only in the absence of a surviving real mark
  of the label.
* Clipping either sequence keeps the claims. A common
  split or minimum is substitution followed by taking
  first readings **within each piece**. This maps a
  prefix of pairs to a prefix. In particular a second
  piece starting with a repeat of x is not silently
  made empty. Once an index has already been used
  there is no second emission at this repeated x.
* Between intervals keep the [corresponding piece](reference_piece.md)
  through all parts of a bounded scan. Prefix
  copies scan through the common part. In a join,
  use whole pieces up to the first set flag or new
  mark of this label. At a set flag append the
  prefix pieces for that occurrence. Stop and
  pad the remainder with empty pieces. If there is
  no flag or mark use all the real pieces. For every
  repeated appearance use the same underlying
  points and keys. Auxiliary tracks are independent
  of which prefix a label retains.

At a boundary apply the filter on the finite family
actually requested, including all positions needed
for saved comparisons. No pair repeats in either list.
By comparability, pointwise inclusion in the given
direction is equivalent to P being a prefix of W.
Both inclusions give equality. Thus when clearing, all
requested pairs precede any actual first mark of that
label. Cut at the earliest required removal, keeping
all pairs. The union, bit and remaining payment tests
still apply. A gap represented by several physical
pieces uses the first position of its common filling
in each requested piece. If a later redundant occurrence
is lost it was not the required first reading in that
piece. No previously saved word is cut.

For coverage use full prefixes up to the first mark
of each label and synchronize cuts in the common part.
Every retained reading of P is then in the indicated
piece of W. A clear flag gives all the same pairs.
No condition on the relative order of two labels
with the same prefix has been imposed. The number of
tracks is already counted per piece, so the strengthened
test adds no unbounded data.

## Checks

Run `python3 -B piece_filter.py`. The [test](piece_filter.py)
uses physical repeated occurrences and an independent
scan of first positions on the prefix. It compares
87,912 prefixes, including 9,956 where the copy is
longer. Of 77,956 cases passing inclusion, 34,740
can clear by pair equality. A name-only check could
lose a requested pair in 2,434 cases. It also tests
31,968 exact updates and 1,296 joint payments with
two labels. These finite tests do not decide matching.
