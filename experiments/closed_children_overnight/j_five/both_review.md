# Two arguments at two slots

20 December 2026 · [Scope on issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7891222314) · [Working paper](order-five-j.pdf) · [Editable LaTeX](order-five-j.tex) · [Earlier results](remaining_review.md)

**How many calls must be written on a branch?** Some lists of
productive requests require **five** at two slots. That rules
out 2 · m! as a general upper bound. If every observer in each
long supply occurs as `g I`, the exact maximum at two slots is
**four**, even with arbitrary saving and reuse of arguments.
Both results are independent of the proposed word decision.
The maximum for unrestricted requests remains open here.

Use [Section 23.3](order-five-j.pdf#page=99) with one ground
type o of order one, the spare b and positive before tests at
`g I`, where `I = λp:o. p`. A single answer uses Y of type
`((P → P → o) → o)`, with `P = o → o → o`. Each request supplies
an expression for Y over b and g which returns the value of
every constant callback, including after shift. The answer may
use only Y, b and bound variables. We minimize the maximum
number of Y heads on any branch of its β-normal η-long body.
[Lemma 4.1](order-five-j.pdf#page=12) and the padding argument
in §23.3 reduce this exactly to one prefix and one pruned tree.
This differs from counting visits or simultaneous returns.

## Five are sometimes necessary

The [seven requests](order-five-j.pdf#page=106) and tree (B5)
give a common answer. Rows 1 and 2 force two blocks whose x
appears first. Rows 4, 5 and 6 force two whose y appears first.
With just these blocks, the next mate on the right must serve
rows 4 and 7 in incompatible ways. The [replay argument](order-five-j.pdf#page=107)
checks the cases where a restart rebuilds younger blocks. It
does not assume the order of first use is the binder order.

Removing any row admits four calls. This says the list is
minimal by inclusion. A different list might force five with
fewer requests. A second shortest solution has only four
distinct blocks on its rightmost path. Multiplying five by
the number of ordered prefixes on that path would require a
new argument.

## Four suffice when the observer is always applied to I

First take ordinary direction words followed by a single
fixed outcome. A completed tree asks for the next letter of
one of two words and stops at the first end it reads. Each
direction need be used at most once in a word. The
[four-call construction](order-five-j.pdf#page=108) uses
one pair of calls for each word. One reads the current
direction. Its partner remembers the first. The [six requests](order-five-j.pdf#page=109)
in (B4) require four by a finite exhaustive argument.

For [arbitrary saved arguments](order-five-j.pdf#page=110),
replace `g I` by a ground letter. There are two tests for a
callback, according to its first slot. Each gives a chain
ending in that letter, b or an earlier bound variable. In
the third case the reconstructed chain contains neither
ground letter. Extend every path to use both fields of each
primary block. At the primary block for the hit, substitution
eliminates every b leaf. This covers references to earlier
arguments, even across several nested calls.

A call below g can require *its own* fresh variable. Treating
that application as a ground letter would lose the distinction.
Rows 1, 2, 5 and 7 of (B5) use such tests. The
[same call minima in pure equations](order-five-j.pdf#page=122)
follow by §23.4 with one unknown of order five used many times.

## Verification

Run from this directory with Python 3.9 or later, without `-O`.

```sh
python3 -B both_five.py
python3 -B both_saved.py
```

[Checks at ec8191c](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ec8191cd732c6d8dd2274be24c1244bc225a4d52) use the existing term constructors, type checker,
normalizer and [open-hole test](prefix_four.py). The plain
decision-table check uses a separate restart interpreter.

| Check | Result |
| --- | --- |
| [B5](both_five.py) | Two five-call witnesses and seven four-call deletions. At lengths 0–4 the search visits 1, 5, 21, 120 and 3,263 partial trees with no success. |
| [B4](both_five.py) | Four-call witness and six three-call deletions. At lengths 0–3 the search visits 1, 5, 73 and 23,371 partial trees with no success. |
| [Equation transfer](prefix_equation.py) | Closed and open solutions of one equation for each list pass. The two negative controls per equation fail as expected. |
| [Ordinary words](both_five.py) | All 4,232 decision tables on 25 word pairs agree with the printed trees in the restart interpreter. Four sample tables also pass all 100 literal typed checks. |
| [Saving an argument](both_saved.py) | 880 literal normalizations. Both orders of the slots, either saved argument, four chain lengths and every binding depth in each chain. |

The searches have no fuel cutoff. Only the first currently
demanded hole is expanded. On a permanent miss the whole
subtree of completions fails. Every unused pair at the
demanded hole is tried. The depth bound follows from pruning.

Two independent AI readers checked the ordinary arguments
in separate passes. One examined the forced turns and
rebuilds in (B5), then the chain reconstruction and elimination
of b. The other checked the four-call compiler, repeated
letters and the lower-bound recurrence. The latter flagged
that p can be a constant hit inside. The text now includes
this case. Review did not cover the full paper. There is no
new Lean proof, kernel replay or Nanoda audit here.

**Next question.** Can every successful two-slot list with
calls below the observer be solved with five blocks? Any
upper bound must respect the identity of the source of a
fresh variable through restarts. Testing decision tables for
the two unmarked words alone cannot do this.
