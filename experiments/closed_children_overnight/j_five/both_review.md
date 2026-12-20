# Two arguments at two slots

20 December 2026 · [Scope on issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7891222314) · [Working paper](order-five-j.pdf) · [Editable LaTeX](order-five-j.tex) · [Earlier results](remaining_review.md)

**How many calls must be written on a branch?** At two slots
the exact maximum is **six** for paired strings with calls
inside the observer. This extends to certain projection
endings. It proves **at least six** for unrestricted requests.
If every observer in the long supply is
applied only to the identity, **four** is sharp even with
arbitrary saving and reuse of arguments. These results do
not rely on the proposed word decision. The unrestricted
maximum remains open here.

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

## Six are necessary and sufficient for paired strings

Use [the two strings](order-five-j.pdf#page=113), one for each
slot read first. Each letter is a left or right turn followed by
a new call to the same callback. A dash gives b. A guard `!`
introduces a fresh variable under g. Any word may follow it,
ending at that variable. Both outer fields ignore their arguments.
Solutions still have the full syntax of the question.

[Seven requests requiring six](order-five-j.pdf#page=111) have
a common answer (B6). With five blocks, three different first
uses of x and two of y exhaust the available blocks. The
[final conflict](order-five-j.pdf#page=112) leaves no choice for
the next slot. Rebuilding the blocks after an earlier change is
essential. The argument applies to every possible solution by
padding and pruning. Each proper sublist admits five calls.
The bare dash in row 3 is essential. Changing just that field
to `rl-` lowers the minimum to four.

For the upper bound, translate to two order-three parameters.
A first use can expose a guard. At the next use all surviving
rows have a first letter, which one call identifies. The remaining
one-letter operation needs at most one further use. This gives
three per parameter. The [simultaneous induction](order-five-j.pdf#page=115)
is important. Substituting for one parameter can place two
branches for the other in series. The proof bounds both parts
together, starting from the root.

## Which saved arguments also work?

[Projection endings](order-five-j.pdf#page=116) may return
either argument. A request can do this directly or after one
turn. This also covers a value carried through any number of
calls in the same direction before being used. The proof tests
an earlier binary slot on an actual projection when needed.
At a final use it separates a function argument and two
ground arguments. Only one of those parts matters on each row.

[Two failed substitutions](order-five-j.pdf#page=118) explain
a limit. A saved value passed through the other direction
can make two parts interact. Replacing the inner call by
application to the outer argument then loses a hit. Repeating
a direction before the final projection can also lose the
fresh variable. These examples refute that way of extending
the proof. Neither example requires seven calls.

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
[same call minima in pure equations](order-five-j.pdf#page=130)
follow by §23.4 with one unknown of order five used many times.

## Verification

Run from this directory with Python 3.9 or later, without `-O`.

```sh
python3 -B both_five.py
python3 -B both_saved.py
python3 -B both_six.py --audit
python3 -B both_projection.py
```

[Checks at 5928b2f](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/5928b2f03b176316c813411b22203221a371dfc6) use the existing term constructors, type checker,
normalizer and [open-hole test](prefix_four.py). The plain
decision-table check uses a separate restart interpreter.

| Check | Result |
| --- | --- |
| [B6](both_six.py) | Six-call witness and seven deletions at five. At lengths 0–5 the search visits 1, 3, 7, 30, 542 and 112,363 partial trees with no success. At five the independent replay makes 603,283 direct checks. |
| [Projection endings](both_projection.py) | 1,404 expansions on pairs of arms and 1,404 same-direction captures at both levels. The expansion strictly improves 72 of the before tests. The two broader substitutions each turn a hit into a miss on literal terms. |
| [B5](both_five.py) | Two five-call witnesses and seven four-call deletions. At lengths 0–4 the search visits 1, 5, 21, 120 and 3,263 partial trees with no success. |
| [B4](both_five.py) | Four-call witness and six three-call deletions. At lengths 0–3 the search visits 1, 5, 73 and 23,371 partial trees with no success. |
| [Equation transfer](prefix_equation.py) | Closed and open solutions of one equation for each list pass. The two negative controls per equation fail as expected. |
| [Ordinary words](both_five.py) | All 4,232 decision tables on 25 word pairs agree with the printed trees in the restart interpreter. Four sample tables also pass all 100 literal typed checks. |
| [Saving an argument](both_saved.py) | 880 literal normalizations. Both orders of the slots, either saved argument, four chain lengths and every binding depth in each chain. |

Every search expands one demanded hole. A permanent miss
rules out every completion. The depth bound follows from
pruning. The checks for (B4) and (B5) try all unused pairs
at the first demanded hole. For (B6) the search uses the
long forms of the rows to find a hole with few viable
choices. The `--audit` run checks every split with the
independent open-term normalizer. For each split a literal
row forces the chosen hole. For every excluded unused slot
another direct check establishes a permanent miss. If a
normalization limit is reached the script aborts.

Two independent AI readers checked the ordinary arguments
in separate passes. One examined the forced turns and
rebuilds in (B5), then the chain reconstruction and elimination
of b. The other checked the four-call compiler, repeated
letters and the lower-bound recurrence. The latter flagged
that p can be a constant hit inside. The text now includes
this case.

For (B6) the lower-bound reviewer first tested the altered
row 3. After correcting it, the review found no contrary
tree. The paper now states the precise reset invariant and
the check retains the altered row as a control. The upper-bound
review prompted explicit inductions on substitution into a
whole term and recursive elimination. On recheck the reader
confirmed that calls after instantiation are outside the
written cost. The saved-argument review led to an explicit
statement of the comparison under binders and a check of
the constant-hit case at each level. The two failed
substitutions were checked against the formulas and literal
terms. Review did not
cover the full paper. There is no new Lean proof, kernel
replay or Nanoda audit here.

**Next question.** Can every successful two-slot list with
both fresh-variable tests and saved arguments be solved with
six calls? The proof handles the listed projection endings.
The two losses above show where it still needs work.
