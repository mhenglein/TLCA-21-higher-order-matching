# Ordered shifts at two binary slots

22 December 2026. Ordinary mathematical review of §23.3 on the
[issue 9 draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7931247609).
The [original twelve fragments](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/provisional-2026-12-21)
remain available in their submitted order. The integrated argument
starts with [OC](order-five-j.pdf#page=340), then
[MC](order-five-j.pdf#page=345). [Section 23.4](order-five-j.pdf#page=352)
follows it.

## What is sharp

Use the list problem of §23.3 with a single productive name, one spare
ground name and two binary slots. Keep both arguments, all saves, literal
fields and unrestricted arguments to the observer. Count written calls
on a branch in the long answer. Take the worst *finite minimum* over
solvable lists of at most q requests.

| q | 0 | 1 | 2 | 3 | 4 | 5 | 6 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Interleaving allowed | 0 | 1 | 2 | 3 | 3 | 4 | 4 |
| Serial only | 0 | 1 | 2 | 3 | 4 | 5 | 6 |

The table holds when the inside shifts are ordered. It still holds
when all ordinary readings in each column agree in their first
direction and the pairs of ranks form a componentwise chain.
Ignore the literal flag in computing rank. Use the number of initial
directions before a dash or guard, and 3 for a save or a projection.
The two unstarred rows `(+ll, !)` and `(+lr, !)` both have ranks
(3, 0) and admit the same before hit. Their inside tests
`λx y. x (y p b) b` and `λx y. x (y b p) b` hit opposite singletons.
Thus the [weaker hypothesis](order-five-j.pdf#page=346) really adds lists.

At three slots a chain on inside shifts alone can have a solution
without a serial one. The number 69 in the order theorem is a sharp
**serial** bound under the stronger order on erasures. For arbitrary
three-slot lists the [original lower bound](order-five-j.pdf#page=314)
of 8,806 has since been raised to [15,559](three_slot/README.md).
This extension decides neither the unrestricted maximum at three slots
nor general order-five matching. The latter is undecidable by Tsukada's
result. Full verification of the proposed decision for the fixed target
J remains open.

## What the proof needs

* In [the quiet tuple proof](order-five-j.pdf#page=341) name **written** callback heads
  before substitution in the same expression. Compare the two lists
  of erased values entry by entry. A marked index can have many
  residual copies. After erasing every other index, the arguments at
  the written head contain only erased heads. The open ground result
  must already supply the observer before assigning the surrounding
  ground variables.
* In [the order check for RP3](order-five-j.pdf#page=343), new history
  t extends a single miss in the constant-field recipe. All proper
  prefixes have already been expanded. Write both erasures with the
  same context, once filled by b and once by the fixed reply with
  still undetermined continuations b. The increase holds before and
  inside on every assignment, so the relation lemma applies under
  binders. This covers callbacks with their own observer tests.
* In [the packed example](order-five-j.pdf#page=344) the guards on
  rows 1 and 2 at a z root cannot pass. Both must hit. A bare hole
  fails the fresh pin, so the two arms must both start with w.
  Row 3 then misses. The 244 probes in the guard check lose a row
  in 207 cases and pass all rows to the same hole in the other 37.
  Use the single productive name in (OC6) for the
  [least arity claim](order-five-j.pdf#page=352). The earlier
  (OC4) uses two names.
* For [the direct step](order-five-j.pdf#page=346), substitute into
  **all** uses of the same name in an arbitrary successful ground
  body. Separate the two guard sources before normalization. The
  marked terminal chooses one column. The choice persists when the
  other rank increases. The calculation combining the two possible
  leading guards treats constant callback roots by productivity and
  tests a guard body at its fresh pin. The [case split](order-five-j.pdf#page=347)
  gives a useful first probe on the whole list. Repeat on the still
  solvable suffix. No size bound on the original solution or enumeration
  of solutions enters this proof.
* In the [second proof](order-five-j.pdf#page=348) use the (F5) plans
  before discarding sets by containment. After exchanging both columns
  and slots, the first fresh variable demand may be the root. If a
  previous fixed turn is desired, insert a fresh oldest block
  `Y(λf h. f W b)`. Every fixed reading starts left and the selected
  arm ignores its mate, even for an initial literal or a save. This
  returns the old W. There is no bound on the prefix in this use of
  necessity. The empty sequence of fixed turns is already allowed.
* In the [left-only case](order-five-j.pdf#page=349) remove only
  the (0, 0) requests. Keep the tree, unused branches, block numbers
  and prefix. The next demand after the first left turn is its mate
  in that very block, even for a literal first field. This excludes
  kind 0, the reading `l-`. Add `(!l, -)` only when testing the
  resulting step. Without a kind d row the direct set applies by
  the remaining kinds alone. Restoring the dropped rows keeps a genuine hit.
* The [upper bound](order-five-j.pdf#page=349) combines a lower
  indexed probe with index 2 from the same column, across the
  intervening context. A unary ground context on denotable assignments
  is observationally the identity or a constant. The comparison only
  has to preserve old hits, including under older binders. Its charge
  bounds the calls on any one branch. Separate finite certificates
  check the same costs.
* In [MC5 and MC6](order-five-j.pdf#page=351), an unfilled address
  denotes a function applied to all its in-scope block slots. Filling
  it by abstraction over those slots substitutes the intended tree
  at every residual copy. A bare ground variable would lose this
  access. The prefix, pruning, padding and demanded-address arguments
  are necessary for the lower bound. Counts alone say nothing about
  coverage of arbitrary successful terms.

## Evidence and limits

Independent readers checked the marked index and RP3, the two
applications of (F5), the direct proof and the charge argument. A
second pass checked the constant-root cases, one-way hit comparison
and guard pruning. A separate reader compared the (F5) plans with
both_fixed.py and audited the two boundary cases on the integrated
text. This supplementary proof uses the ordinary necessity half of
(F5), including the uniform prefix and pruning lemmas. The 145,600
positive checks of the maximal sets by both_fixed.py do not prove
necessity. The direct step proof is independent of it. The following finite checks are separate. Run here
with Python 3.12.5 and assertions enabled.

```sh
python3.12 -B both_chains.py
python3.12 -B both_shift_serial.py
python3.12 -B both_shift_counts.py
python3.12 -B both_guard_order.py
python3.12 -B both_monotone.py
python3.12 -B both_fixed.py
python3.12 -B both_ordered_extra.py
```

[The five-row search](both_monotone.py) uses 4,177 productive
representatives, 1,708 individually solvable ones and 587 normalized
rows. It checks 3,522 probe entries. The 474 plans split as 1 direct,
160 U and 313 Z. The three path tests have 40,290, 4,695 and 3,220
cases. Of 245 schedules, 165 have length at most four. The two
support computations give 28 and 34 maximal supports with 10,020
and 12,494 typed applications respectively.

[The extra check](both_ordered_extra.py) tests the two-row strictness
witness using the typed normalizer. For the three lower certificates
it uses a separate lazy interpreter for these unstarred readings.
The five-row example uses neither saves nor projections. At a second
guard under a guard, the inner result cannot be the fresh pin. Stopping
there removes demands whose answers cannot matter. The two recurrences
give the same answer for all three obstructions.

| Rows of MC5 | Blocks | Stop at the second guard | Evaluate its body | Successful stops |
| --- | ---: | ---: | ---: | ---: |
| 1, 3 | 1 | 5 | 5 | 0 |
| 1, 2, 3 | 2 | 25 | 29 | 0 |
| All five | 3 | 358 | 400 | 0 |

All seven commands passed. The extra check also passed with Python
3.9.6.

A separate attempt to find counterexamples to necessity by bounded
search was stopped. At four blocks it finished only 4,960 pairs
with a forced immediate mate and 494 with a variable root. It found
no contrary witness in those subsets. The 50 positive controls
succeeded. Incomplete searches, including the five-block exclusions,
are **unknown**. These auxiliary runs are not used in either proof.
None of the checks is a Lean proof. There is no claim of independent review
of every prior lemma, or of a full verification of this manuscript.

## Rebuilding the draft

The linked scripts in the PDF use the original fragment revision
58bf79398b447577e57af09604aa008056090e64. The supplementary interpreter
is linked above. With Tectonic 0.17.0 and the TeX resources already
cached, use a temporary directory to keep the build files separate.

```sh
d=$(mktemp -d)
cp order-five-j.tex "$d/"
(cd "$d" && SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex)
shasum -a 256 "$d"/order-five-j.{tex,pdf}
```

The 485-page build has source SHA-256
`a6c014dada26e6b665112cae3425f612d86f28c2ba2363ec2c141eb9b963e36e`
and PDF SHA-256
`b7f6d20506c34db77f30bdc5945f71d563b2590b70e497297e503e06e01320b0`.
