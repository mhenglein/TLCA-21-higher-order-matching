# Checking Section 23.2

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7887033732) · [Revised argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/974002b0f0102a6ba3bd6a2a426740c9662e3a82/experiments/closed_children_overnight/j_five/order-five-j.tex#L8499-L8888) · [Reading copy](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/974002b0f0102a6ba3bd6a2a426740c9662e3a82/experiments/closed_children_overnight/j_five/order-five-j.pdf)

**Result.** For positive lists at `J = λg.g (λv.v)`, one atom of order
one and unknowns of order at most five, the [finite test](order-five-j.pdf#page=93)
decides a supplied budget. It also gives the least possible depth
within that budget. This part uses Sections 2–3. The [least uniform budget](order-five-j.pdf#page=94)
for all accepted lists still uses [Theorem 23.1](order-five-j.pdf#page=84)
and the [basis and cut argument](basis_review.md). The conclusion
concerns the stated menus and request indices. The general decision
argument is a draft. There is no Lean proof of this step.

## What survives a reduction

In the [earlier paragraph](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/e8617379978a502e86b0340b9f217cf23fe40bf2/experiments/closed_children_overnight/j_five/order-five-j.tex#L8499-L8545)
the main question was whether merging names could lose an answer or
silently lower its price. The [column rule](order-five-j.pdf#page=92)
uses the whole typed assignment to all incoming rows, including the
pin that marks a local source. An equal pair cannot contain this pin.
An original request index stays attached after erasure.

* **To fewer names.** Keep the first variable of each type and
  column. Replace each omitted variable by that representative.
  Projections select exactly the old child. A fresh test erases the
  old source and assigns the entire new block before any new comparison.
  Copying the retained entries back recovers each row, so two distinct
  child rows cannot accidentally become equal.
* **Back to the original names.** Keep every physical binder. Use the
  retained names for the reduced proof, weakening under unused ones.
  Recompute the map independently at every child. This preserves
  the ground heads, the entry counts and the cut cost in both directions.

For a fixed derivation the [cut rule](order-five-j.pdf#page=92) takes the
larger of the local count on entry and the **sum** of child costs.
Take each written child once, even for repeated states. A cut can
stop earlier on one branch. A local row still counts at the entry
where it discharges. A loop with no finite proof cannot mark itself.
On an empty child the least depth still depends on the actual
available heads. In the pure case first check inhabitation at the
original type, including when there are no requests.

The [branching examples](order-five-j.pdf#page=93) give two checks on
these choices. At order four a single request forces m identical
child states and cost m. At order five one row discharges immediately
and m others split over m children. The minimum is m+1. Adding the
entry and the children would charge at least 2m+1. Erasing the pin
before comparing columns would lose distinct ground variables.

## One source for a common term

Here a source is the argument position that supplies the surviving
observer or pin. Remove those names and read the resulting arguments
at the inside level. This gives the **dark tuple**. Keep one choice
of source coordinate for every group with the same dark tuple, across
levels and across all lists that must use the same term. This does
not combine their budgets or menu choices.

For a successful proof, leave just its chosen coordinate intact.
The resulting trial still hits and still has the original dark tuple.
In this trial the surviving occurrence has to be in that coordinate.
[Lemma 2.3](order-five-j.pdf#page=6) forces the same written occurrence
for all successful trials with the same dark tuple. Hence the same
coordinate already works in every copy, with no increase in cost.
The [revised rule](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/974002b0f0102a6ba3bd6a2a426740c9662e3a82/experiments/closed_children_overnight/j_five/order-five-j.tex#L8510-L8535)
enforces this agreement at the start.

For example, let a be the before hit. On two ground inputs, the
lists `{(a,a),(a,b)}` and `{(a,a),(b,a)}` each have cost zero.
The first requires the first projection and the second requires
the second. Both have the same dark tuple `(b,b)` throughout. No
common term exists. With another parameter supplying a choice
of projection, the dark tuples can differ and the term can use
different sources. The [source tests](least_compare.py#L56-L81)
check both cases.

A consequence for the loop control is easy to miss. The earlier
example `(I,a,b)`, `(I,b,a)` already fails the source check. To
exercise least closure, append `I` to the first and the constant
miss to the second. Now the dark tuples differ, but the only
head serving both is the first identity. Its child repeats the
state. No round can mark it.

## One term can have several proofs

The [common witnesses](order-five-j.pdf#page=94) argument keeps separate
budgets and menu choices for each list, with one head and one set
of physical binders. A round counts one ground head, including an
actual filler when the child has no tests. For a family of lists
one can decide whether a single term serves them all at their
respective minima. Testing subfamilies and taking a minimum cover
then minimizes the number of terms, and among ties the maximum depth.

In the [three-term comparison](order-five-j.pdf#page=95), the three
maximal supports already force three terms. The terms Z, P and E₂
cover all 13,184 accepted lists and have worst cost five. Replacing
E₂ by E₃ attains the minimum on each list. It saves one on exactly
512 lists. These contain one of the four before V or W requests,
both inside W requests and any subset of seven other entries.

| Budget | Feasible lists | Inclusion-maximal feasible lists |
| ---: | ---: | ---: |
| 0 | 5,632 | 2 |
| 1 | 6,624 | 6 |
| 2 | 9,120 | 12 |
| 3 | 11,648 | 12 |
| 4 | 12,928 | 7 |
| 5 | 13,184 | 3 |

The counts are for both solution conventions. At budget one, the
before U entry cannot coexist with an inside W in a maximal list
outside the supports of Z and P. That case explains why the first
increase gives four extra maximal lists.

Take the before (V,0) and both inside W requests. On each pair, one
term of depth five achieves cost one by choosing the order of the two
pins for that pair. If the proof for each request must stay fixed
across pairs, the three requests must fit together. On a chain any two
charges at a node already violate one of the pairs. This requires depth
seven. The separate menu choices in the vector calculation matter.

## Independent checks

Two Codex readers separately checked the [starting text](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/e8617379978a502e86b0340b9f217cf23fe40bf2/experiments/closed_children_overnight/j_five/order-five-j.tex#L8499-L8545).
They asked for exact row and column definitions, explicit accounting
on entry and both directions of the reconstruction. Both read the
[expanded argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/17b01ec00312bc6fd13efd31e8150827ae23b789/experiments/closed_children_overnight/j_five/order-five-j.tex#L8499-L8853).
One traced erasure, binder scope and the two branching families. The
other checked the cost and depth calculation, the finite cover and
the counts for the three terms.

The second reader asked whether separate source guesses could
serve two copies of one request on a common term. At that revision,
the [root enumeration](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/17b01ec00312bc6fd13efd31e8150827ae23b789/experiments/closed_children_overnight/j_five/least_budget.py#L159-L169)
tried incompatible guesses too. The joint head rule still required
one body. A successful proof of two incompatible guesses would
contradict Lemma 2.3 on that body. The earlier search also rejected
the two-projection conflict above. This exposed a missing explanation
and unnecessary choices. It did not produce a false acceptance.

The [revised vector rule](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/974002b0f0102a6ba3bd6a2a426740c9662e3a82/experiments/closed_children_overnight/j_five/order-five-j.tex#L8782-L8818)
uses one source coordinate per dark tuple from the start. It keeps
the costs and menus separate. The [replay](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/974002b0f0102a6ba3bd6a2a426740c9662e3a82/experiments/closed_children_overnight/j_five/least_budget.py#L282-L296)
also checks each answer on the original representatives with all
sources erased and with each coordinate alone.

**Scoped review passed.** Both readers rechecked the change at
`974002b0f0102a6ba3bd6a2a426740c9662e3a82`. They confirmed that
the common body already forces agreement, so the new source rule
does not discard a witness. They checked the source tests by reading
the code. The runs below are separate evidence. This was a targeted
AI review of Section 23.2, without a full review of the earlier
decision, the later bounds or the implementation.

## Verification

**PASS.** From a clean Git export of [the revised paper and tests](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/974002b0f0102a6ba3bd6a2a426740c9662e3a82)
I ran all 54 Python entry points below, one at a time, with a
24-second limit per script. Python 3.12.5, standard library. The
new tests are deterministic.

| Check | Evidence and limits |
| --- | --- |
| [Tables](least_tables.py) and [budget search](least_budget.py) | Generate callback classes by closing under repeated reads. Check representatives on typed arguments. Use separate list budgets, reconstruct all binders and normalize the answer on the original inputs. The code shares the term syntax, observers and pure inhabitation helper with earlier work. |
| [Boundary cases](least_checks.py) | All 59 cases agreed with [literal menus](budget_reference.py) and [the optimized search](bounded_returns.py). There were 40 successes. Compared 5,568 child matrices from 696 abstract matrices with repeated columns, including coincidences after erasure. Tested unequal depths, cyclic failure, empty pure children, labels and identical siblings up to m = 4. For mixed discharge tested the exact thresholds for m = 1, 2 and typed probes for m = 1 through 4. |
| [Common bodies](least_basis.py) | Checked the table above on fixed terms and the pair schedules on 558 chains through depth seven. The joint search rejected depth four for the three pairs and returned a term at five. The single list of three first reached cost one at depth seven in each convention. |
| [Source and empty cases](least_compare.py) | The [source check](least_budget.py#L143-L166) tests the full input, all sources erased, and every coordinate in isolation. For empty lists at all 186 types through six arrows and order five, pure search rejected 55. It found 110 terms of depth one and 21 of depth two. The spare gave depth one throughout. |
| [Direct comparison](least_compare.py) | The new tables matched 771 profiles in 32 type and level cases against the older method that removes a read slot. Compared every pair of distinct singleton requests from 24 labels, each budget zero or one, in both conventions. Fixed syntax and joint search agreed on 2,208 cases. Least depths one, two and three occurred 528, 152 and 110 times. The other 1,418 had no witness through depth three. |

**Limits and failed attempts.** Early searches exhausted a 35,000
move allowance. These were inconclusive. The small checker rejects
menus that no tuple can pass, since restoring sources in the actual
callbacks preserves their hits. It discards a menu if a proper
subset is also legal and sufficient. Restriction gives the same
body at no greater cost. The three-pair product still exceeded
the allowance without a depth cap. Its reported result uses depth
five and checks all smaller depths by round. This suffices to
verify the first success. It does not measure the unrestricted
size of the product search. The first attempted count at budget
one included U among the five choices. The direct check exposed
that extra case. The count above excludes it.

From `experiments/closed_children_overnight/j_five` the three new
entry points are `python3 -B least_checks.py`, `python3 -B least_basis.py`
and `python3 -B least_compare.py`. To include the earlier checks run

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
least_compare
least_checks least_basis route_cost triangular_cost
basis_checks basis_five basis_cost basis_budget cut_peak listed_weights
lists_prepare lists_fields lists_replay lists_menus
uniform rows support origins one_class
bounded_returns budget_reference word_replay
decision_trees decision_parts decision_exits decision_insert decision_keys
decision_trace decision_scope
word_sites word_blocks word_roundtrip two_pass word_joins
diagram_readings restore offers centres end_calls
piece_filter payment_tracks reference_piece early_cut payment_roots
cut_copies cut_bound successive first_label_bound
physical_firsts phase_blocks supply_binders supply_restart supply_layers
""".split()
for name in names:
    subprocess.run([sys.executable, "-B", name + ".py"], check=True, timeout=24)
PY
```

**PASS.** Tectonic 0.17.0 reproduced the committed 214-page PDF
byte for byte from the LaTeX alone with cached resources. Inspected
pages 92–95, 210 and 213–214.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 |
| --- | --- |
| [LaTeX](order-five-j.tex) | `806c6aa4bd774ccc2410e5527100aca20233865e6cf0e100bb768b420040ab28` |
| [PDF](order-five-j.pdf) | `a60686050a436610f5a7fab30257aa1eb3f9935b0dffe968e9cec9cd1925c09a` |

**NOT RUN.** Full repository reproduction, Lean compilation, kernel
replay and Nanoda. These tests neither establish the earlier word
decision nor settle unrestricted matching.

## Next question

[Section 23.3](order-five-j.pdf#page=96) asks for the least sufficient
length of the uniform prefix of calls. Check both directions of
the finite search on productive supplies, including padding with
unused calls and the zero-length prefix for an empty list. This
parameter differs from the cut cost here. The passage from list
depth to equation depth in [Section 23.4](order-five-j.pdf#page=96)
also needs a separate check.
