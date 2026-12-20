# Checking both directions of the reduction to words

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · [Paper](order-five-j.pdf) · [Editable source](order-five-j.tex)

**Result.** In the revised draft, [Proposition 14.1](order-five-j.pdf#page=37)
gives two finite witness constructions. Neither needs a bound on the
length of a successful schedule. The two readers found no remaining
objection in the parts they reviewed. Whether the later finite
calculation decides existence of such schedules remains a separate
review question.

The target is `J = λg:(o → o) → o. g (λv:o. v)`. Its order is four
when the single atom has order one. The unknowns have order at most
five. The left term is pure, with no free names except the declared
unknowns. One capture-free substitution must solve the positive
equation up to αβη, including repeated and nested occurrences.
This is an ordinary argument on the draft branch. There is no new Lean
theorem, independent human review or change to the proposed bound.

## What has to be preserved

A word lists unary actions in the order in which a result passes
through them. An action either passes its argument or returns a
constant. A gap can take a sequence of variables. A mark needs one
variable to choose an arm. A scan supplies a block of new variables.
A placement inserts one of them at a gap. Paying a mark means using
one of these variables there and justifying the omission of its
repeated action in the scan.

| Step | Check |
| --- | --- |
| [From a term to words](order-five-j.pdf#page=39) | Start with an actual witness. Finish changing callback bodies at the original inputs. Compare the same finished body on compatible quiet inputs by extending both to their common projections. Use one direction on a request and its shift. |
| Repeated calls | Collect every required test of a written child before recursing on it once. Keep the dark prefix used at a join. A longer prefix could hide a later hit. A stronger passing child can reduce the support needed for its endpoint. |
| [One filling](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/999bae5057e95e1e412f04fd43bfe57e1d8b037c/experiments/closed_children_overnight/j_five/order-five-j.tex#L3578-L3660) | Use one image for each site on all readings. Take common subdivisions for cuts. Taking first occurrences before substitution and again afterwards gives the same first letters as substituting into the full list. Set membership and historical costs take unions. |
| Paying a split | Before thinning, put the actual variable in a private gap just ahead of the split. The two guards and mark stay together until payment. A cut needing their letter keeps the whole triple. A first placement on each word and witnesses of the set, cost and presence flags suffice after thinning. |
| [From words to a term](order-five-j.pdf#page=38) | Recover each binding by its scan and local slot. Print diagonals and full splits. Freshen only the copied internal binders. The comparison holds on every denotable assignment and its required shifts. Restoring the other arguments of a full slot preserves hits by monotonicity. |
| [Original equation](order-five-j.pdf#page=40) | Choose one preparation family and one answer per unknown across all its requests. Different unknowns can use different packed types. Unpack before removing the spare. Closed pure answers require inhabitation even for an unused unknown. Open answers may keep the spare. |

The [scope lemma](order-five-j.pdf#page=37) is needed in both
directions. Sites survive loss of their last reading. Only records
from a scan's continuing subtree can take its slots. Its own sides
start too late. At a join, a common enclosing binder can occur in
both children. A binder local to one child cannot be used in the
other. Reversing the scan puts its placements between the recorded
residual parts and its slots at the marks it paid. The remaining
parts use only enclosing binders.

The auxiliary projection queries use the project's implementation
of Vincent Padovani's cellular method. The [sufficiency hypothesis](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/CellDecision.lean#L48-L52)
is `shells P = true`. For a nonempty list of tests the two outer
abstractions agree, the collecting head is rigid and the right
arguments are bare copies of the bound pin. See [fits and shells](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Shell.lean#L10-L27)
and [terminal](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Terminal.lean#L10-L13).
No test uses the proposed decision on schedules as a subroutine.
The source check concerns that interface only.

## Where weaker checks fail

- **Callback changes.** Success on the old quiet input, even when
  both applications succeed, need not preserve the first arm.
  A shifted stop needed only below the observer can also be lost.
  [Section 8.3](order-five-j.pdf#page=24) gives both failures.
  Keeping all visited stops suffices for this local replay. The
  first pass still keeps its full lists.
- **Inner support.** A test expecting literal equality of inner
  supports failed. In [Example 13.2](order-five-j.pdf#page=34) the
  inner word is `xw`, while the probe gives `w`. The outer word
  `xyxw` already requires `x` to pass. Test equality uses ordered
  outer firsts and the union of both supports. A calculation must
  keep the particular memberships and historical bits it recorded.
- **Binder identity.** In [two nested scans](order-five-j.pdf#page=42)
  the first binary slot at each call has the same type and direction
  vector. The earlier placement uses the inner slot. Checking only
  its number and retaining the outer variable at the split gives a
  false pass. On the second request the printed term yields `g (K z)`
  instead of `g I`. Binding the split to the inner slot works.
  This refutes that weaker check for a proposed filling. The equation
  itself is solvable.

## Review record

Two separate read-only Codex reviewers examined the [starting text](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d9fa7cab74192a6eedf98b4e71fdad92ec691cfc/experiments/closed_children_overnight/j_five/order-five-j.tex)
and the [first expanded proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/da9e65c1536ddef568928ddb9556d7af83c843da/experiments/closed_children_overnight/j_five/order-five-j.tex).
One concentrated on coverage and changed inputs, the other on
soundness, joins and payment. Both asked for a more explicit
connection between sites and actual binders. An apparent own-side
payment was already excluded by the old child-only restriction.
The reviewers treated it as a request to make scope explicit.

Both readers checked the [scope lemma and reconstruction](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/3202667b93a0bc999d9c63ad7d88b2d47e3e77ac/experiments/closed_children_overnight/j_five/order-five-j.tex#L3499-L3860)
after revision. One suggested combining different unknowns into
one packed parameter. Preparation separates their lists within a
family. Only the requests for the **same** unknown must use one
body. The [last revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/999bae5057e95e1e412f04fd43bfe57e1d8b037c/experiments/closed_children_overnight/j_five/order-five-j.tex#L3840-L3862)
makes that distinction explicit. The soundness reader checked this
wording and the new [two-scan example](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/999bae5057e95e1e412f04fd43bfe57e1d8b037c/experiments/closed_children_overnight/j_five/order-five-j.tex#L4016-L4082)
against the proposed weaker rule. Neither reviewer ran the programs.
The checks below were run separately.

## Bounded checks

**PASS.** All 23 programs below ran sequentially on CPython 3.12.5
with assertions enabled from a clean Git export of
[e34c5dd](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e34c5dd1f92b99afc2e94f57b123888278d832a8).
Use this directory with [the parent normalizer](../check.py) in place.
The four new tests are deterministic. Earlier sampled controls use
the seeds in their pinned sources.

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
word_replay word_roundtrip word_blocks word_sites
rows origins two_pass first_child path_query path_split bounded_choices
choice_words word_joins aligned paired packed_heads reference_piece
piece_filter early_cut prefix_origins active_words one_class terminal
""".split()
for name in names:
    subprocess.run([sys.executable, "-B", name + ".py"], check=True, timeout=24)
PY
```

| Program | Evidence |
| --- | --- |
| [word_replay](word_replay.py) | 105 reduced callbacks in a fixed grammar and 36 quiet environments. Checked 34,020 prefixes, 2,595 replacements and 19,319 successful replays. In 4,478 replays the body changed and neither assignment dominated the other. |
| [word_roundtrip](word_roundtrip.py) | The [worked example](order-five-j.pdf#page=40) includes a nested join, 256 callback comparisons, 96 auxiliary assignments and six failures after omitting a test. Of 371 eligible choices, 192 passed the probes. All 192 printed terms passed both requests and their combined equation. No negative verdict follows for the others. |
| [word_blocks](word_blocks.py) | Checked the wrong binder, the corrected payment and failure with an actual outer placement. With two mode edits, 136 round trips passed, including 33 added private guards and 34 placements between two placements of the inner block. |
| [word_sites](word_sites.py) | Of 576 scope choices, 50 use distinct in-scope binders with the same local number. Checked 5,373 cut histories and 17,542 scans against 3,328 distinct typed inputs. In 120 inner tests, 12 raw support differences disappeared after union with the outer support. |

These programs test particular terms and finite calculations. They
do not enumerate the schedules for an arbitrary input or certify
the general inductions.

**PASS.** The [source](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/999bae5057e95e1e412f04fd43bfe57e1d8b037c/experiments/closed_children_overnight/j_five/order-five-j.tex) and [196-page PDF](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/999bae5057e95e1e412f04fd43bfe57e1d8b037c/experiments/closed_children_overnight/j_five/order-five-j.pdf)
are pinned at `999bae5057e95e1e412f04fd43bfe57e1d8b037c`.
A second build from the committed LaTeX alone in an empty directory
gave the same PDF bytes. Use Tectonic 0.17.0 with its cached resources.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 |
| --- | --- |
| LaTeX | `1aeb61fe0f8ab130d385a5b14b2fe9a106b98f6d4a4beecd0e173fac98351539` |
| PDF | `4a0c7f511e121f1935e38f9dd094506e6104a68e11127c1f0f4947e87f674b82` |

**NOT RUN.** Repository-wide reproduction, Lean compilation,
kernel replay and Nanoda. The [earlier supply review](supply_review.md)
concerns separate sections of the same draft.

## Next check

[Theorem 22.3](order-five-j.pdf#page=76) must decide the existence
of a **finite** legal schedule without an input length bound.
Sections 18 and 19 already ask for a single real call and a payer
on the path to the root. Check the two directions of the diagram
construction in Sections 15–22 against those requirements. In
particular, trace a mark with no remaining word reading and a
historical cost through a copied prefix. Its receiver must remain
available, and the protected words and earlier comparisons must
survive. This review does not establish that decision or the later
numerical bound.
