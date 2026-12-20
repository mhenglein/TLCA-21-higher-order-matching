# Review of simultaneous supply and first separation

**20 December 2026 · Issue [#9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · Draft branch only**

This note records the repair to the [paper](order-five-j.pdf)
and its [source](order-five-j.tex). The question is positive βη
matching in the pure calculus with one atom of order one, the fixed
target `J = λg:(o → o) → o. g (λv:o. v)` of order four, and unknowns
of order at most five. Uses may repeat and nest. One substitution must
serve all occurrences. The paper allows open and closed solutions.

The proposed bound stays **t₃₈₄(65 + 2l)** for l arrows. Here t₀ is
the identity and tᵢ₊₁ is two raised to tᵢ. This is an ordinary proof
draft. Neither the local checks nor the reviews certify the whole
decision argument. There is no Lean verification of this proof.

## What required a repair

The [initial reviews](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7876219025)
of [3275191](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/32751915243c402a3760c4dde0e1c0ef07b04991/experiments/closed_children_overnight/j_five/order-five-j.tex) asked why one common filling realizes
all the pieces and why one physical birth cannot be early on two
different leaves. Firsts of abstract names alone cannot decide the
second question. Two different copies of the same mark can win on
different readers.

- The [old ordering instruction](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/32751915243c402a3760c4dde0e1c0ef07b04991/experiments/closed_children_overnight/j_five/order-five-j.tex#L15382-L15387)
  did not justify recombining divided portions. Independent orders
  `0,1` on adjacent x and y give `x₀ x₁ y₀ y₁`. A probe at `x₁`
  precedes one at `y₀`. Repetition as whole copies of xy reverses
  that result. [Section 43.2](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L15607) keeps the portions
  separate. [Section 45](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L16868) counts the additional
  portions along a path.
- A surviving occurrence can be first within a restart on an exterior
  piece. This does not make it first there. The exterior's own run
  has already supplied the entire earlier group. In the one-block test
  at seed 521, the suffix birth `newW0` is first for W on t and first
  in its group on e. The leading birth `e0` precedes that group on e.
  Reversing this priority lets the same birth lead in two leaves,
  even for the singleton group {W}.
- Slot numbers are local to a receiving scan. Two producers can differ,
  especially at a return. In a diagonal gap every argument is the
  same continuation. The receiver can use its own variable there.
  A split has a separate type and direction requirement. Treating
  two unrelated slot zeros as the same variable can mask a failed
  cost test.

## Checks against the revised proof

| Step | What to audit |
| --- | --- |
| [42.3–42.4](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L15043) | Distinguish source site, actual birth, input block and requested copy. Use disjoint sets of available parts. For one slot use its actual binder at every constituent. Take a minimum on each piece and a union of presence, membership and cost data on each layer. |
| [43.1–43.2](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L15499) | Compute all input orders before execution. The winner in a middle child can be a different physical part from the winner on an exterior. No reader chooses a separate filling. |
| [43.3](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L15848) | Put the two output guards at distinct runs 0 and e with 0 < c < e. Use later blocks for restart inputs, the front at c for the middle and separate suppliers on old exteriors. |
| [Lemma 43.4](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L16052) | At the division where an exterior first arises, retain its earlier producer. Compare with the **last** required first there, even through nested copies and terminal projections. |
| [43.4](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L16226) | Replay the stopping prefix on its actual triggering piece. Freeze the whole reservation at its first required snapshot. At a join keep the separate firsts and the original charges, even after a later cut. |
| [46.3–46.4](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L17307) | Intervals refer to the source. A changed birth has a unique source even if different pieces have different triggers. Use one final output index. A competing birth loses at its first departure. |
| [47.1–47.3](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex#L17578) | Cover each exact visible subset once in decreasing size. One predecessor covers all pieces. For the old reservation R, chosen family E and assigned family G use `first(R) < first(E) ≤ first(G)` on each whole word reading G. The first inequality is needed at the paying exit. |

## Independent readings

Two read-only Codex reviewers worked separately on the frozen
[first repair](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a92f915d9f54fcea12eaa52160591b8b379fd2c1/experiments/closed_children_overnight/j_five/order-five-j.tex). Both questioned the order on inherited
exteriors. The supply reader also asked about the legality of a
common placement, the actual stopping row and reservations through
joins. The separation reader checked the recurrence conditionally
and asked for explicit choices in Lemma 47.1.

On [a10069a](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a10069a2dcd55bbb1409d22e4292761aa4d415b1/experiments/closed_children_overnight/j_five/order-five-j.tex) the separation reader withdrew the
singleton objection for the assembled order and requested a
separate earlier-producer lemma. The [next revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex)
states that lemma and treats middle siblings, cuts, membership,
binder scope and stop provenance explicitly.

Both readers rechecked [a4a00c0](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/a4a00c0ad132ed04fd07da7318f4e46f205d1b11/experiments/closed_children_overnight/j_five/order-five-j.tex) on the same frozen
LaTeX file. Its SHA-256 is
`9a3343eda02897364c51ae05c4e9491fd4ab2323d2b376935132cd178f5b70ae`.

- **Separation and payment.** The reader passed Lemmas 43.4, 46.3,
  46.4 and 47.3 and the use in Proposition 47.2 within the stated
  scope. They asked to make two points clearer. Carry all passive
  indications on each retained prefix. Apply the earlier comparison
  on old exteriors before continuing into the middle.
- **Simultaneous supply.** The reader found all four points repaired
  at this scope. They checked the exterior comparison, the admissibility
  of packets for one receiving slot, the actual stopping probe and the
  physical reservations through joins. They asked for the copied slot's
  union to be explicitly equated with the legal source union.

[Changes after that review](https://github.com/mhenglein/TLCA-21-higher-order-matching/compare/a4a00c0ad132ed04fd07da7318f4e46f205d1b11...d290ef2aa4bacb297cf33154af56e328db88deb7)
include the [passive list](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d290ef2aa4bacb297cf33154af56e328db88deb7/experiments/closed_children_overnight/j_five/order-five-j.tex#L16052-L16062),
the [per-slot equality](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d290ef2aa4bacb297cf33154af56e328db88deb7/experiments/closed_children_overnight/j_five/order-five-j.tex#L16345-L16362)
and the [earlier comparison](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d290ef2aa4bacb297cf33154af56e328db88deb7/experiments/closed_children_overnight/j_five/order-five-j.tex#L17458-L17469).
They also include the nested-return control, evidence notes, source
links and typesetting. The lead checked this diff. The displayed order in Lemma 43.4
uses a table to keep the math symbols readable in PDF text extraction.
The text extracted from pages 3–153 matches the starting draft.

## Bounded checks

The scoped checks ran from a clean Git export of
[92e6f47](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/92e6f474bed2188e56a29c8a148741eb3b6e7ff4)
on CPython 3.12.5. The scripts use the standard library and the
project's [typed normalizer](../check.py). All 25 passed. Run from
this directory, keeping the parent Python file in place.

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
supply_binders supply_restart supply_nested supply_layers
supply_classes physical_firsts threshold_rows witness_cuts
one_count phase_blocks return_blocks end_tokens
type_tower prefix_origins order_copies return_bound
insertion bounded_returns budget_reference rows
gate_order shared_slots one_branch listed_weights
slot_profiles
""".split()
for name in names:
    subprocess.run([sys.executable, "-B", name + ".py"], check=True, timeout=24)
PY
```

| New test | Scope and negative control |
| --- | --- |
| [supply_binders](supply_binders.py) | All 100 pairs of arities and directions through arity four. Swapping a branch failed all 100 comparisons. Among 256 bit patterns, pooling different binders falsely accepted 72 and using later parts at an earlier layer falsely accepted 36. |
| [supply_restart](supply_restart.py) | Seed 521, 32 joint orders on nine pieces. Checked 29,952 index sequences, 96 tokens and 53,192 competing readings. Rejected sharing a leading run, stealing a guard and reversing the exterior priority. |
| [supply_nested](supply_nested.py) | Seed 210434, 48 histories with two successive returns. Checked 336 lists, 46,368 index sequences and 110,208 competing readings. Moving the exterior early makes W lead twice. A misplaced middle input leaves a real token from the wrong run. |
| [supply_layers](supply_layers.py) | Seed 3301, 32 continuations, 736 packets, 288 pieces and 63 new stops. Replacing saved costs by later ones changed 704 packet records and 123 of 475 slot tests. |
| [supply_classes](supply_classes.py) | Seed 210472, 72 initial tasks and 681 list changes. Checked 19,130 visible comparisons directly. Keeping the smaller task's ancestor instead of its predecessor would fail eight comparisons. |

The restart and join cases use finite word tables. The recursion
test supplies changes that obey the local hypotheses. These checks
cannot prove uniform supply or realization by matching terms.

## Source and reading copy

The final source for this repair at [d290ef2](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d290ef2aa4bacb297cf33154af56e328db88deb7/experiments/closed_children_overnight/j_five/order-five-j.tex) built in
two clean directories using Tectonic 0.17.0 and its cached resources.
Use the [build command](README.md). For the offline replay add `--only-cached --keep-logs`.
Both runs produced the same 189-page PDF without unresolved references
or overfull boxes.

| File | SHA-256 |
| --- | --- |
| [LaTeX](order-five-j.tex) | `ed60f57c8da2d71bbe9e36f6fae90efcc7b62754d850fb40c9ffe32e71563b34` |
| [PDF](order-five-j.pdf) | `9e83b2f2bcc2fe54b3e473c2392cc3d867c8d32fc3cf7a0de23e9a6c0493bba0` |

No project-wide reproduction, Lean build, kernel replay or independent
human review ran for this repair. Main and the research registry are
unchanged.

## Next review

The two local proof gaps are addressed in this draft. The next check
for the proposed decision is the earlier reduction to words. Follow
the replay of changed callback entries into the two passes, then
check both directions of Proposition 14.1 against the printed term
and its actual matching tests. A stopping bound for the word model
needs this link before it can certify negative matching answers.
