# Checking Theorem 23.1 in both directions

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · [Theorem 23.1](order-five-j.pdf#page=84) · [Revised proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5/experiments/closed_children_overnight/j_five/order-five-j.tex#L7762-L7891)

**Result.** I found no failure in the composition, assuming the
earlier [reduction to words](word_review.md) and
[word decision](decision_review.md). The main qualification is that
converting an inside test works on a **whole tuple at a fixed answer**.
It need not give a well-defined conversion of each argument value on
its own. The second qualification is that the packed type has no
closed pure inhabitant. The proof checks the original type first
and removes the spare after unpacking.

This is a proposed ordinary proof for one ground type of order one.
It concerns the positive lists at `J = λg.g (λv.v)` for a single
unknown of order at most five. A request consists of one level
and a tuple of denotable argument values there. The same term must
pass every request. There is no bound on duplication or nesting.
The test never presupposes a solution depth. General fifth-order
matching is outside this result.

## From a list to the finite calculation and back

1. Write `A = A₁ → … → Aₙ → o`. For closed answers test pure
   inhabitation of A even on the empty list. Reject a failed
   inhabitation check. Then accept an empty list, using the saved
   inhabitant or a spare b. At A = o the only long body with
   a spare is b, which misses every nonempty list. For positive
   arity, [Lemma 2.4](order-five-j.pdf#page=6) supplies representatives
   of all argument values since each Aᵢ has order at most four.
   Arbitrary functions in the full finite model are excluded.
2. Keep before requests. On every inside argument erase g first,
   then replace the pin p by `g I`. The body has neither name.
   [Lemma 2.1](order-five-j.pdf#page=5) preserves the inside test on
   erasure, including under binders. Before replacing p, the ground
   result reduces to p or b. Exactly the first becomes a before hit.
   This works in both directions for **every fixed body**.
3. At [Section 4](order-five-j.pdf#page=11), one width determined by
   the type works for all rows. Pack the arguments of every row.
   In the original body replace all parameters simultaneously by
   their decoders on one Y. Recovery holds on denotable tests at
   both levels. The packed supplies are productive, also after
   shifting. [Lemma 4.1](order-five-j.pdf#page=12) gives a single
   depth and tree over all rows. Depth zero would yield b. This
   existence statement is used to prove coverage.
4. [Proposition 14.1](order-five-j.pdf#page=37) gives the finite
   family for the entire packed list. Joins copy whole words. The
   eligible cuts drop suffixes. Ordinary scans emit at selected
   placements and protect the required words after distinguishing
   final pin supplies. [Theorem 22.3](order-five-j.pdf#page=83)
   decides each such tree. A successful answer therefore leads to
   an accepting root in some tree. No search over depths occurs.
5. Conversely an accepting root gives a legal schedule and hence
   **one** packed body W. Replace every Y in W by the same packing
   expression on the original parameters, with fresh binders.
   Evaluating on a converted tuple is precisely the old packed
   application. No decoder discipline is required of W. Step 2
   transfers all hits back. For pure solutions insert the long
   ground body of the saved inhabitant under the original leading
   binders wherever this answer uses b. Keep every test argument
   fixed. At any assignment the inserted term dominates b.
6. The composition starts with a list. The earlier reduction of
   equations to disjunctions of families of lists is Proposition 2.5.
   The later finite basis and estimates play no role in the decision.

### A representative can change a different test

Let `G = (o → o) → o`. At type `G → o` take
`M = λh.h I` and `N = λh.h (λx.h I)`. After erasing g any
inside h has long form `λs.sⁿ a` for a equal to b or p.
Both M and N give a, including for n = 0. Yet the two unchanged
representatives differ before on h = g. When the entire tuple
is converted, an old h = g is erased too. Either representative
works in the proved equivalence.

### Why the side tests terminate

In [Section 11](order-five-j.pdf#page=29), erase g from inside
assignments. A specialized ground answer with holes reduces to b,
p or a hole. Testing with all holes set to b asks for an unconditional
p. Setting just one hole to p asks for that hole or unconditional p.
Use the body b when no conditions are required.

Otherwise use the project's [cellular decision](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/CellDecision.lean#L48-L52),
based on Vincent Padovani's work. In the [input convention](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Search.lean#L5-L16)
the single unknown T occurs once in each argument of the common
rigid head e. On the left the [levels](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Normal.lean#L26-L29)
of T, p, e are 0, 1, 2. The threshold in [fits](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Shell.lean#L14-L25)
is 1. Match both initial lambdas. Peel one application at a time.
Both domains are o. The right argument p is [terminal](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Terminal.lean#L10-L13)
in argument mode. At the remaining head 1 ≤ 2. The test never
needs to inspect the terms under T.

A substitution cannot write the fresh binders p or e. Collapsing
extra atoms to o and extra constants to functions ending in b
preserves the conversion. Enumerate a representative only after
a positive decision. The named queries for a particular witness
in Section 6 are separate. Their unbounded names are absent from
the finite library. I read these Lean definitions at the linked
revision. There is no formal instantiation of this bridge here.

## Two controls

**A direct positive and negative test.** In the
[direct example](order-five-j.pdf#page=85) take k ≥ 1 and a
list of rows `(F(a₁,…,aₖ), b)` at either level. The original
type is `Uₖ₊₁ → o → o` of order five. Normalize on fresh ground
names in place of the fields. Any answer, including a nested one,
reduces to b or one field. Conversely a pure term can read any
chosen field. A common answer exists exactly when one coordinate
hits throughout. The paper also gives the packed callback and two
jointly sufficient tests.

| Fields | Level | Coordinates that hit |
| --- | --- | --- |
| `g I, b` | before | 1 |
| `g I, p` | inside | 2 |
| `p, b` | inside | 1 |

The first two rows fail together. The first and third succeed.
Retaining g on the second row and replacing only p gives a false
positive for the first pair. Removing the final parameter from the
unknown type leaves `Uₖ₊₁ → o`. The first request alone still has a
spare answer at that type, but no pure answer. Indeed `λc.c L … L`
inhabits every `Uₘ`.

**A mixed pair with a paid split.** Keep the first row of the
[worked example](order-five-j.pdf#page=40). In the second use
the inside arguments `a c = c R (K₂ (c H R))` and `z = g I`,
where `H = K₂ p`. Its converted fields use `K₂ (g I)` in place
of H and b for z. The packed dark supply now gives

```
C L (K₂ (C R R (K₂ (C R D R)))) D
```

The old middle call ended with D. In the edited expression use
`t = n D R I`, then `q = n R (K₂ t) I`. The result is
`n (K₂ q) D (K q)`. This equation holds even for an open callback
n. The change is detectable even on denotable tests. Inside, set
`n x y u = u (y b p)`. The old middle result `n R D I` is b.
Now t is `R b p = p`, so q and the final result are p. This n is a
test value. The printed solution itself cannot contain p.

The new traversal reads the mode at each of three calls, the
second slot of the first and the third slot of the second. This
gives five inclusions on this row. The required inside tests
are `L H D`, `R R H` and `R H R`. They still suffice, by replacing
p by `g I` from the last test outwards. The directions
for the one written split differ on the two rows. Both read the
same payer before the mark. All four sites on the changed row now occur
outside g. The actual inner word is empty. Keep the union of
supports used in the tests for payment. Comparing the actual
inner support by itself would give the wrong test.

The same printed pure term passes both original requests. Changing
the right branch to the left one loses the second request, including
after conversion. This is a check of one supplied construction.
It does not show that every successful term needs such a split.

### An independent calculation for the callback tests

The menu is the list of tests on one callback C. A dark callback
is a term over the spare b alone, here of type `Pᵐ → o`. It has
no free Y. On the chosen tuples record **one vector** for the
whole callback.
Start with the all-miss vector for b. For each binary slot and
each pair of vectors, compute a new vector. At a given tuple use
0 for D, 1 for H and the left or right component for L or R.
Use the same slot and pair at every tuple. Repeat to closure.
On t tuples there are at most 2ᵗ vectors.

Every added vector has a term. Conversely a long body is b or a
binary slot applied to two bodies. Induction gives every dark
callback, with no depth bound. Only these tuples are compared.
For a dark body the same computation works before with the hit
`g I` in place of p, since all tests either select a branch or
return a constant. Thus we can evaluate each nested application
by feeding the result of the inner call to the outer call. The
script also evaluates an actual typed representative per vector.

On the 276 sets of field patterns, existence of one passing vector
agrees with the coordinate criterion. As an independent count, fixing
s common coordinates leaves `2^(k−s)` patterns. Any subset of those
patterns works. Inclusion and exclusion over the k coordinates gives
2, 6 and 38 positive sets at k = 1, 2 and 3. These counts include the
empty set once per width.

For an arbitrary before callback, erase its g only. The inside
tests are unchanged. A hit from the erased callback suffices by
monotonicity when g is restored, keeping the supply fixed. This proves **sufficiency** on arbitrary before
callbacks. The tests need not be met by every successful body.
After conversion all rows are before. On a row with a hit at j,
`Y (λd x r₁ … rₖ. Y Tⱼ)` gets its hit from the inner call. This
before result misses on the shift, so the outer callback fails
both tests. This step would not apply directly to an unconverted
inside p. The proof can choose a different expression. Either
single test on its own can give a false positive, as shown in [the calculation](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5/experiments/closed_children_overnight/j_five/order-five-j.tex#L7910-L7959).

## Review

Two independent Codex readers checked [the earlier text](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/6fd7f447e7c965948f516a5fa5586474d7369b89/experiments/closed_children_overnight/j_five/order-five-j.tex#L7762-L7784).
One asked for the case with no leading parameters, a distinction
between a packed input and the body being sought, and the whole
tuple argument. The other asked for the construction of the finite
tree family, the zero-depth case and the exact cellular hypothesis. They found no remaining
failure in those parts at [4e0604e](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/4e0604ef68f1edf647d7a5d487f651672d3e22a9).
The statement and proof at lines 7762–7891 are unchanged in
[ba8a26c](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5).
The equation paragraph now explicitly tests each family of
Proposition 2.5. Both readers checked the change and the extra
callback examples at that revision. They found no remaining
mathematical objection within scope. They emphasized two limits.
The closure is for dark binary callbacks without free Y. The
nested example uses a before hit after conversion.
These were targeted AI readings. A full independent mathematical
review of the earlier arguments remains open.

## Verification

**PASS.** Ran 43 selected programs sequentially on CPython 3.12.5
from a clean export of [the paper and tests](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5).
Run in this directory with [the parent normalizer](../check.py).
The four new tests use no random choices. The older sampled
tests use the fixed seeds in their pinned files.

| Check | Coverage |
| --- | --- |
| [Preparation](lists_prepare.py) | Inhabitation by two methods on all 186 types of order at most five with at most six arrows. Of these 131 were inhabited. Also checked 24 applications during spare removal, six uninhabited packed types and 48 inside tuples. |
| [Fields](lists_fields.py) | All 276 sets of hit patterns at widths one to three, of which 46 have a common coordinate. Checked 123 concrete rows, 30 symbolic terms, 14 pairs of menu and callback choices and 1,650 triples of applications. |
| [Mixed pair](lists_replay.py) | Two changed restart identities, 96 side assignments, eight inclusions across the two rows, six outer and four inner passes, and 16 pairs of applications before and after changing levels. Includes the damaged branch. |
| [Joint callback tests](lists_menus.py) | 18 vectors on field inputs and 16 on the split inputs, with 96 and 64 typed applications. Checked 12 and six omissions respectively, six nested successes and four direct differences between restart formulas. |

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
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

**PASS.** Rebuilt the [205-page PDF](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5/experiments/closed_children_overnight/j_five/order-five-j.pdf)
byte for byte from [the committed LaTeX](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ba8a26c19e5fcc04f3ed257369fcabdd2a864bd5/experiments/closed_children_overnight/j_five/order-five-j.tex)
with Tectonic 0.17.0 and cached resources. Inspected pages 1, 40, 83–87,
202 and 205. The source includes its bibliography.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 |
| --- | --- |
| LaTeX | `c1a7b271f2949f27a10b814c2f949d36a89c43ea462a61173420ba892da76589` |
| PDF | `1e7a4c160460ec552dabd9c5042a4dae2976eb67d0f4867cdb1aee3cce2e2b93` |

**NOT RUN.** Full repository reproduction, Lean compilation, kernel
replay and Nanoda. No general list solver or Lean verification of
Theorem 23.1 is claimed.

## Next check

[Corollary 23.2](order-five-j.pdf#page=86) uses this decision to
select maximal successful subsets. Check the transition from a
positive decision to finite representatives and their simultaneous
use under repeated and nested unknowns in Proposition 2.5.
[Corollary 23.3](order-five-j.pdf#page=87) then counts rows across
cuts. Check its duplicate convention and the depth used there.
Neither count is an input to Theorem 23.1. The separate target
transfer in Section 25 and the later numerical bounds were outside
this review.
