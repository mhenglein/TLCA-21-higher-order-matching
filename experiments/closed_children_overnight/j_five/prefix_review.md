# Checking Section 23.3

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7887813363) · [Argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/c1052233cd579edf01e323f2ab5b2b198a4f895d/experiments/closed_children_overnight/j_five/order-five-j.tex#L8890-L9589) · [Reading copy](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/c1052233cd579edf01e323f2ab5b2b198a4f895d/experiments/closed_children_overnight/j_five/order-five-j.pdf#page=96)

**How many times must the same parameter occur on a branch?**
The [later four-call example](remaining_review.md#four-calls-for-two-slots)
shows that three need not suffice at two slots. The later family
has least length **2 · m!** for m ≥ 2. With [incomplete tags](order-five-j.pdf#page=208)
the new lists require two more plus the sum of m! / j! over
odd j with 3 ≤ j < m. If every slot ignores its right
argument, two still suffice for two slots. This note records the earlier
**3m!/2** family and the early upper bounds for left supplies.
The [later exact count](remaining_review.md#exact-cost-when-every-right-argument-is-ignored)
now covers left supplies at all list sizes, including unstable
responses. [With both arms](both_review.md), two slots can
require six calls, the exact maximum for paired strings with
tests inside the observer. Four is the sharp two-slot maximum when
every observer in the long supplies occurs as `g I`. The
unrestricted maximum remains undetermined here.

Use one ground type o of order one, positive βη tests before
entering the argument of `g`, and the spare `b : o`. Write
`P = o → o → o`, `Cₘ = Pᵐ → o`, `Uₘ = Cₘ → o`. The orders are
2, 3 and 4. A long candidate for `Uₘ → o` at order five uses
only `Y : Uₘ`, b and local binders. Its suppliers may use b and
`g : (o → o) → o`. Each request asks for `g (λv.v)` at ground
type. This is the packed problem for the fixed target J. No
pure closed inhabitant exists at that packed type.

## The finite search

The [original paragraph](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/e19773c1d5c8eda40599d63523a13927ef080fe1/experiments/closed_children_overnight/j_five/order-five-j.tex#L8890-L8908)
uses [Theorem 23.1](order-five-j.pdf#page=87) to **decide the lists
first**. Without this step a failed search at successive lengths
gives no stopping criterion. The [finite search](order-five-j.pdf#page=99)
now spells out the order of the quantifiers.

1. List the before classes at Uₘ with their shifts. Retain a supply
   exactly when it returns the fresh pin on the constant callback
   at that pin inside. The only way is to return the open ground
   variable itself. This also justifies padding under binders.
2. Decide all subsets using representatives with a spare. Repeated
   entries have no effect. One term must serve the whole subset.
3. On each accepted subset find the first length with a solution.
   A binary path queries each physical pair (block, slot) at most
   once. At length d this gives a finite search through depth md.
   The empty set has minimum zero.
4. Take the maximum. [Lemma 4.1](order-five-j.pdf#page=12) preserves
   the largest branch count when it moves calls ahead of the tree.
   A prefix itself has that count on each branch. Thus the minima
   are exact for long terms. The earlier [finite basis](order-five-j.pdf#page=89)
   also bounds them by the ground-head depth minus one.

The distinction between levels matters. The before hit `g I`
misses under another observer. Substituting it for the new pin
gives `g (λp.g I)`, which differs from `g I`. A preliminary
search that kept old hits as fresh pins gave a spurious candidate.
Direct normalization rejected it. The checks below use the typed
terms, including the actual binders under the observer.

This verifies the deduction given the earlier decision. The
[historical note](uniform.md) and its logarithmic example do not
supply the missing decision by finiteness alone. For one slot the
single-request argument of [Proposition 6.4](order-five-j.pdf#page=18)
already gives the same callback for every successful request.

## The counterexample to a general factorial ceiling

Read [three calls for two slots](order-five-j.pdf#page=100) and
the [restart rule](order-five-j.pdf#page=101) together. A block
binds two slots x and y. Number the blocks from the outermost call.
Write `[y]` for `y b b`. Here is the whole terminal tree.

```text
x₁ [y₁] (x₂ [y₁] [y₃])
```

| Request | What the tree does |
| --- | --- |
| A | Enters the observer at x₁, goes left and returns its new variable at y₁. |
| B | Restarts to the right at x₁ and x₂. Both restarts disable the corresponding y. The fresh y₃ answers. |
| C | First goes left at x₁. At y₁ it enters the observer and restarts to the right. Now x₂ takes the left arm and keeps the variable at y₁. |

Every pair works with at most two calls. To work for all three,
two blocks on the rightmost path must read x first, and a third
must read y first. Even though only two written calls supply
the observer, the middle block matters.

The proof for m slots adapts the [earlier permutation construction](permutations.md).
There are m!/2 ordered prefixes of length m−2. Use a triple for
each prefix. To charge a block to a prefix, use its subsequence
on the one rightmost path of the pruned tree. Whenever a block
is rebuilt it starts again with that same order. In the comparison
that goes left, a successful first request has to retain its own
pin until the corresponding y. Re-entering an older block before
that point would lose the pin. The third request therefore gets
back to the right with the earlier stages unchanged and all later
stages fresh. This is why the charges can be added.

The [typed check](prefix_three.py) uses all 576 full trees on four
physical slots. One can extend a spare leaf by querying the unused
slots on that path. This only increases the term in the observation
order, by [Lemma 2.1](order-five-j.pdf#page=5). There are
`F(0) = 1` and `F(n) = n F(n−1)²` such ordered trees. No tree
hits all three requests. The proof in the paper does not rely
on this enumeration. The program also distinguishes each written
observer by a separate free name before reduction.

| Slots | Requests in the full list | Least calls by the proof | Typed controls |
| ---: | ---: | ---: | --- |
| 2 | 3 | 3 | All sublists and all six binder orders of the witness |
| 3 | 9 | 9 | All 512 sublists and the source for each of the nine requests |
| 4 | 36 | 36 | The source for each of the 36 requests |

A and C use the same written source in each triple. The extra block
separates their tests from B. For sublists the controls check
successful terms. They do not compute every sublist minimum. One separate test puts a wrong
letter under the observer. A restart of an older block loses
the pin, whereas a later restart preserves it.

## An extra test for restarts

Use m = 3, the one-letter tag 0 and the remaining slots x = 1
and y = 2. On the right path put each block's tag and one more
field. Choose one block k to use y, and give the others x.
Let i and j be the latter two in order of their x positions.
On the left of each x ask for y of i. All other leaves are b.

Of the 2,160 choices, 41 solve the triple. Each tag has to precede
its own remaining field. The two x positions must precede the y
position and i must be older than j. These tests leave 45 choices.
Four more lose the pin. In those four k is older than i and its
first tag test comes between the two x positions. That test restarts
k under the observer in C. This is one reason to compare physical
binders when replaying the same path.

Run this separate finite check with Python 3.12.5 in this directory.
The calls to `source` distinguish observers by written block.
The calls to `check` use the original shared observer.

```sh
python3 -B - <<'PY'
from collections import Counter
from itertools import permutations
from prefix_three import request, source, witness, b, check
hist=Counter()
for k in range(3):
    letters=[(r,0) for r in range(3)]+[(r,2 if r==k else 1) for r in range(3)]
    for w in permutations(letters):
        i,j=sorted(set(range(3))-{k}, key=lambda r:w.index((r,1)))
        tree=None
        for r,a in reversed(w):
            tree=((r,a), ((i,2),None,None) if a==1 else None, tree)
        t=witness(3,3,tree)
        actual=[]
        for name in 'ABC':
            q=request(3,(0,),name)
            who=source(3,3,tree,q)
            check(t(q,b),0,who is not None)
            actual.append(who)
        f,s,last=(w.index(p) for p in ((i,1),(j,1),(k,2)))
        tags=all(w.index((r,0)) < u for r,u in ((i,f),(j,s),(k,last)))
        premature=k<i and f<w.index((k,0))<s
        ok=tags and f<s<last and i<j and not premature
        assert all(x is not None for x in actual)==ok,(k,w,actual)
        if ok: assert actual==[i,k,i]
        hist[k,ok]+=1
assert [hist[k, True] for k in range(3)] == [11, 15, 15]
print(sum(hist.values()), "orders,", sum(hist[k, True] for k in range(3)), "hits")
PY
```

## When only the left arm is used

For [left supplies](order-five-j.pdf#page=197), a response in
isolation can pass through to a fresh endpoint, miss or hit.
The [first positions](order-five-j.pdf#page=198) argument uses the
first non-pass and first hit separately. A miss can later become
a hit. In that case the order of the binders can change the
result even for the same sequence of slot reads. The necessary
inequality alone cannot decide that case.

The [unique first completion](order-five-j.pdf#page=199) compares two
blocks on a single fixed request. Different requests can disagree.
For example, read x₁, x₂, y₂, y₁. A request that hits at x uses
block 1. Another that passes at x and hits at xy uses block 2.
The charged words are x and xy. If a word were charged twice,
each source would have to be first at completing that word on the
same path. This is impossible. The order of completion belongs to
the path, even when the responses differ.

In that example, both requests still hit if a single block takes
the earliest x and the earliest y. The following typed test
distinguishes the source blocks before and after this change.
It prints `2 [0, 1]` then `1 [0, 0]`, with indices starting at zero.

```sh
python3 -B - <<'PY'
from prefix_three import b, check, source, witness
from prefix_boundary import response, tree
from prefix_orders import H, M, PASS, select, supply
u = supply((H, M))
v = supply(select((0, 1)))
assert (response(u, (0,)), response(v, (0,))) == (H, PASS)
for d, path in [(2, ((0,0),(1,0),(1,1),(0,1))), (1, ((0,0),(0,1)))]:
    t = tree(path)
    hit = [source(2,d,t,q) for q in (u,v)]
    assert hit == [0,d-1]
    for q in (u,v):
        check(witness(2,d,t)(q,b), 0, True)
    print(d,hit)
PY
```

Counting distinct nonempty partial permutations gives a sufficient
length below **e·m!**. The [two-slot case](order-five-j.pdf#page=199)
needs at most two. The [subsequent sharper calculation](order-five-j.pdf#page=201)
counts only nonempty words of the same parity of length as m.
For [stable responses](order-five-j.pdf#page=200)
a miss stays a miss. Then the sharp bound on q requests is
**min(q, m!)**, and each failure has a failing sublist of at most
m! requests. The cyclic example attains the latter bound.

The [solver](prefix_orders.py) implements the stable criterion
for small arities. It can examine subsets of all m! permutations.
`solve_tables` takes isolated response tables for left supplies.
It checks stability. Its callers must separately establish the
left hypothesis. `solve` takes the explicit recursive syntax in
the module. Here is a small case in the paper's table, using
zero-based indices.

```sh
python3 -B - <<'PY'
from prefix_orders import H, L, M, select, solve
rows = [(H, M), ((L, M), H), select((0, 1))]
print(solve(2, rows))
PY
```

It returns `(2, ((0, 0), (1, 1), (0, 1)))`. The reads have to
interleave to attain two calls. Finishing each block before the
next takes three. In another example six is the least number of
calls. Reversing the binder order changes the number of
[markers](order-five-j.pdf#page=201) in the normal form from 8 to 143.
The cost of a cut is a separate quantity in the [budget review](least_review.md).

## Verification

The proof is ordinary mathematics for review. The tests are bounded
and use the project term representation. They do not implement
the general decision.

- [Exchange and padding](prefix_move.py) checked 29 productive
  supplies and three negative controls, 928 exchanges and 512 assignments
  for pruning, including two slots with the same index in different
  blocks.
- [First positions and deletion](prefix_boundary.py) used 81
  supplies and 110 paths, including captured ground arguments
  and tests under the observer. In all 3,693 successes the tagged
  source was the first block to stop passing. Each hit survived both
  deletion of unused blocks and compression to two.
- [Stable responses](prefix_checks.py) compared 144 concrete
  suppliers on 71 paths with typed normalization. They realize
  all 25 stable two-slot tables. For each first letter one can hit,
  miss or pass with three options for the remaining letter.
  This gives five choices per first letter. Inclusion and exclusion on the maximal
  supports gives the counts below. The solver was tested on
  those maxima and on the minimal rejected sets.

| Calls allowed | Maximal successes | Minimal failures | All successful sets of tables |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 25 | 1 |
| 1 | 2 | 45 | 2,032 |
| 2 | 6 | 18 | 13,312 |

Run in this directory at the [paper revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/c1052233cd579edf01e323f2ab5b2b198a4f895d).
The scripts are pinned at [this revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7079f48c45b93ff563c5e227210c65139f2f23f7).
All 58 checks passed sequentially with Python 3.12.5 in an export
of the committed sources.

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
prefix_move prefix_checks prefix_boundary prefix_three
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

Tectonic 0.17.0 rebuilt the 222-page PDF byte for byte in a
clean directory containing the LaTeX source, with cached resources.
Inspected pages 96–103, 217 and 222.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 at the paper revision |
| --- | --- |
| LaTeX | `4b9e68d7bea5c1fd6a98d2d5c9bbbf570ff6ac807bd8552dc77084d5fddf7548` |
| PDF | `7c1588f8c755a9af8884ee652edd55766c405c038e7c66ed1815f43822f087b8` |

**Not run.** Full repository reproduction, Lean compilation, kernel
replay and Nanoda. There is no new Lean theorem in this change.

## Review and limits

Two independent Codex readers checked the [earlier deduction](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/e19773c1d5c8eda40599d63523a13927ef080fe1/experiments/closed_children_overnight/j_five/order-five-j.tex#L8890-L8908)
and challenged the [first revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/9064f271e92fc7eeb14ca29b656d274a54d2dd0a).
Both accepted the deduction given the earlier list decision. They
asked for separate clarifications of the new arguments.

- **Which call survives a restart?** One reader asked for an explicit
  proof that an early wrong letter cannot become a match. The
  [revised induction](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/c1052233cd579edf01e323f2ab5b2b198a4f895d/experiments/closed_children_overnight/j_five/order-five-j.tex#L9059-L9225)
  records the original suffix and the current older assignments.
  On C the second completed x must be younger than the first. The
  reader checked the revised passage against the source hash above
  and found these objections resolved.
- **Can different requests charge the same word?** The other reader
  challenged the transfer between requests and the use of two
  position minima. The [revised proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/c1052233cd579edf01e323f2ab5b2b198a4f895d/experiments/closed_children_overnight/j_five/order-five-j.tex#L9296-L9462)
  compares both blocks under one request at a time. The reader
  accepted the revision given the first-position rule. The final
  text also specifies that both minima are threshold minima, as
  suggested in that review. The reader found no counterexample to
  the rule under the stated elimination and monotonicity arguments.

These are scoped AI reviews. A full independent mathematical review
of the decision argument and its dependencies remains open. The
project's earlier permutation examples measured a different cost.
Takeshi Tsukada's general fifth-order undecidability result has a
different scope from this fixed-target question.

The [next review](remaining_review.md) covers
[Section 23.4](order-five-j.pdf#page=301) through the end of the paper.
The three-call question above is now answered by a counterexample.
No conclusion here extends the proposed decision to arbitrary targets
or to several ground types.
