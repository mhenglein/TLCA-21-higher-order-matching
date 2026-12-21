# Checking Corollaries 23.2 and 23.3

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · [Reviewed argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex#L7967-L8497) · [Reading copy](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.pdf)

**Result.** Both implications from the [list decision](order-five-j.pdf#page=87)
hold under the stated assumptions. They give a finite set of possible
answers for each unknown type and a computable bound on simultaneous
local returns. The derivation works for every cut of the chosen body.
It uses positive βη tests at `J = λg.g (λv.v)`, one atom of order one,
and unknowns of order at most five. The proof is ordinary mathematics.
The earlier decision argument remains a proposal under review.

## Why one term per unknown suffices

[Corollary 23.2](order-five-j.pdf#page=89) uses the argument classes at
both levels, before and inside. A term's **support** is the set of
level-tagged requests it passes. A list is accepted exactly when some
support contains it. Decide every subset first. Then search for a
least-depth witness for each maximal accepted subset. Each such search
terminates. Its witness cannot have a strictly larger support.

Depth counts ground heads, including terminal names. Lambdas cost
nothing. At fixed depth, opening the goal introduces a fixed finite
block of names. Each choice of head gives finitely many strictly
shallower subproblems. Enumeration retains different names of the
same type. At ground type the pure basis is empty. With a spare it
consists only of b, whose support is empty. An unused declaration
still needs a term.

Inclusion of supports is exactly the positive comparison of
[Lemma 2.1](order-five-j.pdf#page=5). Extend the support of each
answer separately and apply that lemma to the whole equation under
one simultaneous substitution. This preserves even an occurrence of
X inside its own arguments. Alternatively, the lists of
[Proposition 2.5](order-five-j.pdf#page=7) contain fixed argument
classes. Preparation included the tests against those guesses.
Two declarations of the same type may need different basis terms.
The argument does not preserve negative tests.

## What the cut counts

[Corollary 23.3](order-five-j.pdf#page=90) starts with the actual final
witness in the original type. [Lemma 2.2](order-five-j.pdf#page=5)
and [Lemma 2.3](order-five-j.pdf#page=6) allow the same source choice
for equal requests. The tests in [Lemma 3.2](order-five-j.pdf#page=9)
depend only on the argument classes, their shifts and erasures.
Make one derivation and keep the original request index on each
descendant. Delete unneeded indices with their descendants. Keep
the syntax, including children with no obligations.

For q distinct initial requests and depth h ≥ 1, take M to include
one possible continuation and at most M−1 new local returns.
Across any set of pairwise incomparable nodes, the bounds are

| Quantity | Bound |
| --- | --- |
| All rows | `q M^(h−1)` |
| Local returns | `q (M^(h−1) − 1)` |

At a global entry one row counts and no local row counts. Below it,
at most one child contribution comes from a global continuation.
The other contributions come from local sources. Summing the two
induction bounds on these subcuts gives the displayed estimates,
even if a subcut stops early. The type-wide estimate takes the
maximum over the chosen supports, using each one's size and depth.
With no supports or no initial requests the local bound is zero.

Three changes of interpretation would invalidate this reasoning.

* **Counting duplicate labels.** For `Y = G → o` with
  `G = (o → o) → o`, the original type bound is 36. There can be
  37 copies of the same initial request at g. Giving them different
  indices would charge the same return 37 times. One test suffices.
* **Taking one depth at a time.** In `f (h I) (u (h I))` with f
  tested on both projections, u on I and h on g, one cut has two
  returns, at depths three and four.
* **Adding all visits.** Let f and u each take four ground arguments.
  Write `f v v v v` with `v = u z z z z`. For the support of this
  term, 72 initial rows yield 48 visits to u and 32 to z. At each
  level f and u each have six possible values and z has two. The
  type bound with M = 1 is 144. The 152 visits occur on successive
  cuts. No cut has more than 72 rows.

## Depth and simultaneous returns can differ

The [order-five example](order-five-j.pdf#page=91) takes
`A = Y → o → o`. The paper classifies all long bodies by reading
their chain of calls and uses of bound unary names. It gives three
incomparable maximal supports in both conventions.

| Body under y and z | Requests | Least depth | Peak at that depth | Least peak |
| --- | ---: | ---: | ---: | ---: |
| `z` | 12 | 1 | 0 | 0 |
| `y (λs.z)` | 11 | 2 | 0 | 0 |
| `y (λs.s z)` | 13 | 3 | 7 | 5 |

The 13 requests force five returns at the first callback at every
feasible depth. At depth at most four, two more inside tests must also return
there. Following the deferral in Section 35, the term
`y (λs.s (y (λu.u z)))` passes those two tests down to the next
call. Five returns occur at s and three at u. No cut takes both.
Thus the original bound 192, the refined bound 39 and the exact
budget 5 have different meanings. The last number concerns these
tagged lists and the specified menus. It gives no lower bound for
other ways to solve an equation.

The [calculation for all subsets](order-five-j.pdf#page=93) is
specific to this A. Write `K x = λv.x` with v fresh. Before, the
hit is `ω = g I`. Inside, it is `ω = p`. A miss can use b.
The first argument y takes one of the values in the table on
page 89. Three of those values determine the cost whenever
the list requires a slot.

| Supply for y | Count |
| --- | --- |
| `V = λh.g (λv.h (K v))` | Count V and W requests before together as α |
| `W = λh.h (K ω)` | Count W requests inside as ρ |
| `U = λh.h (K (h I))` | Count U requests as δ |

A depth allowance d ≥ 3 allows at most
`m = floor((d−1)/2)` different used slots. The least peak is

```
δ + max(α, ceil((α + ρ) / m)).
```

The binder of the first applied slot must carry all α charges.
The U request forces a charge at every used binder. Each of the ρ
requests must return somewhere. A chain that uses each new slot
immediately can distribute those ρ returns among its m binders.

For example use V before on a miss and W inside on both a miss and
a hit. These three requests require peaks 3, 2 and 1 with depth
allowances 3, 5 and 7 respectively. This is the smallest number of
requests at this type that can require depth seven for the optimum.
The five-return **uniform** budget already works at depth five.
Attaining each individual list's optimum is the stronger requirement.

**Preservation of hits has a limit.** On those three requests,
[converting the inside tests](order-five-j.pdf#page=94) as in Theorem
23.1 changes (α, ρ, δ) from (1, 2, 0) to (3, 0, 0). Every term still
passes exactly the same tests. The least peak goes from one to three.
This is why the proof for Corollary 23.3 returns to the original
lists for the count.

## Review and evidence

Two independent Codex readers checked [the starting text](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/76e5e697f072f82b4c3693b9b46ebdcbc3ba726a/experiments/closed_children_overnight/j_five/order-five-j.tex#L7967-L8047).
They requested explicit treatment of fixed argument classes, depth
and the use of equivalent representatives. Each found the argument
in the assigned part sound given the earlier results.

* One checked the [basis argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/276096da3991103ee1e537a32892a5dc53dd34f5/experiments/closed_children_overnight/j_five/order-five-j.tex#L7967-L8061)
  and [classification of long bodies](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/276096da3991103ee1e537a32892a5dc53dd34f5/experiments/closed_children_overnight/j_five/order-five-j.tex#L8164-L8287).
  A warning about repeated labels led to the [duplicate rule](order-five-j.pdf#page=94).
  Keeping 37 labels would charge one test 37 times.
* The other checked the [cut induction and 13 requests](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d0621c37f285d7a8ffc18410d7fd42334ec0a7c1/experiments/closed_children_overnight/j_five/order-five-j.tex#L8062-L8350)
  and then the [formula for subsets](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/4270be4492e27e8e636dd0431385f5f614c3f3a9/experiments/closed_children_overnight/j_five/order-five-j.tex#L8351-L8446).
  The two inside W rows have equal data after erasure. They retain
  different original indices. A calculus that merges such indices
  could have different costs.

The revised text states the [transport claim](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex#L8082-L8101)
and [explains which index is charged](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex#L8321-L8331).
The [lower bound](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex#L8402-L8436)
now names the first slot applied, even if an older binder introduced
it. It also identifies the menu rule forcing the U continuation.
The cut reviewer rechecked those changes and the
[conversion example](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex#L8462-L8473)
at `614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd` and found no blocking issue.
In particular, if the first slot applied is sⱼ, a pin at an earlier
binder i cannot discharge the row. Erasure makes sⱼ a constant
miss, so its argument cannot return through sᵢ.

**PASS.** From a clean Git export of [the test revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/56e43afee63e6f91768f21d5e4e02b2490983447)
I ran 49 scripts with Python 3.12.5, one at a time with a 24-second
limit each. The four new scripts use no sampling. I also ran them
with `PYTHONHASHSEED=0` and `PYTHONHASHSEED=23`. Their outputs
matched byte for byte. Earlier sampled checks use the fixed seeds
in their pinned files.

| Check | Evidence |
| --- | --- |
| [Boundaries and transport](basis_checks.py) | Nested replacement, empty lists, 37 equivalent requests, unequal depths and all abstract cut counts through height four and branching four. Replaced 21 of the 24 tuples by different βη normal forms in the same classes. The budget test on both copies agreed in both orders. |
| [Argument tables and supports](basis_five.py) | Finite closure gives 5 and 4 classes at G, 7 and 5 at Y. Tested all 76 pure bodies and 152 bodies allowing a spare through depth six. The three maximal supports cover 13,184 subsets of 24 requests. |
| [Fixed syntax and budgets](basis_cost.py) | On all chains through depth five, matched the menu calculation to singleton hits. For the 13 requests each convention had one successful chain at depth three, two at four and five at five. Only one of these reached peak five. The separate [budget program](bounded_returns.py) rejected four and checked a witness at five by normalization. |
| [All subsets at this type](basis_budget.py) | Compared all 279 pure chains and 558 chains allowing a spare through depth seven. Computed the minimum peak of each subset from the fixed chains before comparing it with the formula. Of 13,184 accepted subsets, 512 improved from depth five to seven. On the three-request example the separate search produced a depth-seven term at budget one in each convention. It checked the new threshold of three after conversion. |

From `experiments/closed_children_overnight/j_five` run

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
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

**PASS.** The [211-page PDF](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.pdf) matched a clean build of
[the committed source](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/614a9f3c2782bfebf3e9bab1dfa7ff051fb540dd/experiments/closed_children_overnight/j_five/order-five-j.tex) byte for byte with Tectonic 0.17.0
and cached resources. Inspected pages 1, 7, 84, 86–92, 207 and 210–211.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 |
| --- | --- |
| LaTeX | `5ef20f731e61c504c3bd46c91f2aeac4afac524dc1ff4695ff981554b2afc6cb` |
| PDF | `5bd259767054eeb00f5e25fa687ffaa3de1d2fedfbe319c1526629d49ff417e9` |

**Not run.** Full repository reproduction, Lean compilation, kernel
replay and Nanoda. These examples do not implement the general list
decision. The proof uses [Theorem 23.1](order-five-j.pdf#page=87)
and the earlier word results as reviewed in the [list review](lists_review.md).
There is no new result here for arbitrary targets, several atoms or
unrestricted matching.

## From a sufficient budget to the least one

The [budget review](least_review.md) checks [Section 23.2](order-five-j.pdf#page=95).
It separates the cost of a fixed derivation, the minimum for a
list and the worst minimum over the type. It also checks when one
term can attain several list minima. The separate sharpness argument
in [Section 23.4](order-five-j.pdf#page=173), transfer to other targets
and later numerical estimates remain outside the present check.
