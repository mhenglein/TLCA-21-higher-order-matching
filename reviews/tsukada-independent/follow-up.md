# Trying to make a false table pass

15 December 2026 · [Audit](README.md) · [One-call argument](one-site.md) · [Test code](../../experiments/tsukada-independent/)

**No counterexample to Theorem 1.6 found.** Two attempted forgeries each
pass every equation except one. These failures identify real ways a weaker
version would give a wrong answer. Both checks are present in the printed
paper and in the pinned Lean output.

| Attack | Exact answer on the missed row | What would break |
| --- | --- | --- |
| Ignore the supplied state, even with an empty tile table | 27 requires c(a), gets c(c(a)) | Dropping 27 or treating every positive numeral as true |
| Put a separator in different places in two scans of the sole tile (0,00) | 32 requires c(a), gets a | Dropping 32 or checking the opposite implication alone |

A PCP solution is a nonempty sequence of tile indices making the two
concatenations equal. The empty table has none. Using (0,00) any positive
number r of times gives lengths r and 2r. These two negative answers
require no search bound and no trust in the translation.

The original test plan was to transcribe the displays independently, try
different visit orders, supports and state sources, check the same term
against every row, then compare successes and failures against the old
decidability claim. The following evidence separates ordinary arguments,
finite tests and proof replay.

## Attack 1. Ignore the new state

The whole fake in mathematical notation is

```
λd A₀ … Aₘ₋₁ read. A₀ d (λs fO fV fU fR. read d fO fV fU fR).
```

A₀ is the allocator for the source letter 0, present even when the table
is empty. The reader gets the original state d in place of the new s.
[Row 27, called paid](https://hexagonmath.org/pdf/2612.02069v1#page=36),
starts in branch 0. It calls the continuation again in branch 1, with
the O slot zeroed. The fake uses branch 0 again, so the inner result is
c(a). Then the outer reader applies c once more. The two different closed
normal forms are visible without running the proof.

This term would defeat **every** table if row 27 were removed. Only one
allocator is ever called. Thus the number of unused, other allocators is
irrelevant. On the 32 fixed columns the sole failure is 27. Among all
20 admissible constraint columns the sole failure is First(false), and
the selected source belongs to First's set. In particular on Next's
restart the V slot passes, and the fake uses branch 0, reading V at 1
instead of checking the physical successor. The [column test](../../experiments/tsukada-independent/attacks.py)
checks that finite truth table. For the empty PCP table the term passes
41 of 42 actual rows. An empty *list of equations* would be a different
input.

The [one-call argument](one-site.md) rules out repairing this example with
arbitrary well-typed state and channel expressions, including nested
allocator calls, while keeping just one outer allocation. It is a
paper argument with exactly that scope.

## Attack 2. Make two scans disagree

Number physical positions from zero. Separate each bit with a leading #,
as in [§4.1](https://hexagonmath.org/pdf/2612.02069v1#page=42).
Try one source word #0 and one copy of the tile (0,00).

```
site          0 1   2 3   4 5 6 7
role          src   top   bottom
letter        # 0   # 0   # 0 # 0
label index   2 0   3 4   5 6 7 8

O = R         0 1 2 3 4 5 6 7
V             0 2 4 1 3 5 6 7
U             0 2 4 6 1 3 5 7
```

Use one closed term. Allocate the eight sites in physical order, forward
each state and compose each channel's slots in its listed order. With
U = V the sole failure is row 45. The last source, 0 at site 1, sees
the wrong letter # at site 6. With the two orders above, V puts site 6
beyond the first interval, while U puts it before the second source.
The extra # vanishes from both membership tests. The extra 0 can now
share an interval with the other zeros. All 15 PCP rows pass.

[The two order checks](https://hexagonmath.org/pdf/2612.02069v1#page=40)
are directed. Row 31 accepts because every physical inversion in V is
also in U. Row 32 rejects because 6 comes before 1 in U but after it
in V. Reversing the roles of the two orders fails 31, 42 and 45.
Omitting sites 6 and 7 in both visits fails 8, 31, 32 and 42.
Omitting them only in U fails 9, 32 and 45.

### Why no two permutations work here

This argument fixes the eight sites, their labels, O, R, the forwarding
chain and the four simple compositions. It allows **any** permutations V
and U. By [C1-C5](https://hexagonmath.org/pdf/2612.02069v1#page=23),
V must start at 0 or 1. If it starts at 1, the scan for source 0
encounters its cutoff immediately and finds no track entry. Thus V
starts at 0. Row 32 forces U to start at 0 too.

The scan for source 1 has no cutoff. Each track separator 2, 4, 6 must
come before 1 in U. Otherwise the source at site 1, which carries the
bit 0, sees a forbidden #. Row 32 then puts all three before 1 in V.
Track order puts 5 before 6 in V. So 5 is before the cutoff 1 in V, and after 0
in U. This exposes the bit 0 at site 5 to the source # at site 0, which
forbids it. This contradiction needs only one of the two sync directions
for these fixed data.

### Finite count

[orders.py](../../experiments/tsukada-independent/orders.py) accounts
for (8!)² = 1,625,702,400 ordered pairs by comparisons, without evaluating
that many lambda terms. First and track order leave 210 possible V's.
For each V, a bit set represents the U's that meet each comparison.
At source x, a track site must precede the cutoff in V and follow x in U.
The two tracks must each contribute, and all contributing letters must
agree. A second count filters U at the last source first, intersects
explicit sets at the first source, then compares inversion sets. The
two methods produced identical sets of pairs. They share the reading
of the displayed scans.

| Exact failure set among pairs passing every other row | Count |
| --- | ---: |
| None | 0 |
| 31 alone | 0 |
| 32 alone | 1,102 |
| 31 and 32 | 966 |

I built and evaluated a typed term against all 47 rows for each of the
2,068 survivors of the other tests. All failure sets agreed. The rejected
pairs outside this set were filtered by the conditions above. The search
does not cover other physical encodings or arbitrary lambda terms.

## A stronger claim that is false

For (0,0), visit sites 0,2,4,1,3,5 with labels 2,0,3,4,5,6 in physical
order. The ordinary witness, one that repeats each channel's entire list
twice, and one with an extra unused allocation all pass. All three decode
to [0]. Supply a different query that passes state unchanged, places the
successor c itself in O everywhere and reads O(a). The answers have
6, 12 and 6 constructors. The first two witnesses cannot be βη-equivalent.

This is consistent with [Theorem 3.4](https://hexagonmath.org/pdf/2612.02069v1#page=28).
After calibration, agreement is required on forwarding queries in which c
only occurs directly in c(a). This extra query uses c by itself.
Conversely, row 27 is part of calibration, where it is essential to tell
1 from 2. [The formal extraction](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/FinalCalibration.lean#L77)
chooses one structure before quantifying over the restricted queries.
[The syntactic test](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/TwoValued.lean#L57)
and [admissibility proof](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/QueryFragment.lean#L23)
cover the generated PCP constraints.

## Does the earlier proof cover these systems?

**Yes.** [Stirling's Definition 2.3](https://lmcs.episciences.org/757/pdf#page=3)
already includes positive interpolation, with one common unknown applied
to different closed argument lists. Both papers count a ground type as
order 1. Put the generated arguments and proposed witness into long normal
form and rename bound variables apart. Conversion is preserved by
congruence. With long, beta-normal inputs and witnesses, beta reduction
of a fully applied ground result gives the same long ground answer.
In particular over a,c its only possible normal forms are unary numerals.
Allowing other rigid symbols in the witness gives no escape. Replace each
extra constant of type B₁ → … → Bₖ → o by λx₁ … xₖ. a. This preserves
conversion and fixes both the inputs and the targets. In the long answer
it just cuts off subtrees rooted at extra heads.

Here even the parameters in [Theorem 9.11](https://lmcs.episciences.org/757/pdf#page=49)
would give a computable bound. For q generated rows, arity is m + 2,
right size is q - 1 and each right term has one branch, so the play
count is at most q. See [Definitions 3.6-3.8](https://lmcs.episciences.org/757/pdf#page=5)
and [footnote 2](https://lmcs.episciences.org/757/pdf#page=33).
The order parameter is n = 2. A bound on applied heads down each
branch of a long answer bounds a finite search. There are finitely
many subtype choices, with a bounded lambda block at each step, and
only bound variables and a,c are needed. This would decide precisely
the instances excluded by [undecidable_on_outputs](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Theorem16.lean#L115).

The conclusions conflict on those inputs. **The conflict does not locate
an erroneous line.** [Tsukada §6.2](https://hexagonmath.org/pdf/2612.02069v1#page=48)
points to unfolding. The Lean reduction never invokes that transformation.
I found no worked companion-play counterexample in that section. Neither
of the two fakes above is a counterexample to [Proposition 9.7](https://lmcs.episciences.org/757/pdf#page=47).
The [project's separate numerical audit](../../research/stirling.md#the-size-bound-itself)
concerns the bound. It is independent of the two attacks here. A useful
further check would identify an actual legal unfolding, its side
conditions and the two play traces before attributing the failure to
that specific step.

## What was run

Same [source pin](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Theorem16.lean)
and [checksums](checks.md#identity-and-build) as the original audit.
I rechecked the Git tree, archive and 175-source digest, compiled the
195-module tree again in an empty directory and ran
`leanchecker --fresh -v Theorem16` again. **PASS** in Lean 4.34.1.
The [prior export and kernel evidence](checks.md#kernel-and-dependency-checks)
is a separate run. I did not rerun the external exporter for this follow-up.
The new tests are ordinary programs. They introduce no proof declarations.

* **Paper comparison PASS.** [displays.py](../../experiments/tsukada-independent/displays.py)
  builds named terms from the displays, then resolves binders by scope.
  This is a second implementation after the original audit, with prior
  knowledge of the construction. It neither invokes nor imports the
  upstream TeX parser. The 32 uniform base columns and all 20 admissible
  local columns matched as syntax trees including type annotations, and
  all eight invalid membership patterns gave no column. The six whole
  tables in [Fixtures.lean](../../experiments/tsukada-independent/Fixtures.lean)
  agreed on the unknown type, arguments, targets and order of all 279 rows.
  Their counts were 42, 45, 45, 47, 52 and 48. The six tables realize 18 profiles.
  GapEx with (S,A,C) membership (1,0,0) and Next with (A,S,end) = (1,1,1)
  were tested directly on the column generator. This covers the displayed
  test templates. Concrete table assembly remains sampled in this check.
* **Adversarial examples PASS.** [attacks.py](../../experiments/tsukada-independent/attacks.py)
  and [finite.py](../../experiments/tsukada-independent/finite.py) compare
  a call-by-name stack evaluator with a lazy function evaluator on the
  independently constructed equations. [Challenge.lean](../../experiments/tsukada-independent/Challenge.lean)
  loads the same 13 closed terms, rechecks types and serialization, then
  compares the failure set of every term with [rowAnswer](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/RowValues.lean#L48)
  on the actual output and checks [decode](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Reduction.lean#L32).
  All 594 row results agree. The three positive witnesses decode to [0].
  The other ten terms give no decoded witness. Failure of a particular
  term alone never proves that a table is negative.
* **Negative controls PASS.** In private copies of the data streams I
  exchanged lines 31 and 32 of `cols`. The comparison stopped with
  `AssertionError: syncVU`. I also isolated the `move-separator` line of
  `cases` and changed its expected failure from 32 to 31. The Lean probe
  stopped with `row disagreement`. Neither change touched the sources.
* **Resource limit.** I stopped an optional extra run of eager
  `LongNormal.normal?` on the combined cases after 125 seconds without a
  completed result. The separate one-call check of row 27's exact normal
  form passed. For the larger row 32 I used both Python evaluators and
  [LazyGround.ground](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/LazyGround.lean#L42),
  which returned 0. The eager run is inconclusive. No mathematical
  failure follows from interrupting it.

Use the [original setup](checks.md#commands) through the clean build,
with E and A set to the audit code and the private working directory.
The checks below use a single thread, with Python 3.13 and assertions on.

```sh
export LEAN_NUM_THREADS=1 LEAN_SYSROOT="$A/tool" LEAN_PATH="$A/build/obj"
export PATH="$A/tool/bin:$PATH" HOME="$A/build" TMPDIR="$A/build"
export PYTHONDONTWRITEBYTECODE=1
cd "$A/build/src"
leanchecker --fresh -v Theorem16
lean -j1 -M 1600 --run "$E/Fixtures.lean" > "$A/samples"
lean -j1 -M 1600 --run "$E/Challenge.lean" > "$A/cols"
python3.13 "$E/displays.py" "$A/samples" "$A/cols"
python3.13 "$E/attacks.py" "$A/cases"
lean -j1 -M 1600 --run "$E/Challenge.lean" "$A/cases"
python3.13 "$E/orders.py"
LC_ALL=C shasum -a 256 "$A/samples" "$A/cols" "$A/cases"
```

| Stream | SHA-256 |
| --- | --- |
| samples | `0b263d48e5da74956696cf37aa6f8828293570fe6c88320a06c36b3c14dcba78` |
| cols | `a0e4c5bbe58718938de3cb2cf5808c23affde6caed0bf0ff62dc105c1b7bb459` |
| cases | `f54cb759f9ee49fc5b4a6953ccce43c9ca57a2ab4055df0d19ed1935cb3f1ea4` |
