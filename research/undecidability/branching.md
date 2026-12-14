# A fixed equation can test every hidden input string

At depth two, four choices reach the remaining body of a candidate.
It can give the right answer on three yet fail on just the fourth.
Even a test that supplies *other* closed functions can rule out at
most one of the four alternatives constructed below.

At depth n, the exact number of tests is **2ⁿ**. This holds even if the
tester already knows every cellular bit observation of the body, and
can use both positive and negative answers. This is a bound on
determining success **below a specified prefix**. The fixed equation
itself has a constant solution. It does not force the prefix or its depth.

Compare [the order-five example](../branches.md). Here the canonical
supplies all agree on every leaf observation. The test format and the
meaning of a lower bound are specified below.

## One problem, all depths

Let C = (o → o) → o → o and B = C → C → C. Use the pure values
T and F from [the hidden inputs](hidden.md), and Church multiplication
M s t = λf. s (t f). Put

```text
Y k = M (k T) (k F)
X Y = 1.
```

The second line is the matching problem. Only X is unknown. It has
type (((B → C) → C) → C) and order seven when o has order one.
At depth n fix this part of the answer, leaving a body U at C.

```text
X = λy. y (λq₁. y (λq₂. … y (λqₙ. U) … ))
```

The only free variables of U are among the qᵢ. Constants are allowed.
By [the exact multiplication test](AdvProduct.lean), a call to Y
returns 1 exactly when *both* subcalls return 1. This holds even when
the subcalls do not return numerals. Thus this prefix wins precisely
when U gives 1 on every T/F string. [AdvBranchHost.fixed_iff](AdvBranchHost.lean)
proves this for one fixed instance of the repository's `Problem`.

## What the tester can ask

Each counted test substitutes arbitrary closed terms of type B for all
the qᵢ and asks whether the result equals 1. It can use any rigid
constants. A negative answer is available as well. Grant the tester
the entire class of U under mutual [cellular tracking](../../formal/Terminal.lean).
In particular it can use any number of leaf observations for free.
[AdvBranchRow.leaves](AdvBranchRow.lean) also covers substituting open
terms and using the substituted body repeatedly in a context.

We require that every body in this class giving the same answers as a
particular successful base body W still wins. This includes any list
that determines success on all bodies. It also covers a deterministic
tester that chooses its next sample from earlier answers and the
cellular class. Follow its actual queries on W. We allow no other
information about U in this counting argument. In particular the
tester cannot read U's syntax or wrap it in an arbitrary *nonleaf*
context before sampling it.

## One sample can reject at most one alternative

Use the identity I and the [control N](AdvTrim.lean) that turns a
positive Church numeral into 1. At each q form two functions at C → C.

```text
L(q) m = q (I m) (N m)
R(q) m = q (N m) (I m)
```

Check q by requiring q 1 1 = 1 and L(q)(R(q) 2) = 1. Both T and F
pass. On inputs 1 and 2, T lets L preserve the input and makes R
return 1. For F it is the other way round.

Even for an arbitrary closed q passing the check, both functions
preserve 1. By the [polynomial result](calibration.md), each function
on positive inputs must be a power m ↦ mᵏ, possibly with k = 0.
The second check forces at least one exponent to be zero. So at least
one side sends every positive input to 1. [AdvBranchPort](AdvBranchPort.lean)
proves precisely the two consequences needed here.

Use M to combine the checks for all positions with the result of
composing one chosen side per position.

* W chooses L everywhere and starts the composition at 1.
* For each path v, the alternative Uᵥ chooses L or R according to v
  and starts at 2.

All these bodies track each other. Switching I and N or switching
the seed between 1 and 2 preserves every bit observation. If a sample
fails a check, W and all alternatives fail. Otherwise W passes. For
an alternative to fail, every chosen side must avoid resetting the
positive input to 1. There is at most one such side at each position.
So the sample can separate W from **at most one** Uᵥ.

On the canonical T/F rows the separation is exact. Uᵥ gives 2 on its
own row and 1 on every other row. Each alternative therefore loses
the original matching problem. Every one of them needs a different
sample to rule it out.

[AdvBranchBody](AdvBranchBody.lean) builds the typed terms.
[AdvBranchRow.at_most_one](AdvBranchRow.lean) proves the arbitrary
sample bound. [AdvBranchCount](AdvBranchCount.lean) proves the lower
bound in `necessary` and the matching upper bound in `sufficient` and
`exact_count`. See the [replay instructions](README.md#reproduce-the-checks).

This supplies universal tests over unboundedly many hidden choices
inside proposed witnesses. To use it for undecidability, one still
needs a source-dependent problem that forces useful witnesses and
excludes shortcuts such as X = λy. 1.
