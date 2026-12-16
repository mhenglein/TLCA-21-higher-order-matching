# A finite description of the last call at J

**Ordinary proof for review.** Suppose the before inputs have
one common erasure. There is a computable sufficient bound on
simultaneous local returns if **only the possible sources of g**
pass the one-path test below on the starting inside inputs.
All other parameters can have arbitrary types through order
four and arbitrary assignments. They can take several callbacks,
call them repeatedly and use their results in different orders.
There can be arbitrarily many before and inside requests.

More generally there is a finite list of possible last calls
with gaps for unary expressions. The list does not depend on
the depth of the preceding calls, the size of a solution or
the number of variables bound above the last call. For each
item we obtain a necessary test and a sufficient test. When
these agree we have a decision. We also decide exactly when
[the source can come first](joint.md#1-exact-question).

This is a different use of the [path test](paths.md) and the
[probes of prefixes](joint.md#2-exact-probes-for-a-prefix-of-a-word).
The path test is needed only on one head at a time, after
preparing its argument trees. The negative example in section 6
still separates the two tests. No general decision follows here.

## 1. Setting and route

Use the [two levels](rows.md#1-terms-and-levels) over one
atom o of order one. Arrows have order the maximum of one
plus domain order and range order. Use long forms, αβη equality
and simultaneous capture-free substitution. Put

```text
S = o → o         G = S → o         J = λg:G.g I
I = λx.x          K z = λx.z        H = K p        Z = K b .
```

The unknown has order at most five, so its leading parameters
(globals) have order at most four. Keep all the initial
parameters global. The body has a ground spare b but cannot
write g or p. Take a finite prepared list for this same body.

* Each of q ≥ 1 before requests gives the globals over b,g
  and wants `g I`. Erase g to `λu.b` in each tuple and take
  long forms. Require them to be identical up to renaming
  bound variables. Call the resulting dark tuple d.
* Each inside request gives a global tuple t over b,p after
  erasure of g and wants p. Write T for the set of these
  tuples, r for its size. We need no comparisons among them.

First solve the inside requests alone, rejecting on failure.
In the search add h of ground type, b at d and p on T. That
inside solution implements h. Before, b is least. At d the
implementation necessarily gives b. If T is empty use b.
We use [the finite global queries](cuts.md#1-a-fixed-finite-family-of-global-tests)
on `{d} ∪ T`, with one fixed implementation per feasible
prescription and the actual result on each input computed by
normalization. Those queries and the inside decision use
[the projection-target result](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization.

A **source** is the written application of a parameter
supplying the surviving g. For all q before requests there
is [one common source](probes.md#1-erasure-and-common-before-tests).
Give that application its actual before supply, every other
application its value on d. Restore the actual supplies only
at the end, by monotonicity. Inside, use the actual tuple t
throughout. In particular one may ignore as possible sources
all parameters whose before long form lacks g on even one
request. Their uses elsewhere are unrestricted.

Use [clear cuts](transmission.md#3-preparing-one-before-path)
on the way to the source. In brief, the common sparse move
above it has one continuing child. Any extra inside tests on
d in that child can be discharged or sent to side branches
by first-order splits before the next ordinary step. Preserve
the same successful body on the continuing group, substituting
unanimous projections. At such a cleared boundary the new
locals projecting before can become unaries v. Use their
selected slot and put h everywhere else. Replace a miss
before by h. These changes preserve the before evaluation
and improve or preserve the remaining inside hits. This
uses the [common-move argument](probes.md#1-erasure-and-common-before-tests)
for q requests. The continuing branch descends to a proper
subterm at each ordinary step. Removing a projection cannot
drop the only supply of g. At the source itself there need
be no further before test.

Consequently a successful body has a representation

```text
E[C := λv₁ ... vₖ. y M₁ ... Mₘ] .                         (1)
```

Here y is the source, E the preceding context, k arbitrary.
The v's are unary, given I before, and may occur anywhere
inside the M's. E uses the globals, h, b and C. It may copy
or call C again. With d supplied, E sends **every** c over
b,g satisfying `c I ... I = g I` to `g I`. This is the
[transmission property](transmission.md#4-each-intervening-context-has-form-1-on-d)
composed over the cleared parts. If the source is first use
the identity context with k = 0. Below we first bound the
arguments of y up to unary words, then absorb those words
into E.

## 2. Bound the argument trees independently of k

Write an argument M of y as `λf₁ ... fₐ.B`. Its order is
at most three. Each fᵢ takes nᵢ ground arguments and returns
ground, allowing nᵢ = 0. Define

```text
B₀ = (r+1) ∏ᵢ (nᵢ+2) .                                    (2)
```

**Lemma.** We can replace this argument by one built from
the f's, b, h, the fixed binary global queries, and chains
of the unary v's. On any path it uses at most B₀ heads from
the f's, h and the binary queries combined. There is no
charge for a final b or a chain of v's. All the following
comparisons hold simultaneously.

* At d with all v = I the new argument preserves every
  positive inside test of the old one.
* On each t in T, for **every assignment** of I,H,Z to the
  v's, it preserves every positive inside test of the old one.

A test here assigns projections, constant b or constant p
to all f's and asks for p. H and Z are unary constants.
An empty product in (2) is one.

**Proof.** List exactly these successful tests, retaining
their input and assignment to the v's. This is a finite
list for the existence proof. Apply the constructive
[inside obstruction theorem](cuts.md#2-a-finite-obstruction)
to it with the f's, h and v's as locals. There is already
a common answer B. At a nonempty list choose a column with
no miss that discharges a row or splits the list into at
least two nonempty groups by projection. Recurse on the
projection groups. At an empty list use b.

Forget just the v assignments when counting *different*
rows. A column other than a v acts identically on all
rows still present with the same remaining data. Thus
each of its children has strictly fewer different rows
in this count. There were at most B₀ initially. A v
has only one child and never increases this count. The
ordinary row count decreases even there. Query promises
are enough, since an actual hit in place of a promised
projection still works. This proves the lemma.

Apply it to all arguments. The first comparison suffices
to preserve all q successes at the marked application by
[the erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
In fact the arguments use dark supplies before, and each
has order at most three. The second comparison preserves
inside success of (1) by the substitution order, including
uses of C in computing the arguments to C. Comparing on
only one evaluation of the v's would not justify this.

**Finite list.** Enumerate all such trees with unary chains
temporarily omitted. The alphabet and branching are finite.
At each node including a leaf, immediately above its head,
allow one distinct unary gap, even for an empty chain. A
binary query is treated as a head with two children before
expansion. Put the gaps in all the arguments together in
one list `a₁,...,aₗ`. Each occurs once in this syntax. For
a ground source there may be no arguments and no gaps.
Also allow an identity choice in every gap.

Test the marked application with all gaps I on each before
request. Drop it unless all give `g I`. These tests use
the actual supply at y and d elsewhere. For an item coming
from (1), write Uᵢ(v) for the unary word filling gap i.
All are I at the before entries. Calling our remaining
application A(a), we have the representation

```text
F[D] = E[C := λv₁ ... vₖ.D (U₁(v)) ... (Uₗ(v))]
F[λa₁ ... aₗ.A(a)] .                                       (3)
```

F transmits every D satisfying `D I ... I = g I` at d.
The auxiliary D has order at most three. We have bounded
l using just the input. Neither k nor any Uᵢ is needed to
generate the list.

## 3. Two finite tests

For each surviving item normalize A on each t with h = p
and the gaps free. The result is a word Wₜ on gap labels
ending at eₜ, either b or p. Use outermost letter first.
Discard all but the first occurrence of each label within
a word. Every unary value on denotable inside data is I,H
or Z. Thus discarding repeats preserves the value on all
such arguments and is valid even under F. Keep a separate
label for each written gap even when its original filling
was identical to another one.

### Necessary

For each word ρ of distinct gap labels, including the empty
word, ask for a single unary expression in the initial
context, giving I at d and satisfying the following promises.

| Condition on t | Promise there |
|---|---|
| Wₜ is a prefix of ρ and eₜ = b | H |
| ρ is a prefix of Wₜ | I or H |
| Neither | none |

When both apply require H. These are positive ground
questions as in section 1. One can restrict ρ to prefixes
that occur, but the larger finite test is also necessary.

Indeed from (3) use

```text
Pρ(z) = F[λa₁ ... aₗ.ρ(a) z] .
```

Transmission with `z = g I` forces identity at d, since the
open ground answer at d is b or z. At t, `P(Wₜ)(eₜ)` gives
p. A constant result for a probe stays that same constant
on extending its word. For H compare the shorter word on
b with the longer on any endpoint, and for Z compare the
longer with the shorter on p. Both comparisons follow by
monotonicity. Thus no prefix can miss, and when eₜ = b
the full probe and every extension must hit on b.
This proves necessity using [the prefix argument](joint.md#2-exact-probes-for-a-prefix-of-a-word).

### Sufficient

Choose one unary expression Lᵢ for each gap, and an outside
one L₀. Require I at d for each. Look for

```text
L₀(Wₜ(L₁,...,Lₗ) eₜ) = p      on every t .                  (4)
```

This is finite. For every assignment of prescribed I,H,Z
on T that makes the words pass, test I by requiring a hit
on p, H by requiring a hit on b and Z by no requirement.
The implementing terms dominate the chosen entries. Test d
by a hit on p with the dark globals. There p can come only
from the open argument. Fill the gaps and apply L₀ to the
whole application, then implement h and restore the supplies.

This test over the whole list decides **source first**.
For the converse in that class, replace the source by a
ground hole z in all preceding first-order operations with
their side terms. Their composition gives an L₀ returning
z at d. It has no access to the arguments of y. Apply the
lemma of section 2 to the arguments with k = 0 and use
identities in all gaps. This preserves all the successes.
Conversely (4) has precisely the source-first form, even
when a query implementation uses higher globals. We count
sites in the representation before expansion.

## 4. When the tests coincide

Call an item consistent if **each label read has just one
prefix through its first appearance**, taken over all Wₜ
reading it. Different words may stop at different lengths
or fork to disjoint sets of letters. This is a finite test.

**Theorem.** For a consistent item passing the necessary
test, (4) holds. Hence a computable bound exists if every
item passing the necessary test is consistent. An arbitrary
item passing (4) already suffices for a positive answer.

Take the empty probe as L₀. At a read label take any
implementation of the necessary promises for its unique
prefix, and use I at an unread label. On each word, all
the applied operations are I or H. If its endpoint is b
the last operation on the word is H, using L₀ for an empty
word. This proves (4). No agreement between implementations
of probes for distinct prefixes is assumed.

### A test just on the possible sources

For every possible source y and every t test **that supply
of y only** by the [two incomparable tags test](paths.md#1-a-finite-test-on-each-inside-tuple).
That test ranges over forests of argument trees with f
heads and b,p leaves. It rejects if tags at incomparable
sites can both survive, and is effective by finite tables
of sets of tags. If every such test passes, every generated
item is consistent.

Here is the detail concerning the fixed implementations.
At a given t, each binary query head in an argument tree,
with its two branch holes free, reduces to a constant or
one of its holes. Thus it simply cuts the tree or keeps
one child. It cannot splice two children or duplicate a
site. Remove the h's by supplying p. In the resulting
forest any two read gaps have comparable written positions.
Otherwise retain just those two tags, setting all others
to I, to contradict the test. Comparability here implies
comparability in the original tree. Moreover reading a
descendant gap **forces every ancestor gap to be read
first**. To see this, view the tags as free unary heads.
At a tagged node, any access to its subtree in the final
ground word must pass that head. Supplying arguments to f
or copying the tree cannot remove the head while keeping
a descendant from that copy. Equivalently, in the original
tree replace the whole tagged subtree at an ancestor by
b. Until that tag is reached, the outer head reductions
are unchanged. A descendant label is unique to the removed
subtree. This gives the assertion also when the supplied
operation re-enters the tree under a binder. Thus the
prefix through a read label is precisely its list of written
ancestor gaps followed by that label. The list is independent
of t.

For example this holds when each possible source takes
one callback whose parameters are unary or ground. It also
holds if each inside supply of the source simply selects
one of its callbacks and applies it once to projections
or constants, with arbitrary ground arities. Ground or
constant results are harmless. All *other* globals remain
unrestricted. Compare [the earlier unary result](unary.md)
and the project's [C149–C152](../../../research/relay.md).
The path test is optional. The direct test on the finite
items can still work when some supplies fail it.

### Bound in the original rules

If no item passes necessity, reject and return zero. On
success print the term of (4), expand the fixed operations
and h, restore the actual globals and take the ground head
depth D of its long body. For pure answers first check pure
inhabitation in the leading context and replace b by a
pure ground inhabitant there, avoiding capture, before
measuring D. For unrestricted answers it suffices to allow
b even with extra atoms or ambient variables by the
[closing convention](rows.md#1-terms-and-levels). For K′ ≥ 1
bounding tests per row and child in the original
[single-source menus](tokens.md), take

```text
(q+r) (K′)^D .
```

This bounds all rows and hence simultaneous local returns
in some original derivation, by completeness on the printed
term. Identical inside tuples may be merged at the start.
This algorithm computes a sufficient bound by first deciding
the list. No uniform depth estimate for all successful terms
is intended. For nested occurrences use the [finite
alternatives](rows.md#3-removing-nesting-from-the-input).
A negative decision needs to eliminate every alternative.
Failure of (4) alone excludes only the source-first form.

## 5. A working case

Write P for the binary ground selector type, L,R for its
projections and `C = S → S → o`. Take parameters
`y : C → o` and `e : (P → o → o) → o`, both of order
four. Their common unknown has order five.

| Input | y c | e a |
|---|---|---|
| before | `c I I` | `g (λx.a L x)` |
| t | `c H Z` | `a L b` |
| s | `c Z H` | `a R b` |

Only e can supply g. On t and s its supply reads one
path. Put two gaps in `e (λf z.f (a₁ z) (a₂ z))`.
The respective words are 1 and 2, both ending at b.
The solution

```text
y (λu v.e (λf z.f (u z) (v z)))
```

can be replaced by the displayed source with

```text
a₁ z = y (λu v.u z)          a₂ z = y (λu v.v z) .
```

Each probe misses on the other inside input. Neither
has to pass there. In fact no one unary operation that
is I at d can be H on both rows. Use the relation excluding
(p,p,p) on d,t,s from [the triple argument](joint.md#3-a-relation-excluding-every-first-order-split).
The e component at d always gives b. For y the two argument
triples `(I,H,Z)` and `(I,Z,H)` are related since each
contains Z. An operation as above would turn (p,b,b)
into (p,p,p).

## 6. Limit of the test

Keep y's type, give e type C, and take the
[three-request example](joint.md#4-three-starting-requests).

| Input | y c | e u v |
|---|---|---|
| before | `c I I` | `g (λx.u (v x))` |
| t | `c H Z` | `u (v b)` |
| s | `c (λx.c Z (K x)) I` | `v (u p)` |

For `e (λz.a₁ z) (λz.a₂ z)` the two words are 12 and
21 with endpoints b and p. All necessary probes are given
by `y (λu v.ρ(u,v) z)`. At 12 the probe is H on t and
Z on s. At 21 it is Z on t and I on s. No choice of
independent implementations satisfies (4), even allowing
the outer L₀. The cited proof excludes *all* source-first
answers. Yet `y e` works. The obstruction is exactly the
requirement to use one and the same preceding context
for the two orders.

The remaining question here is how to realize such a
context with a bounded number of earlier calls when an
item fails consistency. It is separate from the problem
of several different erasures before.

## 7. Reproduce the small tests

Run `python3 -B source.py` here. The [script](source.py)
checks 12 typed rows with two evaluators and normalizes
four packed J products. It extracts the open words and
all five distinct-letter probes in each example. For the
negative case it uses the two proved restrictions on
unary implementations from [the earlier proof](joint.md#4-three-starting-requests).
It also checks 162 readings, 18 with copies, on a callback
used under itself, 39,366 word evaluations and 2,472
choices of promises on 106 consistent pairs of words on
three labels. These bounded checks exercise the
reconstruction. They do not implement the global-query
decision or verify the theorem mechanically.
