# Two or more closed functional children at order four

## Integration review, 15 December 2026

The [original handoff](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/8d365e98958b74a19e72a31e0de7ae7885a2bed7)
supplied the unary state type and the depth test. Keep the draft
below as a record of its twenty calibration rows. The
[Lean proof](branch.md) takes a different route. It re-encodes
every state sent to a callback, bounds the effect by monotonicity
and invokes Tsukada's checked extraction. The [classification](FixedAll.lean#L47)
includes [the two-projection example](FixedAll.lean#L76) and targets
with just one closed child. The twenty-row variant itself has no
Lean claim.

I checked the converse of the handoff against the formulas below,
the typed examples and the stated results of Tsukada v1.

* In the ring calculation, hold the older slots free until the
  current callback has been expanded. Otherwise a re-entry can
  appear to introduce the very seed whose loss we are testing.
  Deleting a site whose first occurrence is in the outer word only
  repeats earlier letters. It preserves the first channel at every
  other site.
* In the pullback in Section 4, normalize the three substituted
  arguments separately. At a ground formal parameter an identity
  can expose the next subterm. Each other argument has at most one
  persistent head. Three distinct required heads therefore use all
  three positions. A free state at a retained site cannot supply
  another head of that form, since Wrap forbids a formal parameter
  at its root. This inference only concerns equality after decoding.
  The hidden-reader example precludes an inference of exact equality.
* For Cover, the changed state in the callback lies at a retained
  site. Inactive sites are still forwarded. A missing link exposes
  a second g at the first skipped site in the O word. For the old
  queries, the comparison in Section 5 must quantify over earlier
  states and slots. Its use on fresh arguments to the callback then
  covers the re-entries in the slot expressions.
* The five queries of Corollary 2.13 are pass-through queries.
  They exclude the separate coverage query E2. After the common
  support and state comparisons, Lemma 3.2 and Proposition 2.17
  apply to the two-valued queries on that support.

I found no remaining gap in those steps. This is an internal review,
not an external referee report. I replayed the
[typed examples](../../experiments/closed_children_overnight/check.py)
at the handoff commit with Python 3.9.6. All eleven calibration,
nine structural and twelve placement checks passed. They do not
verify the general argument. The complete machine result above is
for the alternate Lean construction.

[Section 7](#7-exactly-two-wrap-rows-suffice) is a later follow-up.
It proves a sharper result for this draft and gives counterexamples to
a further deletion. The integration review above covers the original
twenty rows.

## Original draft

**Draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7720103113), 15 December 2026.** Ordinary proof for review.
Base [92f00a5](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/92f00a58f51f116b5581e8ee9088d0cc6ff9a034) includes [C209](functional.md). No Lean claim for this extension.

## Statement and route

Use [the repository convention](../problem.md). Fix any closed, pure, one-atom
target whose β-normal η-long form is

```text
λΓ. H P₁ ... Pₖ                         k ≥ 2
Pⱼ = λx₁ ... xᵣ. xᵢ                    r = rⱼ ≥ 1, 1 ≤ i = iⱼ ≤ r
```

Here Γ denotes the leading block of distinct bound variables, including H.
All x's have type o. Allow unused parameters of order at most three.
With [order starting at one](../../formal/Syntax.lean#L20), every P has order
two, H has order three and the target has order four. This describes **every
branching root without older-binder use at order four**. Indeed, its children
have order at most two. Being closed and pure, none can be ground. Each can
only abstract ground variables and return one of them. The children may
have different arities, coincide, or select different positions at the same
arity. The smallest example with two distinct projections of the same type is

```text
λH. H (λx y. x) (λx y. y).
```

**Claim.** For each such fixed target, matching modulo αβη is undecidable
with a single unknown of order **six**, repeated on the left. Both input
terms can be pure over o. Every yes instance produced here has a pure
closed one-atom witness. The converse allows additional rigid constants,
types and atoms in the witness. The unknown type varies. No claim of
optimality, a single occurrence, or closed-argument interpolation.

The proof uses Takeshi Tsukada's [*Undecidability of Fifth-Order
βη-Matching*, v1](https://hexagonmath.org/pdf/2612.02069v1).
His Theorem 4.3 gives undecidability of 2OLS, a problem about finite
labelled sequences with a second linear order. His Corollary 2.13,
Proposition 2.17 and Lemma 3.2 supply tests **once we have extracted
four words of common support**. We keep that part. We change his
state type and replace the first 27 calibration equations of Section 3.3 by
20 tests, then pack all tests into one pure equation. The channel proof
adapts his Lemmas 3.7–3.8. The state argument changes Lemma 3.9. Its
new point is that only the **heads** of three state branches need to
survive substitution. Counting their distinct heads rules out an erased
branch. The proof does not use a stopping bound or cellular stretching.

## 1. What can be tested inside the fixed target?

Use two temporary **variables** b of type o and g of type (o → o) → o.
They are fresh for the unknown and its replacement. A test is a ground
term T in these variables and the shared unknown X. It passes if, after
the same closed substitution for X throughout, T converts to `g I` where
`I = λz.z`. For example, a test of a ground expression N with a success
variable y and failure b is `g (λy.N)`. It passes precisely when N reduces
to y. We call this a leaf test. Other tests let the computation reach g
itself. The distinction will detect a repeated call in a state branch.

**Conjunction.** The [parallel single-child investigation](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7720374619) also proposes this join. With fresh p and q, use

```text
T[g := λp. U[g := λq. g (λx. p (q x))]].
```

Both substitutions here and below are simultaneous where indicated,
capture-avoiding, and never iterated into their images. Normalize T and U
*after* the shared substitution while g and b are still variables. A
ground head other than g is b or a rigid symbol. It persists. If T has
head g, the new head is determined by U. Thus both must have head g.
Write their arguments `λz.M` and `λw.N`. M can have head z, b, g or a
rigid symbol. Only the first can give x after the replacements. Indeed
the image of a nested g has head g when U has head g. And z is ground,
so a z head is the whole body. The same argument now forces N to be w.
Conversely two identities compose to the identity. This proves the
equivalence even when g is duplicated, discarded or used under binders.
Congruence justifies normalization before the replacements.

**Two distinct positions.** Split the nonempty test list into two
nonempty groups. Join within each group to get T and U. Write `Pⱼ[p]`
for `λx₁ ... xᵣ. p xᵢ` at that child. Pick two child positions, say 1
and 2. Inside the target binder block use

```text
T[g := λp. U[g := λq. H P₁[p] P₂[q] P₃ ... Pₖ]].
```

Replace b throughout by the ground term

```text
B = H (λx₁ ... xᵣ₁. H P₁ ... Pₖ) P₂ ... Pₖ.
```

B differs from the desired body at child 1. An exposed b at the root
therefore fails. When both roots are g, each selected child must return
its own designated variable. In either argument a nested g now yields
an H head, as does b. Neither can return that variable. A rigid head
cannot become a fresh variable either. Hence the same head proof gives
both directions. At the displayed two-projection example the last
application is `H (λx y. p x) (λx y. q y)`. The two checks really use
different children. Other outer parameters are ignored.

All these expressions are ordinary terms. In particular one can write
substitution for g as a beta redex to avoid copying a suffix. No g or b
is a rigid input constant. The right side can be kept literally as given
since only its long form matters. If witnesses have common ambient
parameters, close those parameters by fresh rigid symbols first. This
preserves a positive equation. Alternatively the head proof treats them
as extra rigid heads. Open witnesses cannot capture the probes.

## 2. The 20 calibration tests

Let m ≥ 1 be the number of labels in the 2OLS instance. Use the following
types, with repeated arrows curried.

| Symbol | Type | Order |
| --- | --- | --- |
| S | o → o | 2 |
| D | S → S → S → o | 3 |
| C | D → S → S → S → S → o | 4 |
| A | D → C → o | 5 |
| X | D → A → … → A → C → o, with m allocators of type A | 6 |

Call X on a root state d, m allocators and a reader r. A callback Φ and
the reader both have type C. Name the four unary channels O, V, U, R
in that cyclic order, as in Tsukada. Write `Φ(k,f)` for the five
arguments with state k and slots f. Use w for the four words given to r.
Write `K t = λu:o. t` with u fresh, `Z = K b` and `⊥ = λp₀ p₁ p₂.b`
at D. Every unspecified slot in a calibration test is Z. Positions in a state use indices 0,1,2.
Set

```text
πᵢ      = λp₀ p₁ p₂. pᵢ b
δᵢ      = λp₀ p₁ p₂. g (λz. pᵢ z)
eᵢ(t)   = triple of Z except K t at i
Jᵢ      = triple of Z except I at i
dec(k)  = λa₀ a₁ a₂. k (K a₀) (K a₁) (K a₂).
```

In each row the *same* allocator is supplied at every label. Except
where specified, d is ⊥. A **leaf** row with reader body L means
`g (λy. X d A₁ ... Aₘ (λk w. L))` with y also in scope in the
allocators. A **guard** row is the bare call `X d A₁ ... Aₘ (λk w. L)`.
All rows aim at g I.

| Row | Kind | d | Allocator body on k, Φ | Reader body on k, w |
| --- | --- | --- | --- | --- |
| Shape | leaf | ⊥ | `Φ(⊥, all Z)` | `y` |
| Scrub | guard | ⊥ | `Φ(⊥, all I)` | `g (λx. wO (wV (wU (wR x))))` |
| Word i, four channels | leaf | ⊥ | `Φ(⊥, i=I)` | `wᵢ y` |
| Ring i→j, four cyclic edges | leaf | ⊥ | `Φ(⊥, j=I, i=λz.Φ(⊥, j=K z))` | `wⱼ (wᵢ y)` |
| Return i, three branches | guard | πᵢ | `Φ(k, all Z)` | `g (λx. k eᵢ(x))` |
| Depth i, three branches | guard | δᵢ | `Φ(k, all Z)` | `k Jᵢ` |
| Wrap i, three branches | guard | πᵢ | `Φ(k, O=λz. k eᵢ(z))` | `g (λx. wO x)` |
| Cover | guard | π₀ | `Φ(k, V=I, O=λz.Φ(π₁, V=K z))` | `k (K (g (λx. wO x))) (K (wV b)) Z` |

In the second calls of Ring and Cover, **all** unlisted slots are Z,
including the slot that initiated the call. Those calls re-enter the
same callback with a changed environment. The g in Cover sits inside
the first branch, with a fresh x. Moving it outside k can change the
answer when a site is skipped.

## 3. Recovering the words

Take any successful replacement. Work in its β-normal η-long form with
all leading parameters exposed, renaming every bound variable apart.
All equalities in this proof can be read as βη conversion in the stated
free variables. We need no assumption that a replacement is a word
encoding.

**Outer calls.** Under Shape the only source of y is the reader. The
head at ground type must be an allocator or the reader. A state, a
slot or a rigid symbol cannot give y under this assignment. At an
allocator follow its long callback body, with its own state and slots
now in scope. The same argument applies there. Each step visits a
proper subterm. Hence the body consists along this path of physical
sites p = 1,…,N, each of the form

```text
A_{label(p)} Tₚ (λsₚ fₚ. rest)
```

ending in `r T★ G_O G_V G_U G_R`. Here fₚ denotes four separate
binders. Tₚ can use earlier sites, T★ and G all sites. They can
contain further calls. This construction includes N = 0.

**Channel paths.** Write `Gᵢ = λz.Eᵢ`. With Scrub's assignments each
Gᵢ can only preserve its ground input or return a term whose head is
independent of it. This follows by normalizing against a fresh ground
variable. No call outside Gᵢ can bind that variable. Since the composition
must return fresh x, all four preserve their inputs. Now follow Eᵢ under
Scrub. A reader gives a g head, a state gives b and any rigid head
persists. The only possibilities are z, a slot applied to a smaller
expression, or an inner allocator whose callback body we enter.
The latter has a fresh state and slots. Its state argument is ignored
in Scrub and Word. Word i rules out a slot of any other channel along
this path, since the first such slot returns b and earlier i slots are
identities. Thus this single syntactic path ends at z and uses only
i slots, possibly including slots of inner calls.

**Inner binders.** In Ring i→j the j word uses only j slots, and
inner allocations in that word hand out identity j slots. For the i
word, eliminate inner allocations from the inside out. At a call
whose own i slot is unused on the path, its body is independent of the
new state and slots after the deeper eliminations. If the slot is
used, take the prefix P before its first occurrence, a composition
of enclosing i slots. Upon re-entry the own i slot is Z. Thus its
ordinary action on any argument gives `P b` and the call gives
`P (P b)`, independent of z. More explicitly, one can stop at the
deepest binder using its own slot. Independence then propagates
out through each preceding slot and callback, since these allocators
ignore their state arguments and the *whole callback* is then
independent of z. No normalized surviving path reads r. Equivalently keep the
reader's seed y symbolic, erase every ignored state argument, and
perform these reductions before instantiating the physical slots.
The j word applied to this result cannot reintroduce y. Eliminating
the physical sites cannot introduce y either, since only the reader
seed supplied it. This contradicts the ring test. Each channel is the
first of one edge, so there is no such inner use.

Consequently each Gᵢ acts as the composition of a word Wᵢ of physical
i slots, outermost first. This statement holds in **every** subsequent
row. Each allocator there calls its callback at the head. For an inner
call the callback result is independent of its new arguments by
induction from the inside out. Hence even arguments that depend on
the callback cannot change this conclusion.

**Common support.** Ring i→j now starts with the slot word `Wⱼ Wᵢ`
ending at y. Eliminate physical sites in reverse order while earlier
slots are formal variables. A missing site has no effect. If its first
occurrence is i, re-entry cuts off at this occurrence with b. As above
the result loses y. If its first occurrence is j, write the word as
`P jₚ Q` with P free of that site. The ordinary j slot is I. Each i
slot at p acts by prefixing P to its argument, since on re-entry the
first j at p returns that argument. Delete the site's j slots and
replace its i slots by P. These edits preserve the first occurrence
and its channel for every remaining site. They only repeat tokens
already present earlier. Thus a site in Wᵢ but absent from Wⱼ would
lose y. Conversely, if every first occurrence is j the final result
is y. Around the cycle the supports coincide. Call the shared set L.

## 4. Recovering the state path

The following argument replaces the exact state tree in Tsukada's
Lemma 3.9. In particular, it would be wrong to infer syntactic identity
of all subterms from these tests.

### Unfold only what is forwarded

In each Tₚ and T★ make the formal replacement

```text
Aₗ := λk Φ. Φ(k, (Fₗᵢ k Φ)ᵢ)
```

with fresh variables F of type `D → C → S`, kept rigid for the
normalization. This is a
placeholder for every allocator here that forwards its input state
on the outer call. It allows slots to use k and Φ arbitrarily. The
physical f variables remain independent. Substitute each earlier
inactive sₚ (p outside L) by its input Tₚ, in the sense of recursive
expansion using only strictly earlier sites. Keep d and the active
sₚ free. Call this partial expansion Part. For Full, expand every
earlier sₚ by the same recipe, active or otherwise. Thus Full can
also be obtained from Part by substituting the full input of each
active variable. In every case take long normal forms. These are
finite substitutions into open terms. In particular a variable
bound inside a state argument does not become bound by a callback.

Use `p₀,p₁,p₂:S` as fresh formal arguments of the state being inspected.
Say the state **forwards v at its heads** if its body is

```text
v (λz₀. p₀ B₀) (λz₁. p₁ B₁) (λz₂. p₂ B₂)                 (1)
```

for v equal to d or a state variable. Each Bᵢ is arbitrary and may
use zᵢ. This guarantees `dec(state) ≡ dec(v)` for *any* subsequent
substitutions for the surrounding variables. Indeed, the three K
arguments erase the Bᵢ. We do not conclude equality on all inputs.

### The terminal test

Full(T★) forwards d at its heads. To see this, the state tests use
actual forwarding, with the physical and formal slots all Z. In
Return i the reader supplies the outer g and asks for x under it.
At the root of Full(T★) applied to the three formal arguments:

* r gives another g, a slot or F gives b and a rigid head persists.
* A pⱼ head gives b on choosing i different from j.
* Hence the only remaining head is d.

Write branch i as `λz.Mᵢ`. Return i selects it with z set to b.
The only possible heads of Mᵢ giving x are pᵢ and another d.
In Depth i, d itself gives `g (λz.Mᵢ[...])`. A second d head in
Mᵢ would give a nested g instead of z. Hence the head is pᵢ in
each branch. This proof uses the two tests on the **same open
normal form** before instantiating d and r. In particular Return
rules out an inner r even if that reader could capture z in Depth.

### Wrappers at the active sites

In Wrap i each ordinary O slot is `λz. k eᵢ(z)` for the input
state k of that physical site. This allocator does not use its
callback to define the slots. Therefore in physical order these
are fixed unary terms relative to b, g and the rigid symbols. As
in Scrub, their composition along W_O returns the reader's fresh x
only if every used slot is identity. Thus at **each** active site,
for each i, its wrapper is identity in that row.

In particular the root of Full(Tₚ) at an active p cannot be a formal
argument pⱼ. Choosing i different from j would give the constant b
regardless of its operand. If its root is d and the ith branch starts
with pⱼ, then j = i. The actual outer call in Wrap forwards every
state, so this use of Full is justified even with arbitrary tails.
The substitution for each F in this row ignores its callback and uses the input state exactly as specified by Wrap.

### Pulling back through a substitution

Suppose Full(T) forwards d at its heads, first for T★ and then
recursively for earlier inputs. Inspect Part(T). In its outer body
the head must be d or some active sₚ. No other head can change to d
on full expansion.

We also use the following fact on one argument V of that head. Write V as `λu.E`. Expand **only the free active state
variables in V**, and normalize V in isolation, before its use by
any parent. If the expanded body starts with pᵢ, so did E. Indeed a
head sₚ cannot turn into pᵢ, because Full(Tₚ) has no formal argument
at the root by Wrap. Its head is instead an unchanged free symbol
such as d, r, a physical slot or F, or a rigid constant. A head other
than an active state variable persists directly.

If the root is d, this proves (1) for Part(T). If it is sₚ, write
the body as `sₚ V₀ V₁ V₂`. Write V'ⱼ for the fully expanded Vⱼ.
The root of Full(Tₚ) is d since no formal argument can be its root
and the resulting root is d. Use fresh names aⱼ for its own formal
arguments. We have

```text
Full(Tₚ) = λa₀ a₁ a₂. d (λz₀.M₀) (λz₁.M₁) (λz₂.M₂).
```

After `aⱼ := V'ⱼ` and normalization, each Mᵢ has head pᵢ. In
particular pᵢ cannot have been in Mᵢ originally. Its only source
is one of the three V'ⱼ. More precisely, start with Mᵢ. Any head
other than some aⱼ would persist. At `aⱼ N`, write `V'ⱼ = λu.W`.
If W has head u, it is u itself since u is ground. Continue down
the strictly smaller N. Otherwise the head of W survives substitution
for u and must be pᵢ. This argument permits duplicated and discarded
operands. It never inspects a discarded operand.

Thus for every i at least one V'ⱼ has body head pᵢ. The three
heads are distinct and there are just three positions. Every V'ⱼ is
used for a different head and **none is identity**. Consequently each
Mᵢ already starts with some aⱼ, with no identity step. The wrapper
test forces j = i. It follows both that Full(Tₚ) has (1) with v = d,
and that the V'ᵢ have body heads pᵢ. By the preceding observation
so do the partial Vᵢ. This proves (1) for Part(T) with v = sₚ.

Iterating at Tₚ strictly decreases the site index. The resulting
chain is a subset D★ of L in increasing physical order. In Part, the
input of each chain site forwards the preceding chain state at its
heads, beginning with d. The terminal state forwards the last one,
or d for an empty chain. In particular their **decoded** equalities
hold even if active sites are resupplied independently and even if
the slots change. Inactive sites must still forward their states.

### A missed site fails Cover

In an ordinary Cover call all states on this chain decode to the
zeroth projection. Hence the terminal reader returns
`g (λx. wO x)`. At an active p, the ordinary O slot on input n
re-enters the callback with state π₁ and V slot K n. Earlier slots
are fixed and later sites allocate afresh. All other V slots are I.

* If p belongs to D★, the terminal state now decodes to projection
  one (index 1). The reader returns `wV b`, which is n since p
  occurs in W_V.
* Otherwise the terminal state still decodes to projection zero.
  The reader returns a term with head g, whatever n was. The
  argument of that g need not be independent of n.

This reasoning applies the partial expansion with the **active**
state at p left free and the other active states as actually
forwarded. No inactive site was re-entered in this calculation.
If L differs from D★, take the first position of W_O outside D★.
All earlier slots there act as identities. The fresh x is then
replaced at the head by g, contradicting Cover. Thus D★ = L.

## 5. The remaining queries and the two implications

Here are the exact dependencies on Tsukada v1. Use m and the list
of constraints of [Theorem 4.3, p. 43](https://hexagonmath.org/pdf/2612.02069v1#page=43),
or start with any well-formed 2OLS instance. The five structural
queries are `Ene(O)`, `Ephys(V,O)`, `Ephys(V,R)`, `Esame(O;V,U)` and
`Esame(O;U,V)` of [Corollary 2.13](https://hexagonmath.org/pdf/2612.02069v1#page=22).
Add the one query per constraint of Proposition 2.17. These are
two-valued pass-through queries (Sections 2 and 3.1, Group 4 of
Section 3.3). The only ground symbols in them are a and the whole
term c(a). The target in each case is c(a). We use their explicit
allocator form `λd Φ. Φ(d, F)` with F a tuple of four slot terms,
possibly mentioning d and Φ. These d variables have the **old**
type `D₀ = o → o → o → o`.

Translate each such query into one leaf test. Use b for a and y for
c(a). Leave the old argument syntax intact inside the following
adapters. Put `enc(t) = λp₀ p₁ p₂. t (p₀ b) (p₁ b) (p₂ b)`, so
`dec(enc(t)) ≡ t`. For root, reader and each allocator respectively
use

```text
enc(oldRoot)
λk w. oldReader (dec k) w
λk Φ. Φ(k, F[d := dec k, oldCallback := λt f. Φ(enc(t), f)]).
```

Here oldCallback names the callback formal in the original F.
The outer call forwards **k itself**. Only a call through the
adapted old callback sends an encoded state. This distinction lets
Part apply even inside discarded subterms.

**From any solution.** Keep just L in physical order, retaining
its labels. Renumber all four words accordingly. The translated
query on the given solution agrees with the old query on
Tsukada's four-word term for this structure (Section 2.1). That
term calls the indicated allocators in order, always sending the last
state received, then calls the reader with that state and the four
compositions of received slots.

For clarity, compare the two remaining bodies backward along the
physical spine. Earlier retained states can be arbitrary, provided
the old ones are their decodings. Use identical slots at those sites.
Earlier inactive sites forward the actual input, with arbitrary slots.
At the end the decoded state equality from Section 4 and the four
word equalities give the same reader application. At an inactive site
the allocator calls the callback with the unchanged state and some
slots. The induction holds for those slots, even if they contain that
callback. At an active site its input decodes to the preceding retained
state. For the actual new callback Φ, the term `λt f. Φ(enc(t), f)`
agrees with the old callback by the induction hypothesis applied to
fresh t and f. Hence the old slot expressions give equal slots by
congruence. Apply induction again on the ordinary call with k itself
and these slots. This proves the comparison, including arbitrary
nested re-entry. One can do the induction entirely by conversion in
open contexts.

The old term uses neither a nor c. At ground type a closed old query
on it reduces to a or c(a) since those are its only ground symbols.
Thus a returned y forces c(a). By Corollary 2.13 the five tests force
nonemptiness and, after keeping first occurrences, physical order on
O,R and a common second order on V,U. By Lemma 3.2 dropping the
duplicates preserves every two-valued test. Proposition 2.17 now
implies that this labelled sequence with its two orders satisfies
all the constraints.

**From a satisfying structure.** For the labelled sequence of length
M, abstract d, the m allocators and r. Beginning with d, at each
position call its label's allocator on the current state and a lambda
binding the next state and four slots. At the end apply r to the last
state and four terms `λz. f_{i₁}(...(f_{i_M} z)...)`, using each
channel's slots with sites listed in its own order. This gives a
closed pure witness by Tsukada's construction with the new state
type. Shape reaches the reader. Scrub and Word use only identities on the tested paths.
Ring passes by common support. Return and Depth each use a single
state selector, Wrap gives identities and Cover re-enters at a
retained site each time. The comparison just proved, or direct
induction over the chain, transfers the structural and constraint
tests. The conjunction in Section 1 therefore solves the equation.

These are finite effective operations on typed syntax. Compute the
2OLS instance and the indicated queries by Tsukada's constructions,
generate the fixed rows and adapters, and print applications and typed
abstractions with de Bruijn indices, shifting old indices under fresh
binders. No candidate or solution length is needed. The number of
rows before packing is 25 plus the number of constraints. The only
free variable after packing and abstraction of Γ is the single X.
The construction proves ordinary many-one hardness. It does not supply
a machine-checked printer. The order-six bound concerns the unknown,
not the internal types of arbitrary unnormalized presentations of a
fixed target.

## 6. Worked examples and bounded checks

One label suffices for these examples. Write `f` for the four fields
bound in a callback and `r k f` for the reader applied to k and those
fields. The one-site example and a variant that skips the site are

```text
λd A r. A d (λs f. r s f)
λd A r. A d (λs f. r d f).
```

Both expose exactly the same four words, each containing the sole site
once. In Cover the first call starts with index 0, giving an outer g.
Its O slot re-enters at index 1 with the V slot returning x. In the
first term the reader therefore returns x. In the second term it
still uses index 0. The second call has O slot Z, so it returns
`g (λu.b)`. The entire result is `g (λx.g (λu.b))`. The skipped site
escapes the other 19 calibration tests.

**Why not require exact forwarding?** In the first example replace s
as the reader argument by

```text
λp₀ p₁ p₂. s (λz. p₀ (r (λa₀ a₁ a₂.z) f))
              (λz. p₁ (r (λa₀ a₁ a₂.z) f))
              (λz. p₂ (r (λa₀ a₁ a₂.z) f)).
```

The inner occurrences of r persist in the open long form. Nevertheless
each branch starts with the required parameter. In Depth, r applies its
state to Jᵢ, so the inner call returns z. In Return and the translated
queries, the arguments used to decode the state discard the extra calls.
This passes all the calibration and structural rows. Requiring literal
forwarding would reject it. In contrast, replacing every branch by
`λz. s p₀ p₁ p₂` repeats the state call before reaching the parameter.
This fails exactly the three Depth rows.

### Check the examples

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/check.py
```

The [standalone script](../../experiments/closed_children_overnight/check.py)
constructs simply typed terms. It reduces heads in environments with
delayed arguments, then quotes at the declared type with fresh levels.
The harness abstracts over X to plug in different replacements. This
extra binder is absent from the actual matching input. The expected
target has level 0 as head, with the two child bodies at levels 1 and 2.
There is no call to the extraction argument in the normalizer.

* **PASS** on Python 3.9.6. Eleven calibration examples gave the
  specified failure sets. They include swapped branches with an
  inverse swap, a hidden reader at the state root, repeated slots,
  an inner allocation and a witness using rigid symbols at an extra
  atom. The skipped-site and repeated-state failures are as above.
* **PASS** on nine examples including the five adapted structural
  queries. The empty support fails nonemptiness. Reversing only O
  fails its physical-order test. Reversing only V fails one of the
  two order-comparison tests. Reversing V and U together passes.
* For each example the actual packed equation agreed with the
  conjunction of the separate tests. Twelve more checks place
  a bad ground result, a nested g or a discarded argument in
  each of four positions in a join. All twelve fail as required.

The checks use one label, at most two physical sites, no randomness
and at most 200,000 head steps per normalization. Exhausting the
budget raises an error. These tests omit the 2OLS constraint compiler,
the machine encoding and all unbounded searches. No complete repository
replay or independent Lean review was run. The ordinary argument above
needs independent review before integration. The next decisive check
is a separate verification of the three-head substitution argument in
Section 4, with arbitrary terms inside discarded operands and re-entry
into the same callback.

## 7. Exactly two Wrap rows suffice

**Follow-up for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7728934707),
15 December 2026. Ordinary proof for review.** Fix all rows other than
Wrap in Sections 2 and 5. Any two of the three Wrap rows imply the
third. This yields **19 calibration rows** and **24 plus the number
of constraints** before packing. For each choice of just one Wrap row,
a false 2OLS instance passes even the packed test. This also rules out
keeping none.

This threshold concerns this particular translation of general 2OLS.
It gives no lower bound on other tests, on the order of the unknown
or on reductions restricted to instances generated from PCP. The
separate [Lean construction](branch.md) re-encodes the state on the
ordinary call too. Nothing in its proof depends on this change.

### Why two work

Here is a second proof of the state step adapted from Takeshi Tsukada's
[Lemma 3.9](https://hexagonmath.org/pdf/2612.02069v1#page=37).
Use the definitions of Part, Full and (1) in Section 4. Leave d, r,
the physical slots and the F variables free. We track three fresh
ground names from the reader's state argument back to the root d.

**Find the path first.** Let J be the two tested indices. By the Wrap
composition argument, every active site p satisfies `k eᵢ(z) ≡ z` in
each of the two corresponding rows, with k the input there. Thus
Full(Tₚ) cannot start with a formal pⱼ. One of the tested i differs
from j, and its result would be b. A formal root of Part(Tₚ) would
also persist in Full. This uses no assumption on the arguments of pⱼ.

Return and Depth give (1) for Full(T★) with v equal to d. Trace the
root of Part(T★). Whenever it is sₚ, continue at Part(Tₚ). Site indices
strictly decrease, so there is no repetition. The root of each new
state is independent of its formal arguments by the preceding paragraph.
Any head other than an active sₚ or d would therefore persist to the
root of Full(T★), which is impossible. The path ends at d, possibly
immediately. Its sites form a subset D★ of L.

**Track the arguments.** At each link the long body in Part has form
`v V₀ V₁ V₂` with v the next state or d. Inside each V expand all free
active states using Full, separately, before inserting the current
triple of unary arguments. This includes side occurrences of v if v
is a state variable. It is just substitution on finite open terms.
A branch `λz.M` cannot acquire a formal head pⱼ or a head z in this
expansion. An active state at the head expands to a term whose head
is a free symbol independent of its own arguments. All other heads
persist. Use fresh binders throughout.

Start with `(K c₀, K c₁, K c₂)` for distinct fresh ground variables cᵢ.
At each link substitute its incoming triple q for the three formals
in the expanded V's. The three resulting unary normal forms are the
next triple. For a unary normal form `λu.N` record colour j if N is
cⱼ, record identity if N is u, and leave it uncoloured otherwise.

An outgoing colour must occur among the incoming colours. Indeed,
inspect M before inserting q. At `pᵢ B` a constant colour in qᵢ
returns that colour. An identity in qᵢ continues the inspection in
the strict subterm B. For any other qᵢ, substituting a ground operand
for its binder cannot change its different head into a colour.
A head other than a formal in M persists, and none of the fresh names
was in M. This argument permits arbitrary duplication, erasure and
nested callback uses in B.

At d all three colours occur in their original order by (1) for
Full(T★). No step could have lost one. With just three positions,
**every triple consists of the three distinct constant colours**.
In particular there is never an identity step. Each link must already
have had a permutation of p₀,p₁,p₂ as its branch heads in Part. These
permutations work on every triple of constant functions since the
operands of those heads are discarded.

**Determine each permutation.** For a site p on the path, compose the
permutations from Part(Tₚ) down to d. Write τ so that on the three
initial colours the argument in position j at d is `K c_{τ(j)}`.
Substitute b for all colours except cᵢ, substitute z for cᵢ, and
instantiate d and the other free symbols as in Wrap i. This computes
`k eᵢ(z)` at that site. The result is z precisely when τ(i) = i.
Both tested indices are fixed, so τ is the identity. The whole path
has identity permutation already, as does the empty suffix at d.
Cancelling adjacent suffixes proves (1) for every link in Part.

**Check the sites off the path.** In Cover, re-entry at an active
site replaces its state by π₁ and its V slot by K n. Earlier slots
are fixed. Inactive sites still forward. The link equalities after
decoding give projection 1 at the reader exactly for a site on the
path. There the V word returns n by common support. Else the reader
selects projection 0's branch and returns a term headed by g. The
first omitted site in the O word would therefore give an extra g
under the outer one. Cover implies D★ = L, including when L is empty.

Thus every active input decodes to the root in an ordinary forwarding
run. In the omitted Wrap row each used O slot is consequently identity,
so that row follows. More generally (1) gives the decoded equalities
with arbitrary earlier active states and slots. This is exactly what
Section 5 needs to compare the callbacks on fresh arguments. It does
not assert equality on arbitrary nonconstant state arguments.

### Why one fails, even with all five structural queries

Take two labels α, β and the following instance of
[Definition 2.14](https://hexagonmath.org/pdf/2612.02069v1#page=22).

```text
First_≺({α})
GapEx   ({α}, {α}, {β})
GapEmpty({α}, {α}, {β})
```

The first visited position must carry α. At that position the last
two constraints require and forbid a witness for the same gap. Such
a witness would be a β later in both orders and earlier in visit order
than every physically later α. The instance is well formed and false.

For the sole retained Wrap index i use the following closed pure
substitution. The type is `D → A → A → C → o` of order six. Write
f,h for the four slots each, and compose outermost first.

```text
Xᵢ = λd Aα Aβ r.
       Aα (Pᵢ d) (λs f.
         Aβ s (λt h.
           r (Qᵢ d t) (fO ∘ hO) (fV ∘ hV) (fU ∘ hU) (fR ∘ hR)))

i = 0 or 2
Pᵢ d   = λp₀ p₁ p₂. pᵢ (d I I I)
Qᵢ d t = λp₀ p₁ p₂. t (K (d p₀ p₁ p₂)) p₁ (K (d p₀ p₁ p₂))

i = 1
flip k = λp₀ p₁ p₂. k p₂ p₁ p₀
P₁ d   = flip d
Q₁ d t = flip t
```

Use the same substitution everywhere. The key conversions are

```text
Qᵢ d (Pᵢ d) ≡ d         Qᵢ d π₁ ≡ π₁         Qᵢ π₀ π₂ ≡ π₀.
```

For i = 0 or 2 the first conversion discards `d I I I` under K.
For i = 1 it cancels two flips. In particular these equalities
hold before choosing any reader. The last one explains the error
in the weakened test list. A switch to state 2 can become state 0.

* **Calibration.** Shape, Scrub, Word and Ring ignore the state and
  see the same two sites in every word. Return and Depth receive d
  itself. On root πⱼ, both ordinary site inputs equal πᵢ for i = 0
  or 2, and equal `π_{2−j}` for i = 1. Thus Wrap j passes exactly
  when j = i. In Cover, a switch at either site passes π₁ to the
  end. Its V slot returns the saved argument and the other V slot
  passes it through.
* **Structural queries.** The O word is nonempty. In the two
  physical-order and two order-comparison queries the ordinary
  reader sees state 0. Both ordinary site inputs decode to 0 or 2.
  A slot testing `k u (...) u` therefore passes u before re-entry.
  The first switch at a site sends state 1, since repeating one
  argument three times at a projection selects that argument. It
  stores the continuation at this site in the scanned word. Earlier
  slots still pass, and in the common order α then β that stored
  continuation is read before any later slot could cause a second
  switch. Thus both outer calls return their arguments, giving y.
* **Constraint queries.** Use Tsukada's
  [C1](https://hexagonmath.org/pdf/2612.02069v1#page=23) and
  [C4–C5](https://hexagonmath.org/pdf/2612.02069v1#page=25) with
  the Section 5 adapters. First reads α on V and returns y.
  For both gap tests, β's ordinary O slot passes y. The O slot at
  α switches to 1 and saves K y on R. It saves K y on U for GapEx
  and K b for GapEmpty. Now α passes on V and the new β slot on V
  switches to 2. The earlier α slots are frozen. A faithful reader
  would use U and hence return y and b respectively. Instead
  `Qᵢ π₀ π₂ ≡ π₀` selects `wR (wO y)`. The frozen R slot at α
  returns y in **both** tests.

Only the two removed Wrap rows fail. Section 1 therefore packs the
remaining 26 rows to a matching equation with a solution even though
the original instance has none. For example the fixed right side can
be `λH. H (λx y. x) (λx y. y)` of order four. No extra atom, rigid
symbol, free parameter or capture is used in Xᵢ.

### Bounded verification

Run the [two-label check](../../experiments/closed_children_overnight/state_path.py)
from the repository root.

```sh
python3 -B experiments/closed_children_overnight/state_path.py
```

| Candidate | Failing rows among all 28 |
| --- | --- |
| Ordinary α then β | GapEmpty |
| Ordinary β then α | First, GapEx |
| Physical β then α, visit α then β | GapEx |
| X₀ | Wrap 1, Wrap 2 |
| X₁ | Wrap 0, Wrap 2 |
| X₂ | Wrap 0, Wrap 1 |

The script checks the six terms above on every row and packs each
of the eight subsets of Wrap with all other rows. It also checks two
positive cases for every subset. Remove GapEmpty for ordinary α then β,
or remove GapEx with physical order β then α and visit order α then β.
Both packed equations now pass with the indicated ordinary witnesses.

Six more controls exercise skipped sites, repeated calls, a hidden
reader, capture, duplication and an extra atom. Each runs on the 20
calibration rows. A full pack with these extra callbacks can exceed
the strict evaluator's Python recursion limit. For these six
controls alone the script uses two packs of ten.

Two evaluators share the typed input terms. One computes β-normal
η-long forms using `check.py`. The other evaluates functions directly
over {0,1,2}. It uses b = 0 and rigid symbols constantly 0. For rows
it sets g(f) to 1 if f(2) = 2, else 0. For the displayed packed target
it sets H(f,h) to 1 if f(2,0) = h(0,2) = 2, else 0. Only the intended
variable in each tested body can return 2. A nested g or H returns at
most 1. This distinguishes the specified targets here. It gives no
decision procedure for arbitrary equations.

**PASS** on Python 3.9.6 for 288 row checks and 76 packed checks
with both evaluators, with a budget of 200,000 head steps or evaluator
visits per term. Exhaustion raises an error. The direct evaluator
checks the same syntax. I compared the three translated constraints
with C1, C4 and C5 in v1. The evaluators do not check that translation.
No Lean build or full replay was run for this follow-up. An independent
reader should check why a side occurrence of an active state cannot
introduce a fresh colour, then trace the two re-entries in the gap tests.
