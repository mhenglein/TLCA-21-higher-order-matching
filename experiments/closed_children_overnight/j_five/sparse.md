# A before request need never fork

**Draft ordinary theorem for review.** In the
[two-level search](rows.md) we can restrict every application
of a higher global as follows, retaining all possible witnesses.

* An inside row creates only inside rows.
* A before row creates at most **one before row in total**,
  across all children. Every new local entry in that row is a
  projection or a miss. It can also create inside rows.

Consequently, along a branch the number of before rows never
increases. Even across an entire cut of a successful tree there
are at most as many before rows as requests at the root. The
inside rows remain unbounded in this argument.

The proof combines the tagging idea of the
[single-occurrence argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/60d0ddae26df953987355e5c8dcebbd2758379c2/research/once_five/proof.md#2-at-most-h-sites-have-to-remain-external)
with a comparison that uses the low order of a callback's inputs.
In particular one tagged subterm can still run many times.

## 1. Inside observations of an erased argument

Use [the two levels and their order](rows.md#1-terms-and-levels).
For a before term M let M⁻ erase g by replacing it by `λf.b`.
Inside, M and M⁻ agree. Indeed g and this constant are equal
there, on every argument.

**Lemma.** Suppose M,N are before terms of the same type of
order at most three. If the inside hits of M are included among
those of N, then M⁻ ≤ N **before**.

The inside part is immediate. For a hit before, supply M⁻ with
its full list of arguments. Their orders are at most two. By
[the low-type description](rows.md#1-terms-and-levels) choose
as representatives the projections, constant b and constant
`g I`, including ground constants when arity is zero. Inside,
use the very same projections, replace b by b and replace each
such `g I` by p. These are deliberately chosen inside test
arguments. They need not be shifts of the before arguments.

M⁻ contains no g. On the new arguments its long ground form can
only be b or p. On replacing p by `g I` it must be `g I`,
by the premise about the original hit. Therefore it was p.
By the inside inclusion N on the new arguments is p too.
Substitute `g I` for p in this conversion. Since N is a before
term the substitution restores the original call. This proves
the lemma. It also shows M⁻ ≤ M.

The order restriction is real. At order four take
`M = λh. h I` and `N = λh. h (λx.h I)`. Every inside argument
h has a representative built from b and p only, by erasing g.
Its long form is `λs. sⁿ a` with a = b or p. Both terms on
this argument return a, including n = 0. But at h = g only
M hits before. Thus the displayed implication fails one order
higher even for pure M and N.

## 2. The finite menu

Fix a global value y at the before level. Its type has order
at most four. Write its arguments as M₁,...,Mₖ, each of order
at most three. A menu entry consists of

1. a finite set of inside tests on each argument, with inputs
   of order at most two, and
2. either no further test or a single test before on one
   argument. The latter uses only projections and misses.

Each test demands a hit. Call an entry sufficient if all tuples
of before argument values meeting its tests make y hit before.
One can enumerate the sufficient entries and keep just
inclusion-minimal ones. Use the effective lists in
[section 2](rows.md#2-computing-the-finite-data) of the search,
including only denotable values. On an inside row use inside
tests alone, with the same definition of sufficiency for inside
values. That case is complete simply by taking all positive tests
of a successful tuple.

We prove that on a before row every successful tuple also meets
some sufficient entry. Print y in long form with its k formal
arguments c₁,...,cₖ free in the body E. Supply long before
representatives Mᵢ of the tuple. In E give each occurrence of g
a distinct tag. At each fully applied occurrence of a cᵢ insert
a separate copy of Mᵢ, tagging its g's separately too. Every cᵢ
in the long body occurs as a fully applied head, including
occurrences in arguments of other c's. Work with fresh names
and capture-free substitution throughout.

The tagged normal form is `gₜ I` for one tag t. Indeed forgetting
the tags preserves conversion and preserves long normal forms.
Erase every g except that tag, then restore that one. This
substitution in the conversion preserves the hit, irrespective
of how many times a tagged expression was duplicated or erased.

For the inside part of the menu take all positive inside tests
of each Mᵢ. If Nᵢ meet them then Mᵢ⁻ ≤ Nᵢ before by the
lemma. This permits replacing the erased copies in any contexts.
If the surviving tag came from E itself, these inside tests
suffice. We may also restore any erased g of E, since `λf.b ≤ g`.

## 3. One test for a surviving application

Otherwise t came from a copy at a subterm
`cⱼ U₁ ... Uₘ` of E. Restore *all* g's of this one copy of Mⱼ.
Restoration preserves the hit by monotonicity. In the arguments
Uᵢ leave all g's erased, including those of inserted copies.
Call these partially evaluated argument expressions Vᵢ.

All free variables of this applied subterm except b and g are
**ground** variables z bound in E. This is the second use of
the order restriction. Each argument to a c is of order at most
two, so its initial binders have ground type. The same holds
for the argument of g. Inserting copies of the Mᵢ does not
capture the Vᵢ under new binders.

Normalize `Mⱼ V₁ ... Vₘ` with z free. It must be `g I` already.
To see this, this is now the only subterm containing g in
the whole ground experiment. A normal form headed by b or a z
would have no g at all. If the head is g, write the argument as
`λx.D`. Apart from x the possible heads in D are b, z and g.
None can become x by a before substitution for z, since the
binder of x is fresh. Therefore if D is not x, the g-headed
expression misses at every before assignment. It also misses
at every inside assignment since g cannot return p. Abstracting
over z, this is equal in the two-level model to constant b.
Replace the applied expression by b under its old binders.
This would preserve the hit even through copying, by section 1
of the search, and leave no g anywhere, a contradiction.
So D is x.

Use Vᵢ with all z set to b for the one before test on Mⱼ.
The preceding identity proves it passes. These inputs have
order at most two and contain only b as a free name. They are
therefore projections or misses, as required.

Suppose N₁,...,Nₖ meet the menu. The applied subterm with Nⱼ
and these same Vᵢ hits before at all b assignments to z, hence
at every before assignment by monotonicity. At the inside level
the old subterm `g I` misses, imposing no requirement. This
comparison is pointwise under all enclosing binders and therefore
supports replacing the *whole applied subterm*. Now replace all
erased copies, including in the Vᵢ, by the appropriate Nᵢ, and
restore the remaining occurrences of g in E. All changes preserve
the hit. We have proved sufficiency and completeness for the menu.

Taking only these moves in [section 4](rows.md#4-the-search-for-a-witness)
is therefore sound and complete. An application chooses a
sufficient entry per row, pooling the required tests at each
child as before. For completeness take an entry satisfied by the
given arguments and use induction on their syntax. This
also handles a global applied to no arguments. A local head
already sends a before row to at most one child.

## 4. Exact shape of the outstanding problem

For a fixed input, the initial choices are finite. Trace a
before request from one such choice. At each step it either
stops or goes down one edge. A branch that uses a local operation
to continue it must select the column's indicated projection.
New local columns along the trace never contain a before hit.
These restrictions apply simultaneously to all initial requests.

After all before requests have disappeared, the remaining
constraints are pure bit tests. Replace g by `λf.b` in all
inside assignments and read p as true, b as false. This is the
ground observation covered by the
[repository's cellular result](../../../research/observations.md#projection-targets-at-every-order).
With the spare convention a finite list at this point can
equivalently be tested by applying a common unknown to these
arguments and asking for the exposed leaf p each time. One
fresh rigid head can expose the list in a single target, with
p bound outside and inaccessible to the witness. Close any
extra witness symbols by spares. For the pure convention,
first check pure inhabitation in the current parameter context.
If it fails there is no pure answer. If it succeeds use a
fixed pure ground inhabitant of that context in place of b
in the long witness. Spare occurrences there are ground.
This cannot remove a positive test since b is least.
We use this for the all-inside case with no before constraints.

The remaining question is how to control the inside tests
accumulated **while** at least one before request is still
present. Deciding each all-inside list once it occurs does
not give a bound on the lengths of these paths.

## 5. A worked example requiring both levels

Use a binary selector P, a unary operation S, and first and
second projections L and R. Write `K z = λw.z` and I for identity.
Set

```text
P = o → o → o                  S = o → o
C = P → S → o                  order 3
Y = C → o                      order 4
X : Y → (S → o) → o → o        order 5

y c = c L (λz. c R (K z))
M f v = f (g v) (v b)
N f v = f (g v) (g I)
Q f v = f b (v b).
```

Here g and b are the arguments of the witness
`λy g b. y (λf v. ...)` supplied in a before test. With M, the
operation `λz. M R (K z)` is I, and y M gives g I. With N the
operation is `K (g I)`. The result is `g (K (g I))` and fails.
With Q the result is b and fails.

N passes **all before tests that M passes**, if only before
inputs are used. At R it always hits and at other heads any hit
of M is unchanged. Q agrees with M on **all inside tests**, since
a g head never hits inside. Neither collection alone suffices.

One sufficient menu entry met by M consists of just

* a before hit on L,I and
* an inside hit on R,`K p`.

Indeed the second forces `λz. c R (K z)` to be identity. The
term c cannot contain p, and only the fresh z can supply it
after applying that operation to p. The first then ensures the
before hit. In particular the two tests concern the same callback
and there is only one before test.

## 6. Checks

From the root with Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/rows.py
```

[The program](rows.py) closes the tables of C from the preceding
example under f and v. Inside, use the two constants. Before,
use b and the possible g heads, whose arguments come from inside
tables with f and v shifted. The input to that g is the fresh
ground variable, playing the role of the pin. No other head is
possible in the long form, so these rules cover C at this type.
They give 45 distinct before tables (each records both levels)
and 24 inside tables. Typed representatives of every table are
checked on all entries using [normal forms](../check.py) and a
[three-value evaluator](crossing.py).

For four fixed globals applied to each before table the code
checks both the result and, on each success, that all inside
hits plus at most one permitted before test suffice against the
entire list of failing tables.

| Application | Hit | Miss |
|---|---:|---:|
| `c L (λz. c R (K z))` | 20 | 25 |
| `c L (K (c R I))` | 20 | 25 |
| `g (λx. c L (K x))` | 19 | 26 |
| `c (K (K (g (λx. c R (K x))))) I` | 17 | 28 |

It also checks the three examples of section 5 and small cases
of the order-four counterexample. These checks are specific to
the displayed terms and types. The general menu proof, the
input reduction and the bound equivalence are ordinary arguments
awaiting review. There is no Lean verification here.

[The single-source refinement](tokens.md) also tracks the old
source of an inside request, separating it from fresh returns.
