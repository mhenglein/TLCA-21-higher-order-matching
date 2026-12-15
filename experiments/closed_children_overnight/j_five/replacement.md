# Replacing a dark call by lower-order operations

**Draft ordinary results for order five at J.** If the erased
supplies of each order-four parameter can be implemented from
below in syntactic order and from above in the positive order,
at most n uses of order-four parameters suffice in an extended
search for n requests. The extension consists of fixed binary
queries on the original parameters. It can be expanded away
after the search. The condition is effective and handles some
calls which are [not conjunctions](segments.md#7-the-precise-remaining-restriction).

Two small obstructions are important. A binary operation and
a unary one in the same callback already suffice to defeat
**every** replacement of the specified form on three trials.
Also, even identical repeated supplies cannot in general be
contracted by identifying their bound variables. Neither fact
is a lower bound on the size of a smallest solution.

The route combines [marking one site per request](segments.md#2-mark-one-syntactic-site-per-request)
with the project's [use of prices to justify expanding edits](../../../research/stretch.md).
The [one-operation result](../../../research/stretch-operations.md)
uses a related reconstruction by probing. The
[two-input obstruction](../../../research/twins.md) concerns
a different interface and a rigid target.

## 1. The finite criterion

Use the [two-level semantics](rows.md). The n requests for one
unknown may be before or inside. Take the erased global assignments
of [the single-source rule](tokens.md#1-marking-a-source).
They are written over b alone. Work with a spare and do the
separate inhabitation check for pure solutions as in
[the path argument](segments.md#2-mark-one-syntactic-site-per-request).

Add formal binary queries P of type `o → o → o` to the leading
context. Use the [finite family of promises](cuts.md#1-a-fixed-finite-family-of-global-tests)
computed on the erased globals at the n indices. Their entries
are misses or projections. A promise can be used also before.
At an index requiring the first hole, the erased expression on
two free ground names must normalize to that very name.
There is no p or g in the expression. The argument for the
second hole is the same. A miss is least.

Thus the extended problem assigns each added symbol its
promised projections and misses. Any solution of the original
problem is available here. Conversely expand each symbol with
the term witnessing its promise, using the **original** globals.
Interpretation on erased globals is at least the promised one,
and restoring the original supplies can only improve it.
All applications and expansions avoid capture. This proves
equivalence. Even arbitrary finite arities of such ground-hole
queries add no power here. Encode the index of a selected
hole by binary questions on that same probe with its holes
relabeled, then use a binary decision tree. Only the colors
where the original returns a hole matter.

For every leading parameter a of order four ask for a term D
of its type in the context of

* all original leading parameters of order at most three,
* the formal binary queries, and
* the spare b.

The formal arguments abstracted in D have order at most
three too. On the erased assignments at each t, require that D
be **at least** the dark supply of a, on the [positive tests](rows.md#1-terms-and-levels)
at t's level and every later level. In particular it must
work for all denotable arguments at the tested level, regardless
of how those arguments arise. The same D must serve all t.
For a term replacing some other parameter the choice may differ.

This is an effective condition. Abstract the allowed context of D.
The resulting type has order at most four, so
[finite enumeration with representatives](rows.md#2-computing-the-finite-data)
suffices, testing at both levels. To be precise, enumerate
terms over **b alone**, with no g even before. Use the same
ground-variable bound and raw-table closure there with the
production for g omitted. In the completeness proof the supplied
values in the tests may still mention g or p. The renaming of
extra ground variables introduces neither. Keep a full raw
representative at each resulting type and compare using
the required denotable inputs. This avoids accidentally giving
the answer access to the success name.

## 2. A bound even for copying replacements

**Theorem.** If the condition holds, existence of a common
solution is decidable. For a yes it suffices to consider
extended long bodies with at most n written applications of
order-four parameters in the entire tree.

Choose an extended long body of minimum cost among successful
ones. Here is a cost ordering so the argument does not
assume that a syntactic replacement is smaller or linear.
Interpret o by the natural numbers, arrows by monotone maps
with pointwise order and b by 1. For
`A = A₁ → ... → Aₖ → o` define a default value e and a size
function by type recursion,

```text
e_A(u₁,...,uₖ) = 1 + sum_j size_Aⱼ(uⱼ)
size_A(v)      = v(e_A₁,...,e_Aₖ).
```

For k = 0 this is 1 and the identity size, respectively.
All are monotone. Supply every parameter of order at most
three, including the new symbols, with its default.
For a of order four, assign the pointwise sum of its default
and its replacement D evaluated with these lower assignments.
There is no dependency between prices of different order-four
parameters. The resulting ground number is the cost. Evaluation
is the ordinary function interpretation and respects βη
conversion.

Replacing one occurrence of a by D strictly reduces this
number even after normalization. At its fully applied head
the drop is at least one for all values of the arguments.
To go up the long tree, the edited argument decreases
pointwise under its leading lambdas, strictly on default
inputs. Each enclosing head charges at least the sum of its
argument sizes plus one, **with any additional summand
monotone**. The enclosing head is a leading parameter, a
probe, or a bound local evaluated on defaults when computing
the size. More explicitly, at a ground subterm assign defaults
to all its surrounding local variables. The changes are
weak decreases on arbitrary monotone assignments to such
locals. At default assignments the strict decrease follows
inductively from the size summand at each application.
A ground spare has no proper argument to edit. This proves
strict decrease at the root without any bound on copies of
the argument introduced by D.

Now tag the source of the normal answer once for each
request as in [the active-path proof](segments.md#2-mark-one-syntactic-site-per-request).
The additional probe symbols have no source. If there were
more than n sites of order-four parameters, choose a site
unmarked in every request. At any t first erase its supply
at just that site. The same answer survives by substitution
in the tagged conversion. Replacing this dark supply by D
preserves success by the criterion. The actual lower parameters
of D only improve on their erased assignments. These
comparisons hold under all intervening abstractions by the
two-level substitution lemma. Thus the new term succeeds
on every row, contradicting minimal cost.

For a finite search one may even bound just the number of
such sites **on a path** by n. Write l for a maximum arity
of the types in play. Each order-four head can introduce at
most l further variables of function type on a path.
All lower heads introduce only ground variables. Keep the
leading context and at most nl extra function variables.
To see that ground variables cause no problem, take one
plus twice the maximum product of raw value counts for the
leading and extra function contexts just listed. Use that
as the ground-variable allowance, with l more when entering
an argument. Exactly the [ground support argument](rows.md#2-computing-the-finite-data)
applies. Fix all non-extra-ground assignments, normalize
leaving the extra ground names free, and a hit depends on
at most one such name per level and assignment. Renaming
does not add an order-four site. In the finite raw-table
closure keep the remaining path budget as well, decrementing
it on entering an argument of an order-four head. Start
with n and no extra variables. The closure is finite and
its derivations print genuine terms. Finally expand probes
and apply the spare convention of section 1. The bound n
is **before** expanding the probes.

## 3. A nonconjunctive family with a replacement

Use these types over one atom.

```text
P = o → o → o     S = o → o     C = P → S → o
Y = C → o         X : Y → C → o
```

Their orders are 2, 2, 3, 4 and 5, respectively.
L,R denote the two projections at P, D the constant returning
b there, I the unary identity and K the unary constant former.
Write

```text
B_q c = c L (λz. c q (K z))     with q in {D,L,R}.
```

Suppose the dark supply of y is always of this form.
The ground-hole query

```text
Q x w = y (λf v. f (v x) w)
```

recovers q. At the outer L it uses v on x. At the inner
call this gives precisely `q x w`. The extended term
`λc.c L (λz.c Q (K z))` therefore reconstructs the dark
supply exactly, including when the inner operation fails.
It uses c twice. The case q = R is
[the supply B](segments.md#7-the-precise-remaining-restriction)
which cannot be described by a fixed conjunction inside.
Even a collection of several such order-four parameters
with independent choices of q satisfies the criterion if
all remaining parameters have order at most three.
There is no need to split the whole set of colors into
groups by a total query.

## 4. Two supplies which cannot share a replacement

Keep B = B_R. Add this other dark supply,

```text
Z c = c D I.
```

Use the three before requests below for X with g fresh.
All require `g I`. They are solved by `λy c.y c`.

| y | c |
|---|---|
| Z | `c₀ = λf v.g v` |
| B | `c₁ = λf v.g (λx.f x b)` |
| B | `c₂ = λf v.f (v b) (g I)` |

**Claim.** No ground term over b, the supplied c and any
number of first-order queries over the erased global tuple
can solve these three requests. In particular there is no
replacement of section 1. Here queries may use either global
arbitrarily before plugging in their ground holes. The
postprocessing term can nest uses of c to any depth.

First, Z is below B *inside*. For a denotable inside argument
c normalize over f,v with b,p as the only other names.
If `c D I` hits, the body must have the form `vⁿ p`.
Any f head on this path would have returned b. The body
also succeeds at B. For n positive the supplied v becomes
identity, and for n = 0 it is ignored. This proves the
comparison on all inside tests. The erased c₀ is constantly
b, hence is below both other erased assignments. Thus any
probe selecting a hole on the first row selects that very
hole on each of the last two. To see this, give that hole
p and the remaining ones b and apply inside monotonicity.
The probe has only b and the holes after supplying the
erased globals. A partial promise can be strengthened to
the actual probe.

Take a purported solution in long form and follow the
outer queries on the first row. Each must select an
argument, so all three follow the same branches up to
the first c. Such a c must occur since b fails. Write
that application `c F V`. At c₀ it gives g V. Consequently
V must be identity. In its body over the new variable z,
the query path must end at z. Reaching c instead would
produce another g, and reaching b fails too. Every query
on that path gives the same choice on the other two rows.
Therefore V is identity there too, without any assumption
on the syntax in unchosen branches.

On the second row c₁ requires `F x b = x` for x fresh.
Again the path in the body of F must reach its first
argument without another c. To transport this conclusion
to the third row, note that **the probes on rows two and
three need not be identical**. The erased c₁ is constantly
b and below the erased c₂, while their y assignments are
identical. The same monotonicity argument therefore
preserves each selected projection. So F is L on the
third row. But `c₂ L I = b`, a contradiction. This
last step would not follow from the two comparisons with
the first row alone.

The same proof covers extra independent witness names by
closing them with spares. It does not exclude higher-type
queries or using y itself at a bounded number of sites.
Indeed the displayed solution uses y once.

## 5. Even a pair of equal calls cannot always be identified

Inside, take

```text
T f v h w = f (h (w b) p) b.
```

Then `B (λf v.B (λh w.T f v h w))` succeeds, while
`B (λf v.T f v f v)` fails. At outer L the inner
callback is `λh w.h (w b) p`. Its restart with R gives
p, so the primary inner call returns p. On the diagonal
the callback at R always returns b. The outer L now uses
w b with w constantly b. Here p is the success pin of
an inside assignment. It can be provided as a third
ground parameter to the body, without a free pin in a
solution. Both expressions are typed at order five after
abstracting y in place of B and the ground parameter.
This refutes a contraction of a **given** term, even for
a single supply accepted by section 3.

## 6. Checks

From the root, with Python 3.9.6 and no packages, run

```sh
python3 -B experiments/closed_children_overnight/j_five/replacement.py
```

[The script](replacement.py) compares 207 pairs of applications
from section 3 on the 24 inside and 45 before values of C from
[the table check](rows.py). It also checks the 24 inside
comparisons of Z with B, the three original trials with their
three L,I controls, and both versions of section 5 at both
levels. The typed terms are evaluated by a long normalizer
and by the three-value model.

It separately closes an overestimate of the possible triples
of ground answers in section 4. On each row a result with
ground variables open gives failure, `g I`, or one of those
variables. A g with an unsuccessful body stays unsuccessful
under any capture-free substitution for the older variables
in this calculation. Its fresh binder cannot be introduced
into an older argument by substitution. The three answers
use at most three free names, so allow three and rename
freely when entering the two binder blocks F and V of c.
A query returns one of its arms with an initial segment
of the three rows set to failure. This follows from the
chain of comparisons on the erased rows. At c use the
three displayed application rules directly. In particular
on row three substitute V on b and `g I` for the two new
inputs of F. The resulting closure has 22 profiles and
omits triple success. Adding an inadmissible gate which
takes different arms on the last two rows gives 38 profiles
and includes triple success. This calculation tests the
obstruction independently of following the two forced
paths in the proof.

This is not a Lean verification. The open question is how
to retain a bounded number of calls when some dark tuples
admit no such replacement and other calls still demand
different moves on different histories.
