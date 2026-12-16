# A stopping bound by testing the callbacks on projections

**Ordinary theorem for review.** For the fixed target
`J = λg.g (λx.x)` the following finite test suffices at
order five. It allows many arguments per global, many
functional slots per argument, different arities and
arbitrary ground slots.

Erase the sources in the inputs. In a callback, query
every functional slot in a fixed order, branching on its
arguments. At the leaves evaluate the real callback on
the projections selected, with the ground slots unchanged.
At every order-four global check whether replacing its
callbacks this way preserves **inside hits alone**. Do
this for every denotable tuple of inside arguments on
each dark input. A positive answer gives a computable
sufficient bound on simultaneous local returns. In an
extended language at most **n written order-four sites**
suffice for n requests. The proof does not need the
interval calculation for unary names.

This applies in particular if it suffices to test the
callbacks with **no functional slot missed** on the
inside. Misses at ground slots are allowed. Neither
condition concerns the quiet before choices, where
misses can be essential. We also give an exact test
for a larger class of replacements based on literal
projections and constants. It has a
[three-test obstruction](#7-a-limit-of-the-samples) even
with just one dark supply. These are sufficient methods
for the decision problem. A negative test of either
kind cannot reject a matching input.

This builds on [the two levels](rows.md), [sparsity](sparse.md),
[the inside decision](cuts.md), [replacement by queries](replacement.md)
and [the scan through an argument](focus.md). The inside-only
test here still has to preserve a bound variable under g.
Section 3 explains why the presence of ground slots does
not invalidate the test. See [the program](samples.py)
for bounded checks. No Lean or independent verification
is claimed.

## 1. Inputs and the test

Use one atom o of order one and arrow order
`max(1+domain order, range order)`. Take `S = o → o`,
`I = λx:o.x` and `g : S → o`. J has order four. Use
αβη equality, long forms and simultaneous substitutions
avoiding capture. Use [the preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested occurrences, and the [closing and
pure conventions](uniform.md#1-scope-and-the-spare).
Take a list of n requests on one body over the unknown's
leading parameters (globals) and a spare b. The before
goal is g I on supplies over b,g. The inside goal is p on
supplies over b,p. The body has no access to g or p.
Darken g to `λv.b` and p to b.

Take an order-four global y with arguments cᵢ of types

```text
Cᵢ = Bᵢ₁ → ... → Bᵢₖ → o       Bᵢⱼ = oˢ → o .
```

A slot of arity s is ground if s = 0 and functional
otherwise. A functional value is a miss D (constant b),
a projection, or a constant hit H. The inside hit is
greatest. Before, on shifting to the inside level, both
constants become misses. The [positive comparisons](rows.md#1-terms-and-levels)
test on denotable arguments and include the shift.
They respect application and substitution.

**Construction.** Fix the written order of functional
slots in each callback. Write F(c) for the following
callback of the same type. Abstract over all the slots.
Read the functional slots in order in a full tree. At a
slot f of arity s use f with the s possible continuations
as its arguments. Under arm j remember projection j.
At a leaf apply c to all the remembered literal projections
and the actual ground slots, in their original order.
For example, with f binary, v unary and w ground,

```text
F(c) = λf v w. f (v (c L I w)) (v (c R I w))
```

with L and R the two projections. A callback with only
ground slots is unchanged.

At each dark input let Y be the resulting supply for y.
Use the following test on all inside tuples c.

```text
Y c₁ ... cₖ = p    implies    Y F(c₁) ... F(cₖ) = p .          (1)
```

Here k counts arguments of y. Test by [finite tables](rows.md#2-computing-the-finite-data).
One fixed ordering per callback type at each global must
work on the entire list. Orders can be tried finitely.

**An easy sufficient condition.** For each successful
tuple require that some sufficient list of its positive
inside tests use no D at any functional slot. This condition
can be checked by taking every hit with functional slots
nonmissing and asking whether these hits suffice. On each
such assignment either a functional slot has H, in which
case the full tree hits, or all are projections and the
leaf gives exactly the original value. Thus (1) follows.
This is stronger than the [live-variable criterion](registers.md)
in its requirement on inside slots, since unary slots
also count. The two tests have different quantifiers on
before moves.

## 2. The smaller operation

For every callback i and every simultaneous choice σ
of projections at its functional slots make an argument

```text
sᵢ,σ = λw. cᵢ(σ,w) ,
```

where w lists its ground slots. The notation inserts
them at the correct positions. This argument has order
at most two, also when there are no ground slots.
Make a fixed additional symbol B. Its implementation
abstracts over **all** these arguments and uses y on
the full trees. At a leaf call the supplied sᵢ,σ on w.
Thus B has order at most three. The use of B on the
displayed arguments implements the right side of (1)
simultaneously, with no inspection of any syntax.
The implementation can copy arguments or use them
under binders. Only B and the applications forming
the sᵢ,σ are priced in the extended syntax.

In fact we may use another such implementation over
the globals and b, applied to these same arguments.
Require preservation of all inside hits by it, on the
corresponding dark global tuple. The proof of section 3
uses only this condition and the form of the arguments.

## 3. Why the inside test suffices before

Fix before arguments c on which dark Y gives g I.
Normalize each with its slots free. In every callback
make the following pruning. At each outermost occurrence
`g (λx.T)`, replace every further g application in T by
b and every ground **slot** in T by b. Retain x and
the functional heads with their pruned children. Do not
change any ground slot head above g. Write c° for the
result.

1. **Pruning retains the before hit of Y.** At a
   successful quiet test of a callback all functional
   entries are projections or misses and all ground
   entries are b. The path under g must reach x, since
   another g head or a miss would fail. Thus pruning
   preserves each quiet success. Every shift is unchanged
   since g is a miss inside. The [sparse move](sparse.md#2-the-finite-menu)
   on the original arguments therefore still suffices.
   Also c° is below c in the positive order by substitution
   of least elements at ground type.
2. **Read through g.** Substitute `λv.v p` for g in the
   successful conversion at Y on c°. This gives p.
   Y itself was dark. Hence the resulting inside tuple
   must succeed at the proposed implementation by (1)
   or its variant in section 2.
3. **Recover g I.** Before making this substitution,
   specialize each c° at literal σ, leaving its ground
   slots w free. Its first-order body normalizes to one
   of
   ```text
   wⱼ         b         g I         g (λx.b).
   ```
   Indeed the literal projections remove all functional
   heads and the pruned argument of a g has no w or
   further g. The four cases become wⱼ, b, p and b
   on reading through g. Neither the dark implementation
   nor the dark globals contain p. Thus in its successful
   inside conversion substitute g I for p. This realizes
   precisely the desired before arguments at all the
   indicated cases except that `g (λx.b)` was replaced
   by b. Restoring it only improves the term. We have
   proved a before hit on the samples of c°. Restore c
   by monotonicity.

Pruning in the first step matters. Directly reading through
`g (λx.w)` would expose w, although no ground argument
available from outside this g can supply x. Likewise
`g (λx.g I)` would give p in this experiment and fail
before. The argument uses no inference from an arbitrary
positive inside comparison of order-four terms to a
before comparison.

## 4. Counting applications and returns

It follows that the extended replacement preserves all
hits on each **dark** input, including before and the
shift. A positive inside comparison also covers inputs
that were obtained by erasing an actual inside pin.
Apply the [price construction](replacement.md#2-a-bound-even-for-copying-replacements).
Here are the assumptions in this application.

* Include the additional fixed symbols as parameters
  with their implemented values. Abstract syntax is
  priced before expanding these symbols. A replacement
  of an order-four global is built only from these
  smaller symbols, b and its formal arguments.
* Interpret ground by natural numbers. For any head
  take the default function returning one plus the
  sum of the sizes of its arguments, size being
  evaluation on defaults at the input types. For each
  order-four global add the interpretation of its
  replacement pointwise to the default. This is well
  founded since the symbol implementations are kept
  abstract. The interpretation respects βη. Replacing
  a ground application strictly lowers the price on
  every input to that site, and the default summands
  propagate the strict decrease to the whole body.
* In a least-price success, tag g or p by each written
  site in each supplied evaluation. Only one site
  contributes the surviving source per request. An
  order-four application outside these at most n
  sites can first have its supply erased on every
  request. The tagged conversions still succeed.
  Replace just this application, using the dark
  comparison at every use including under binders.
  Restoring actual supplies in the new symbols
  preserves success. This contradicts least price.

Hence at most n written order-four applications suffice.
This count is for the extended syntax, including the
additional implemented symbols of order at most three.
In particular along a path at most n callback blocks
can introduce further functional variables. Other
binders are ground. The [finite closure](replacement.md#2-a-bound-even-for-copying-replacements)
with remaining path budget and the ground-variable
support bound now decides the list. A least price
need never be computed.

On failure take zero for this list. On success expand
the operations, restore a pure inhabitant's body in
place of b if required and normalize. Let h be its ground
head depth. Compute M ≥ 1 bounding the number of tests
from one row to one child in the [original rules](tokens.md).
Then `n M^h` bounds simultaneous local returns at any
node in a successful original derivation. For an entire
cut bound the total sent across children instead.
Take maxima over the finitely many preparation choices.
As usual a negative decision needs the relevant cases
of **every** alternative covered, and unrequested pure
witnesses still need an inhabitation check.

## 5. More samples and an exact test for this form

More generally a sample per callback may fix each
functional slot to either a literal projection or a
constant returning a formal ground hole. Give each
such constant its own hole. Also give the ground
slots holes. This is a finite list of first-order
arguments, and includes the ones from section 2.
The implication from inside alone in section 3 no
longer applies to arbitrary new samples. Use both
levels as follows.

For each dark tuple of globals and each successful
argument tuple at Y make a row, separately at each
level. Every sample in this row has a first-order
value. A before value is a projection, a miss or a
constant at g I. Encode the last by a hit at p
and the miss by b, keeping projections. At an
inside test use the actual first-order values.
Seek one ground term over the dark globals, b and
these sample variables giving p in all the rows.
This is the [inside decision](cuts.md#2-a-finite-obstruction)
with first-order columns. Global queries there are
computed using the repository's [projection-target
result](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization. No decision at
J is used as a premise.

This test is exact for such terms with all access to
the actual c's through the chosen samples. At a before
row replace each first-order value by its canonical
representative using the [two-level comparison](rows.md#1-terms-and-levels).
In particular the representative of a constant hit
is an abstraction returning exactly g I, ignoring all
arguments. The implementation and dark globals have
no other source. Its answer with the coded values is b
or p. Substituting g I for p gives exactly its answer
on those canonical representatives. This proves both
implications, including when a hole is passed on by
several other samples. The inside rows are immediate.
Use the resulting term as an implemented symbol of
order at most three abstracted over the samples.
The proof of section 4 applies with this new proof
of the two comparisons.

**An implication for general replacements.** Adding
arbitrary fixed symbols of order at most three over
the original globals and b cannot improve the existing
[replacement test using binary queries](replacement.md#1-the-finite-criterion),
when the desired comparison is on the dark tuples.
Indeed for each such symbol take as rows **all** its
successful applications to first-order or ground
arguments on those tuples at the two levels. The
same coding works, treating the symbol's arguments
as the columns. Its own implementation gives a
solution on these coded rows. By the [inside theorem](cuts.md#2-a-finite-obstruction)
the solution can be chosen to be just a tree of
those argument columns and binary queries on the
dark globals. On the original tuples this preserves
every desired hit, including the shift. Replace each
extra symbol by that tree abstracted over its formal
arguments. Positive comparison suffices throughout.
This works separately for any finite proposed library,
with no advance arity bound. It does not cover
order-four symbols with unary slots.

## 6. Several callbacks and re-entry

Here is an unbounded family for (1). At each dark input
take two callbacks c,d. Let c have any number of functional
slots, at least one, and a ground slot. Let d have any
number of functional slots. Choose a tuple σ of literal
projections for c and ρ for d, of their own arities, and
one functional position i in c. These choices can all
vary across inputs at the fixed types. Supply

```text
z      = d ρ
Y c d  = c (σ[i := constant at c σ z]) z .
```

There are no constants in this supply. For arbitrary
inside c,d the result equals `c σ z`. If the i-th slot
is ever reached, the new constant already gives that
answer. Otherwise the change has no effect. Thus
knowing the test of d on ρ when z = p and the test
of c on σ,z suffices. If z was b, d is unconstrained
and restoring a possibly larger value for z can only
improve c. These tests never miss a functional slot,
so (1) holds. Several globals of this form can be used
together and arbitrarily many times.

The before comparison may be strict. For a binary
slot f in position i with σ selecting left there, let
c return `g (λx.f x b)`. Y uses an outside constant
at g I under the binder and fails. The full tree reads
that constant first and succeeds. This does not add a
spurious solution, since the improved operation is an
actual term over y,c,d. The [program](samples.py) uses
a binary and a ternary slot in c and a binary in d.
The six exposed c arguments are unary and the two d
arguments ground. The added symbol has order three.

## 7. A limit of the samples

Use a binary f and a unary v, so `C = (o → o → o) → S → o`.
Use the re-entry supply from [the earlier example](replacement.md#3-a-nonconjunctive-family-with-a-replacement).

```text
Y c = c L (λz.c R (K z))                  K a = λw.a, w fresh
c₁ f v = g (λx.f x b)
c₂ f v = f (g v) (v b)
c₃ f v = f (v b) (g I)
```

Y succeeds on all three before tests. On c₂ its unary
argument transmits the bound variable by the right
arm. On c₃ it returns g I from that arm. For the
six samples use Z for the binary constant at the
first hole z, W for the unary constant at the second
hole w. Here are their encoded values, with H the
hit and D the miss.

| | Z,W | Z,I | L,W | L,I | R,W | R,I |
|---|---|---|---|---|---|---|
| c₁ | D | D | H | H | D | D |
| c₂ | z | z | D | H | w | D |
| c₃ | z | z | w | D | H | H |

Every column misses somewhere. The sole dark input
cannot separate the rows by a global query. Thus this
is a blocked set. Removing any row makes it solvable.
No term of the form in section 5 works for this supply
on every callback. The displayed Y itself is a short
nested use of c with literal projections. The unary
operation supplied to c there can call c again with
the **newly bound** z. This is allowed in general
lower-order replacements and exceeds the literal
samples. In particular the obstruction is to the
specific test, even if an arbitrarily large postprocessing
term on the samples is allowed.

## 8. Checks

Run `python3 -B samples.py`. For each of the 285
[productive dark tables](catalogue.md) with one binary
and one unary slot the program checks the following.

* With the binary queried first, 46 pass (1), including
  26 with the sufficient nonmiss condition. All lists
  drawn from the 46 use the same construction. The
  program checks all 7,109 positive applications at the
  two levels against the typed modified term.
* With **one fixed dark input at a time**, 225 admit
  the six-sample term of section 5. This includes 120
  failing the [path test](ray.md) and 34 outside the
  [anchor test](anchor.md). The 225 need not admit the
  same postprocessing term. The printed sample trees
  are evaluated on 5,423 positive applications. Using
  only the inside rows would accept all 285.
* Another 1,656 typed applications check the six sample
  columns on all callback representatives and both
  ground inputs. The program checks the blocked
  three-row table and all single omissions, and 192
  applications in the two-callback family.

These counts concern the displayed tests and finite
tables. Neither (1) nor the six-sample method handles
all inputs. The unrestricted stopping bound at J
remains open in this draft.
