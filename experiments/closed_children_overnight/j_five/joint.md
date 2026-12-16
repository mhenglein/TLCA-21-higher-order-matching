# When a higher call must precede the source

**Ordinary results for review at J, order five.** One before
request and **one** inside row always admit a solution with
the source first, if solvable. With **two** inside rows this
can fail, even with one callback taking just two unary inputs.
With three inside rows an intervening call can be essential
even though **none of the supplies of its head contains any
pin or g**. All three statements allow arbitrary first-order
queries in the sense below.

The first result concerns a stronger normal form than the
[decision for two requests](two.md). The examples concern
the number of ordinary higher heads before the source. They
do not rule out a larger computable bound. The second example
is relevant to [the two-probe limit](probes.md#why-the-test-on-two-remaining-slots-is-real).
It excludes arbitrary first-order implementations, going
beyond failure of a particular formula. Compare the
[earlier seven-row lower bound](sharp.md) for the original
moves. We give no minimum peak row count here.

## 1. Exact question

Use [the usual two levels](rows.md#1-terms-and-levels) over
one atom o of order 1. Arrow order is the maximum of one
plus domain order and range order. Work modulo αβη in long
form with simultaneous capture-free substitution. Write

```text
S = o → o                  C = S → S → o
I = λx.x                   K a = λx.a
Z = K b                    H = K p
g : S → o                  J = λg.g I .
```

The before request wants `g I` in b,g. Its dark shift d
erases g to `λv.b`. Inside rows ask for p over b,p. Here
b is a spare and p a fresh ground pin. The solution cannot
write g or p. Allow b. One may add a ground parameter h
given b before and p on the starting inside rows. A common
inside answer implements h, with any before value at least
the miss. The lower bounds hold even with h available.

Use the [written site convention](transmission.md#3-preparing-one-before-path).
In a successful answer one written global application provides
the surviving g. At that source take its actual before
supply, using d at all other sites before. Inside use actual
supplies everywhere. The same hits survive by tagging. A
successful marked term is sufficient by restoration.

By **source first** we mean that the before path may first use
an arbitrary sequence of first-order operations, then applies
the source. Each first-order operation is given by any ground
expression in the parameters, b and some ground holes. Its
definition may use all the globals at arbitrary depth. At d
it must return the chosen hole. Other branches can use arbitrary
terms, and the arguments at the source are unrestricted. The
implementations use simultaneous substitution for their holes.
This is a condition on a representation **before** expanding
the first-order operations. In particular the negative results
include the case of a literal source at the root.

At a first-order operation, after fixing a row with the holes
free, the result is a hole or a constant. If no inside row
can discharge or take another branch, we may skip that
operation. This works also for nested implementations. We
only count starting requests on one prepared list, before
packing into a single pure equation by the
[J product](../../../research/fixed_target/child.md#many-tests-one-equation).
Inside rows there are under `g (λp. ...)`. All examples have
closed pure solutions. For an unrestricted alternative with
extra names and atoms first collapse them to spares and the
input atom by [the closing argument](rows.md#1-terms-and-levels).
It preserves the conversions and does not add an ordinary
head on the path being counted.

## 2. Exact probes for a prefix of a word

Consider the whole part from a clear cut to any later clear
cut, possibly crossing many higher calls. Use the
[clear-cut factorization](transmission.md#3-preparing-one-before-path).
With all k new unary variables abstracted at the exit, write
the context as E with a hole C′ of type `Sᵏ → o`. We may
choose the exit just before the selected source. Then the
rest is the source application with arbitrary arguments.
Any initial local variables and h are available at entry.

For every word ρ on the k indices form the unary expression

```text
P_ρ(z) = E[C′ := λv₁ ... vₖ.ρ(v) z].
```

Read words outside first. All these probes are identity
before at the common entry assignments. Indeed at d the
part transmits every c for which `c I ... I` gives `g I`.
Compose this property from the successive [single parts](transmission.md#4-each-intervening-context-has-form-1-on-d).
Take z to be `g I` and then use the dark normal form with
z free. It must be z. The same argument applies with
several before requests having a
[common erasure](probes.md#1-erasure-and-common-before-tests).

Now fix one inside input and the older assignments. Regard
each P as a unary value on this row. Under prefix extension,
a constant answer stays the same. For a hit use that
`ρ(v) b` is below every extension at either endpoint b,p.
For a miss use that `ρ(v) p` is above every extension.
The only other unary value is I. This proves the assertion
by monotonicity and gives

```text
P_ρ ∘ P_ρσ = P_ρσ .
```

In particular, fix any supplied c. Its long form is
`λv.σ(v) a` with a = b or p. The actual answer is exactly
`P_σ(a)`. Repeated letters can be removed after the first
since the inputs are identities and constants. Put a probe
for the successively longer prefixes on the letters of this
word, starting with the empty probe outside. The composition
again gives the exact answer. This calculation is per row.
It is not valid to prescribe a different implementation of
one variable on two rows without a reconstruction proof.

**One inside row.** Apply the calculation to the one supplied
word σ of the remaining source term on this row. Remove all
the intervening parts. Use P for the empty prefix outside
the source application. Substitute for each new unary
variable the P of the prefix ending at its first occurrence
in the reduced word, or I when absent. Make the substitution
in the **written** source application. It remains a source
application with first-order implementations. Before, every
replacement acts as identity. Inside, substitution in the
conversion giving σ justifies the calculation, even if a
written use was copied. It also works for the empty word.
With no inside row use identities alone. This proves the
positive assertion without a condition on k or on any global.

More generally on several rows one can use this exact rule
when each shared letter has the same reduced prefix ending
there on every row reading it. The next two examples show
why an argument using arbitrary substitutions still has to
address different orders. This prefix calculation concerns
one fixed part with all its older assignments fixed on each
row. It does not assert that different histories of the same
input can choose different syntax.

## 3. A relation excluding every first-order split

Use the relation on triples of **inside** ground results
that excludes only (p,p,p). At arrows require related
outputs on every related triple of denotable arguments.
The same expression under related supplies has related
results, by induction on typed terms. Abstraction uses
capture-free substitution for the extra inputs. There is
no assumption on the number of uses of an argument. In
particular these triples of unaries are related.

* `(I,I,I)` preserves the ground triple.
* If any component is Z, that component always misses.

This is an instance of the standard logical relation
method. Only the inside observations are needed. The
[positive order](rows.md#1-terms-and-levels) permits us to
improve one input when proving that a particular application
must hit.

Take the three assignments in order d,t,s, with d dark.
Suppose all parameter triples satisfy the relation. At a
first-order query passing on this whole group, assume d
selects the first hole, renumbering if necessary. Then t
and s must select **that very hole**. Indeed, give the
first hole values (p,b,p) and all other holes (b,p,p).
A hit at t independently of the first hole would give
(p,p,p), impossible. The required s result still hits
since all its holes get p. A constant b on either row
would already fail. Interchange t and s for the other
claim. The ground spare and h preserve the relation.

Consequently such a triple forces any successful
source-first computation on these rows to reach the
source together. Also, if U is any supplied unary
expression giving I at d and transmitting p at s, it
cannot be H at t. Use (p,b,p) as its input triple.
This applies to **arbitrary** terms in the context.

## 4. Three starting requests

Put `Y = C → o` of order four and `X : Y → C → o` of
order five. Name its parameters y and e. Take one before
request q and two inside requests t,s, as follows.

| Row | y applied to c | e applied to u,v |
|---|---|---|
| q | `c I I` | `g (λx.u (v x))` |
| t | `c H Z` | `u (v b)` |
| s | `c (λx.c Z (K x)) I` | `v (u p)` |

A solution is `λy e.y e`. On s the restart with Z and
`K x` returns x. On t the first argument provides p.
The before result is `g I`.

**The triple d,t,s is related.** The e entry at d is
constantly b, so the e triple is related. Suppose the
y applications hit on related callbacks. Give the callbacks
the following two related triples of arguments.

```text
first    (H,H,Z)
second   (H,Z,H)
```

On d these improve both arguments, and on t they are
unchanged. On s the long word for c on its two inputs
is empty or starts with the second input. Indeed if it
started with the first, `λx.c Z (K x)` would be Z and
the original application would fail. The empty word needs
a p endpoint. Thus `c Z H` hits in either possible case.
This contradicts relatedness of the callbacks.

**No unary implementation giving I at d can be H at s.**
Use the upper input with y from d, e from s and h=p.
It dominates s inside. For y, if `c I I` fails, c ends
in b. Then c contains no p, and the entire s application
also contains no p after normalization of c. It cannot
hit. This proves the comparison on arbitrary denotable c.
After erasing p from the upper input we get an input
dominating d, since the dark e on d is least. Therefore
a unary implementation giving I at d gives I at the
erased upper input. It must give I at the actual upper
input too. A constant there would erase to a constant.
By monotonicity it cannot give H at s.

By section 3 no first-order split is possible. Only e
can be the source. Write its two arguments as U,V.
At q each must be identity to return the fresh x beneath
g. In the marked evaluation both arguments use dark
supplies. On s both must be I, since neither can be H
and `V (U p)` must hit. Now section 3 prevents either
one from being H on t. But `U (V b)` must hit there,
a contradiction.

Thus **two inside rows are necessary and sufficient for a
failure of the source-first form** with one before row.
The obstruction already uses one callback with two unary
slots. It is consistent with the
[bounded decision](probes.md), which retains marked calls.

## 5. Four requests with a dark higher head

Keep C, change Y to `S → C → o` and take
`X : Y → C → S → o`, still of order five. Write the
parameters as y,e,w. Use a fresh name f for y's first
argument. There are three inside rows.

| Row | y applied to f,c | e applied to u,v | w |
|---|---|---|---|
| q | `c I f` | `g (λx.u (v x))` | I |
| t | `c (λx.c I (K (f b))) Z` | `u (v b)` | H |
| s | `c I Z` | `u p` | Z |
| r | `c Z I` | `v p` | Z |

All supplies for y are over b alone. Now `λy e w.y w e`
works. On t the first slot restarts e with I and `K (w b)`,
giving p. The two other inside requests test separate slots.
At the before input the older w matters through the **second**
slot. If the first argument f is Z, the same callback e
would fail before.

Both **d,t,s** and **d,t,r** satisfy the relation.
Again e has a constant miss on d. Each triple for w
includes Z. To check y assume for a contradiction that
all three applications hit on related arguments. In the
following table give the callbacks the indicated triples.

| Group | First slot | Second slot |
|---|---|---|
| d,t,s | `(I,I,I)` | `(H,H,Z)` |
| d,t,r | `(H,H,Z)` | `(H,Z,H)` |

On d the inputs only improve. On s they are unchanged,
and on r the second one improves. For the second group,
on t the first input improves and the second is unchanged.
For the first group we need `c I H` on t. If c uses its
second input anywhere, this gives p. Otherwise c is
`λu v.uⁿ a` and the restart `c I (K (f b))` gives a.
The t application then gives a for all n, so a must be p.
This proves the required contradiction in both groups.

By section 3 a first-order path with arbitrary queries
must bring **all four** requests to e together. Write the
arguments there as U,V. Both are I on d. On s, U must
transmit p, so U cannot be H on t by the first group.
On r, V must transmit p, so V cannot be H on t by the
second. The required `U (V b)` is impossible.

This proves the stronger obstruction. The intervening y
has no g or p even on the original inputs. The original
t pin comes through w. Deleting all higher heads other
than the source simply because their own supplies are
dark would therefore be invalid. The example has a
one-call prefix. It does not force a long sequence.

## 6. Checks and limits

Run with Python 3.9.6 from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/joint.py
```

[The script](joint.py) checks the prefix identity for 27
monotone predicates on the ten two-slot callbacks, 270
comparisons. It computes the lifted relation, with 20 unary
triples and 359 callback triples. It tests all three y
claims against these relations, including all related
assignments to f. It checks 29 typed rows by normalization
and in a separate evaluator, and eight packed equations
by normalization. These include missing-row controls. For
example `e w I` fails just the left test s of section 5,
and `e I w` fails just the right test r.

These finite calculations check ingredients. The proofs
over all contexts and substitutions are ordinary arguments
for review. There is no Lean claim. The
[incidence family](incidence.md) scales section 4 and
counts the simultaneous local returns in the original rules.
