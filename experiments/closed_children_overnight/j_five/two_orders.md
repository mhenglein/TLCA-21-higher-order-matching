# Two orders that extra calls cannot separate

**Three tests. Every pair has a solution.**
One letter can be made at the second of two
positions in two opposite orders. There is
no general way to give the positions independent
letters, even if one may call the operation
and the child arbitrarily often.

This is a limit of the [local test](local_calls.md).
The proof covers all terms over the indicated
parameters. A failure to make this particular
replacement is not a negative answer to a
surrounding matching problem. In fact the
higher head we use has only unary slots.
The [unary-interface theorem](colours.md)
applies to its original matching problem,
and the [integer argument](integer_points.md)
does not require this division. Ordinary
mathematical draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).

## 1. A minimal obstruction under deletion

Use αβη, capture-free substitution, a
single atom o of order one and arrow order
`max(1+domain order, range order)`. Put

```text
S = o → o       C = S → S → o       Y = S → C → o
I = λx.x        D = λx.b            H = λx.p
K t = λx.t      (x fresh).
```

S,C,Y have orders two, three and four.
Seek a ground expression over the spare b
and parameters

```text
y : Y         a : C         w : S .
```

The corresponding abstraction has order
five. Allow arbitrary duplication and
nesting, also of the continuations.
Use the following operations.

```text
Y₁ d c = c I (λx.c (K (d x)) D)
Y₂ d c = c (λx.c D (K (d x))) I
F  d c = c d I

G f r    = g (λx.f (r x))
A₁ z f r = f (r z)
A₂ z f r = r (f z).
```

Here z is supplied by a test. It is never
an available extra parameter. Neither p nor
g is available. Use `g : S → o` before
and a ground pin p inside.

| test | y | a | w | goal |
| --- | --- | --- | --- | --- |
| B | F | G | I | `g I` |
| T | Y₂ | A₂ p | D | p |
| H₁ | Y₁ | A₁ b | H | p |

**Theorem.** No expression meets the three
tests. The same holds for unrestricted
open substitutions in the [spare convention](uniform.md#1-scope-and-the-spare).
Extra names can be closed at b, and
a long term in this context has only
the subtypes indicated above.

The three pairs are easy to check.

| omitted | witness |
| --- | --- |
| B | `a w (λx.a I I)` |
| T | `w (a I I)` |
| H₁ | `a I I` |

The first expression gives `g (λx.g I)`
before. It uses a function returning a
further answer without transmitting its
argument. The requirement to transmit
the bound variable of g is essential.
We prove minimality only under deletion
from these three tests.

## 2. The comparisons used in the proof

Consider any long ground term M over these
parameters, with arbitrary extra free unary
symbols and ground variables. Count w
among the free unary symbols. Use fresh
bound variables throughout. We use four
readings.

| reading | y | a |
| --- | --- | --- |
| before | F | G |
| inside 1 | Y₁ | A₁ z |
| inside 2 | Y₂ | A₂ z |
| simplified inside 2 | F | A₂ z |

Here z is fresh. At an inside reading
the normal form is a word of the free
unary symbols on z, b or another ground
variable. Before, we can also reach a g
head. Use words in composition order.
We can delete repeated unary symbols
after their first occurrence in any
word when only first readings matter.
A unary, at a closed assignment, is I
or a constant. The **support** of a
word is the set of symbols in it.

### Inside comparison

Inside 2 is below simplified inside 2
for preservation of hits. Indeed `Y₂ ≤ F`
inside. Take any denotable d and c over b,p.
After erasure of g the callback c is a
word on f,r ending at b or p. If f comes
first the nested invocation puts D at
that same slot and gives b. With just r
or neither slot Y₂ and F agree. Otherwise
r precedes f. At f, the nested invocation
selects `d x` immediately at r, with x
the remaining argument. This gives exactly
F since the first use of d either decides
or transmits, in which case later uses
transmit too. The comparison lifts
through all terms by [the term property](rows.md#1-terms-and-levels).

Consequently, on reducing words to first
readings, the actual result on 2 is
either the same word with the same
endpoint as the simplified result or a
prefix ending at b. To see this, at a first
different symbol set all earlier letters
to I, the actual one to H and the other
to D, or put the other endpoint to b.
A missing actual symbol at a non-b
endpoint can likewise be tested by
giving that endpoint p. Distinct ground
variables can be given opposite values
independently. These tests prove the
prefix assertion. In particular a
result ending at z must agree exactly
after first readings. This comparison
is valid with any additional free unary
letters, including the two slots of a
callback when considering its body.

### What the two calculations using F see

Normalize M with `y = F` and **a still free**.
Its outside word can end at a ground
variable, b or an application of a.
In the latter case write it as

```text
P (a (λs.N) (λt.L)).
```

Before, this gives `P (g (λx.Q x))`
for some Q exactly when N ends at s
and L at t, each after a word of free
unary symbols. Indeed a further a
head gives another g, and no other
ground head can give the required
fresh x. The first arm cannot capture
x from the second. The support of Q
is then the union of the two supports.

In this case the simplified inside
reading has the same prefix P and
ends at z, with the two arm words
in reverse order. Its total support
is that of P and Q together. If
instead the before reading ends at
an ordinary ground symbol after P,
the simplified inside reading is
that very same word and endpoint.

## 3. The common prefix

For any such M at least one of the
following holds. Use reduced outside
words here.

1. For some common prefix P of both
   inside words, one inside reading
   is already `P b`.
2. The before and both inside
   readings give `P x` for the same
   ordinary ground variable x. Here
   x does not include z.
3. The before reading has outside
   word P followed by g. Both inside
   readings start with P.

**Proof.** Use structural induction on
long ground bodies. Ground variables
and b give the first two alternatives.
A free unary head prefixes the word
in the assertion for its argument.
Taking first readings preserves a
prefix. The head a gives alternative 3
with empty P.

It remains to treat

```text
y (λx.N) (λf r.L).
```

Apply the induction hypothesis to L
with f,r still free. If one occurs in
the common prefix, let R be the part
before the earliest such slot. On
one inside reading this earliest slot
is the one making a nested invocation.
After applying Yᵢ we have `R b` there.
The recursive invocation repeats R
then uses D, so the repetition makes
no difference to the reduced prefix.
The other inside reading also starts
with R. Thus alternative 1 holds,
independently of N.

If neither occurs in the common prefix,
it survives unchanged. A failure there
remains a failure. A common variable
endpoint stays the same. A g immediately
following the prefix before stays there
under F. These are exactly the stated
alternatives. This proves the assertion.

## 4. Inclusion of supports

**Lemma.** Suppose that before, M gives

```text
P (g (λx.Q x))
```

for words P,Q. Suppose also that inside
2 ends at z. Then every free unary symbol
occurring inside 1 also occurs inside 2.
We make **no** assumption that inside 1
ends at z.

**Proof.** Induct on long bodies. A free
unary head adds the same symbol to both.
Ground variables and b cannot meet the
assumptions. If the first alternative of
section 3 holds for M, the first reading
is a prefix of the second, which suffices.

Consider `a (λs.N) (λt.L)`. Before, N
and L must end at their respective
arguments. Simplified inside 2 therefore
does too, on both bodies. So on actual
inside 2 each arm either returns its
own argument after a word or fails with
b. Both must transmit for the composition
to end at z. By section 3 on each arm,
inside 1 gives either a prefix ending in
b or the same first readings and endpoint.
All its letters occur in the union of
the two supports on 2. Both of those
words are used in the composition on 2.

Consider `y (λx.N) (λf r.L)`. Use
section 3 on L. A failure in the common
prefix there gives the prefix conclusion
for the whole term as in section 3. The
same holds if the prefix reaches either
slot. The common variable case without
such a slot cannot give g before.
Thus L has a common prefix R free of
f,r up to a g before. To apply induction
to L we verify both hypotheses with
f and r still free.

* Before, the body of that g must
  already end at its own bound variable.
  Nothing substituted for f,r can
  introduce this variable from outside
  its scope. Thus denote its word by V,
  possibly using f and r.
* If V contains f, its replacement
  `λx.N` by F must transmit before.
  N therefore ends at x after a word.
  Its simplified inside reading on 2
  also ends at x. Its actual reading on
  2 can end only at x or b by section 2.
* If V lacks f, then f is absent from
  the entire simplified word of L on
  2. Here we used that R is free of
  both slots. By section 2, f cannot
  occur in the actual word on 2 even
  if that word ends at b.
* Hence on 2 no use of f can bypass
  a failure of L by obtaining z from
  N. In detail, if r precedes f, the
  nested invocation repeats the prefix
  up to r and there gives `(λx.N) t`
  on the continuation t of f. It
  either transmits t after a word or
  fails. If f comes first it fails,
  and if f is absent we use only I.
  To end at z, L must itself end at
  z with f,r still free.

Apply induction to L. Its letters on
1 are a subset of those on 2, counting
f and r. When applying Y₁, all the old
letters still read on 1 other than
f,r are therefore present in L on
2. Those letters are retained on
application of Y₂, since it ends at
z. Its only replacements here are I
and a transmitting invocation, possibly
repeating a prefix.

The only possible additional letters
on 1 come from N. Such a use requires
**both** f and r in L on 1, with f
earlier. An initial r without an
earlier f would fail at D and never
read N. Hence both slots occur on 2
as well. There r must come first.
By section 2, f occurs in V, so N
transmits before. It must also
transmit on 2, since the invocation
at f on 2 is reached. Section 3
on N now gives just a prefix on 1,
or the same word as on 2. Every
letter from N on 1 is thus present
in the whole term on 2. This proves
the lemma.

## 5. The contradiction

Leave w free. Test B implies the
before form of section 4 since
substitution of identity just removes
the w's. On T the inside word on 2
must end at z and **cannot contain w**
since w there is D. The lemma gives
absence of w on 1 too. On H₁ the
endpoint z is b. The word with w
absent cannot use H to obtain p.
This proves the theorem.

## 6. The actual failure of the local test

Take one ordinary operation `y d c` with
one new optional site in `d = λx.w x`
and the continuation c at two unary
slots f,r. The side is just an optional
word at a ground parameter. It needs
no split. Take two old gaps with no
bits and one placement in each, one
of f and one of r. Their orders in
the child are as follows.

* Before, both are in U, in `G f r`.
* Inside 1 they occur in W in the order
  f,r. Inside 2 they occur in W in the
  order r,f.

These orders can be obtained from a
parameter a at G, `A₁ b` and `A₂ b`,
using `a (λx.j x) (λx.k x)` with free
gap sites j,k. The ordinary scan is a
calculation on the child words. It
does not require an endpoint p.
We give the failure for this entry.
We do not require that an optimal
schedule for a whole problem use it.

At empty and at the first of the
indicated two slots on either inside
track, the outer probe passes with
no emission. At the second we have

```text
Y₁ w (A₁ z) = w z
Y₂ w (A₂ z) = w z
F  w G      = g (λx.w x).
```

Thus the new w has its first ordered
reading at r on 1 and at f on 2.
A [divided output](local_calls.md#2-desired-behaviour)
must use different copies there.
There is no later retained placement
on either track. In U we allow any
of the permitted choices of copies.

Set the r copy to w of section 1,
the f copy to I and all
extra copies to I. At B the r copy
too is I. Give the old portions I
except for the last one on the
inside tracks. Give that one constant
p on 2 and constant b on 1.
These are among the tests even with
a b endpoint on both tracks. They
give precisely the z values of T
and H₁. In the divided display
all three requested observations
hit.

Every available parameter of that
local calculation can be supplied
by a term of section 1 on these
three tests, at least for preservation
of hits.

* The parameter called K in the local
  test is obtained by applying a to
  the two input unary functions with
  all selected port arguments composed
  at the indicated sides. These are
  ordinary unary slots. Before, one
  can take the order f,r in U.
  The full argument at each placement
  has arity one. There are no paid
  marks here.
* K₀ is the application of y to the
  new site argument and the callback
  just described with its chosen
  ports. The separate operator E
  is y itself. The extra copy
  parameters are either w or I.
* Even if offered the original
  global that supplied the child,
  one can use a of section 1 for it.
  Before the G supply is unchanged
  or improves its erasure. Inside,
  `Aᵢ z` dominates `Aᵢ b` for the
  indicated z. No other globals
  are needed for this example.

Substitution of these expressions
into any successful local answer
would therefore solve the three
impossible tests. A simple selector
on the ordered tracks would not
suffice either. The two orders can
be probed differently inside, but
the requirement under g must still
be met.

This argument refutes a particular
local division by first placement.
It does not rule out keeping that
one shared site, reorganizing the
surrounding calls, or using a
different criterion for whole inputs.

## 7. Checks

Run `python3 -B two_orders.py`. The
[script](two_orders.py) uses the [typed
normalizer](../check.py) and the local
two-level test harness. It checks each
deletion witness on all three tests,
the three open activations, and 186
inside comparisons with words of length
at most four. All 38,025 ordered pairs
of reduced words on four symbols with
two ground variables or b as endpoint
give exactly the prefix comparison in
section 2. Of these pairs 913 are
comparable in that direction.

For the induction at y it also checks
41,492 cases of support inclusion with
two slots and two other symbols, and
104,400 cases where one of two inside
calculations fails at a shared prefix.
These finite checks do not prove the
universal statements. Sections 2–5
are the proof.
