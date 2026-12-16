# A slot whose required projections cannot be read by a ground query

**Limit of the [selector test](colours.md#selector-and-guard).**
Three before requests can force the continuing tests of a
particular successful application to prescribe left, right
and miss at a single fresh slot. The two projections cannot
both be supplied by **any** ground query over the globals.
The first two requests alone already force the conflict.
There is a short solution. This is a counterexample to
automatic availability of the proposed selector, with no
negative implication for a general return bound.

## 1. Term and inputs

Use αβη conversion, simultaneous substitution avoiding
capture and the one atom o of order one. The order of an
arrow is `max(1+domain order, range order)`. Set

```text
B = o → o → o          S = o → o
C = B → S → o          Y = C → o
M = λy:Y. λe:C. y e .
```

The orders of B,S,C,Y,M are 2,2,3,4,5 respectively.
Use η-long forms, `I = λx.x`, `L = λx y.x`, `R = λx y.y`,
`K t = λx.t` for a fresh x, `Z = K b` and `D = K Z`.
The spare b has type o and `g : S → o`. The three
before tests all want `g I`, with the following globals.

```text
       y c                       e f h
1      c L Z                     g (λx.f x b)
2      c D (K (c R I))           h (g (λx.f b x))
3      c D I                     g I
```

The first and third computations are immediate.
The second uses the outer h to call the **same**
callback on R and I. There it gives `g I`. This
calculation uses one written application of y.
Packing the three requests by [the J product](../../../research/fixed_target/child.md#many-tests-one-equation)
has target `J = λg.g I`, of order four.

## 2. The moves are forced at f

Use [sufficient sparse moves](sparse.md#2-the-finite-menu)
at y met by the actual callback e on each request.
They may use all the positive shifted tests of e.
Even with all of them, a before test on c is required.
The erased e passes all these shifted tests and y
has no g of its own.

* At 1 a before test on e with projections and
  misses must have f = L. No other allowed f
  returns the fresh x.
* At 2 h must be I and f must be R.
* At 3 every shifted test fails. A before test
  with either projection at f would be passed
  by `λf h.f (g I) (g I)`. The actual y of
  row 3 on this alternative gives b. Thus no
  sufficient test can prescribe a projection.

The respective choices `(L,Z)`, `(R,I)` and `(D,I)`
work with the shifted tests. At 2 the tested inner
callback gives `g I`. The shifted test at `(D,K p)`
transfers to the outer call with its constant `g I`
by substituting `g I` for p after erasure and
restoring the globals. At 3 the stronger test
`(D,Z)` also suffices. Hence this is a forced
disagreement with a miss, not an incompatible
choice made among several sufficient moves.

## 3. No ground selector on the first two inputs

Erase g. The respective e values now return b and
`h b`. In the full set interpretation with ground
set `{0,1,2}` give b value 0 and give two fresh
holes values 1 and 2 on **both** inputs. Relate
ground results if either is 0 or the two agree.
At arrows relate functions taking every pair of
related arguments to related results. Every term
on related assignments gives related results,
by induction on variables, application and
abstraction.

The two e's are related since the first always
returns 0. For related c,c′ compare

```text
c L Z           c′ D (K (c′ R I)).
```

L and D are related. Z and the indicated constant
are related whatever `c′ R I` is. Therefore
the y values are related too. The holes, spare
and any number of older unary variables given
identity or miss on each side are related.
Consequently no expression in this setting can
return the first hole on input 1 and the second
on input 2. That would relate 1 to 2. In
particular an extra unary guard cannot turn
the required global selector into an available
one. Restoring g does not provide a missing
projection on a dark test.

This argument targets the rule for reducing the
continuing slot. It allows arbitrary terms as
queries, including uses of both globals at any
depth. It does **not** exclude carrying f itself
as a branching parameter or changing the
surrounding calculation. In fact [saving one such
selector](cache.md#5-a-repeated-example) permits a
family of repeated uses here.

## 4. Checks

Run [silent.py](silent.py) with `python3 -B`.
The three rows and their packed equation normalize
as claimed. With the [45 callback values](rows.py)
the program checks 207 table evaluations by two
evaluators. It tries every allowable before test
with all positive shifted tests. The only sufficient
pairs are exactly those in section 2. The second
callback has four positive shifted tests and the
others have none. The script also checks the
ground and first-order relation on projections
and constants, obtaining 7, 10 and 13 related
pairs at arities zero through two. The proof
for arbitrary high queries is the logical
relation argument above. No Lean check is
claimed.
