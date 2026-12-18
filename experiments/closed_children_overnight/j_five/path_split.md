# Splitting a call by its first wrong child

**Ordinary local lemma for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At order five with the identity child J, the
[address queries](path_query.md) suffice to split
calls where the chosen path to g can take a
different arm from the first visit. A request
that keeps the first arms can still use different
arms on a later visit, even under g.

Use `ord(o)=1` and
`ord(A → B)=max(1+ord(A),ord(B))`, long forms,
αβη equality and simultaneous capture-free
substitution. All binders are fresh, including
between copies. Let

```text
I = λv:o.v          g : (o → o) → o       J = λg.g I
Bₙ = oⁿ → o         C = Bₙ₁ → … → Bₙₘ → o .
```

Here powers give lists of arguments and all slot
arities are positive. C with at least one slot
and g have order three, J and `C → o` have order
four. Follow the [setup at a cut](path_query.md#1-terms-at-a-cut).
No g or p may be written in an answer.

## 1. The paths and labels

At an application write y for the head, M for
its one continuing callback of type C. The head
can incorporate fixed auxiliary arguments. On
each active row use its **dark** value Y over b.
On inside rows Y can also use p from the older
arguments. For this lemma assume the written
application succeeds on the given rows with
these choices. Let c be M specialized on each
row. It has the formal slots free in its body.
In particular assume

```text
Y c = g I         before
Y c = p           inside .
```

Write c⁻ for the before callback with g erased
to `λw.b`. Inside c itself uses just b,p.
On each active row take a quiet input δ of
projections and misses from a met
[sparse move](sparse.md#2-the-finite-menu),
trimmed to its path to g and then to the bound
x. Reduce repeats on a path using the first
projection, including under g. Write ρ for
the part up to g, excluding the g. It consists
of slot positions and chosen directions.

Mark **positions**, including leaves, with
distinct unary tags in the erased callback c⁻.
Applying Y gives a word of visits ending at
the b that replaced the surviving g. More
precisely the tag of this leaf is last. Tagging
the original callback just up to g, with each
g as a whole, gives this same outer word
and possibly also visits to slots of c⁻ in
the word under g. This is
[the visited-position argument](first_exit.md#3-tests-at-visited-slots).
The path to that leaf is ρ by
[uniqueness](retry.md#2-the-projection-is-intrinsic-to-the-call).
Every edge on ρ was taken at least once
before g. At its parent position let h be
the **first** child visited there.

Give an active row the label main when
every direction j on ρ agrees with h there.
Otherwise take the first position on ρ
with `j ≠ h` in **path order**. Give the row
the label (s,j), using that slot s and
the chosen direction j. This definition
does not classify a row by the first
departure in the whole evaluation. There can
be earlier departures at positions with j=h.

**Claim.** If all the address queries succeed
there is a fixed operation with one callback
hole per label, plus auxiliary holes. It
succeeds with g retained **only** in each
row's labelled callback. If two different
labels occur we can therefore reduce the
number of active requests in every child.

## 2. Two calls

Use a main callback N, a callback Dₛᵢ per
nonmain label and an auxiliary callback A.
Initially give them all M. The letters Dₛᵢ
are names for holes, distinct from the
constant miss D. Use a solution Qₛ to the
address query at each branching slot s.
For full blocks F,f write

```text
y (λF. y (λf. N X))

Xₛ(z₁,…,zₙ) = Fₛ (fₛ v₁₁ … v₁ₙ) … (fₛ vₙ₁ … vₙₙ)
vᵢᵢ          = zᵢ
vᵢₗ          = Qₛ(F,w_out,w₁,…,wₙ)             l ≠ i
w_out        = A F
wⱼ           = A F                             j ≠ i
wᵢ           = Pₛ(F,A,a₁,…,aₙ)
aᵢ           = A f
aⱼ           = Dₛᵢ F                           j ≠ i .
```

At arity one this just gives `Fₛ (fₛ z)`.
In particular this is a **full** comparison.
Neither vector has been restricted to one
arm per input, and an outer constant answers
first. At a disagreement the fresh choice l
need not be inspected further.

Here Pₛ uses the same y in the
[single-position test](first_child.md#marking-one-position-with-the-callback-still-free).
To recall its expression, apply y to `λu.A a′`.
At s give `a′ₛ` constant at `uₛ a₁ … aₙ`.
At any other slot r, of arity k, take

```text
a′ᵣ(z₁,…,zₖ) = Fᵣ (uᵣ B₁₁ … B₁ₖ) … (uᵣ Bₖ₁ … Bₖₖ)
Bᵢᵢ           = zᵢ
Bᵢₗ           = A u                             l ≠ i .
```

When F projects along an address to s in A,
the test marks the children of **that**
position. On an earlier disagreement with
u, `A u` restores the whole original result
on u. At an earlier constant of u, the
constant answers. Otherwise it reaches
s and marks its children. This comparison
is on the reduced tree and on all projections
and constants of u. Thus when the child h
is visited first the test yields `aₕ`.
If no child there is visited it gives the
original result. This last option matters
on successful inside calls. One can test
the formula with ground names for the a's
by setting them to b and p.

So on a dark active assignment, suppose the
common address before a disagreement is on ρ
with required direction j and first child h.
For outer i the rule is

| Condition | Reply |
|---|---|
| i differs from j | `A F` |
| i = j = h | `A f` |
| i = j, i differs from h | `Dₛᵢ F` |

At an address **off** ρ the reply is `A F`.
These are consequences of the terms above.
They hold on the indicated quiet prefixes.
On extending F inside the same positive reply
still suffices. The query or probe may itself
return p. In the last line the before use
at F = δ has only quiet data, so gets
the specified reply exactly.

Every hole is of order at most three, including
Qₛ after abstracting F and its ground holes.
The operation once the globals are supplied
has order at most four on its holes. There
are only finitely many such expressions for
fixed slot types and fixed forms for y. This
does not assume any bound on the witnessing
terms for Qₛ.

## 3. Lists used in the proof

A stop at a slot position sets projections down
to that position, H there and D elsewhere.
An endpoint projects just to a leaf with D
elsewhere. A stop **at** a slot is different
from a stop **through** it.

* On a successful inside call use the actual
  stops at visited slots of c and the endpoint
  at a visited p leaf if it supplies p. When
  the head itself supplies p there need not be
  such a leaf.
* Before use δ and the shifted stops at
  slots of c⁻ visited anywhere in the result,
  **including under g**. Every such stop
  is positive inside on c⁻.
* On active data consider the word of visits
  on the erasure through the first visit to
  a specified position. Use the earlier stops
  and one endpoint projecting to that position,
  with D even there. Call this a cut list.

The first two are the
[sufficient visited tests](first_exit.md#3-tests-at-visited-slots).
To recall the proof, cutting unvisited positions
to b preserves the result by substitution on tags.
The slot stops and any visited p endpoint generate
all inside positives of the cut callback.
Before, use the sparse move on the cut callback
and trim its quiet test. The two endpoints
are unchanged. For a cut list set the tag at
the specified visit's position constantly p.
It gives a successful inside call. Earlier
stops and the new endpoint suffice for that
call by the first rule. These stops are actual
shifted positives of c⁻. The **new endpoint
need not be positive on c⁻**.

In comparing two actual positive tests on the
same inside tree, we follow their addresses
until a stop, a p leaf or a first disagreement.
A stop in either vector wins. In particular,
when F first projects and f stops, f answers
at the indicated argument of F. An F stop
wins even against a miss. At a disagreement
F has projected to that position, so fulfills
the address premise of section 2. An endpoint
of a cut list is considered separately below
before it could introduce a miss.

## 4. Inside and on shifts

**An existing inside row.** Put the actual
inside c in every callback hole. Take the
actual inside lists for both F and f. Each
pair suffices. At a first disagreement all of
`A F`, `A f` and `Dₛᵢ F` give p. Qₛ gives a
hole or p. If needed the probe also gives one
of the offered replies or p, since it marks
one position of a successful inside call.
Hence the inner call succeeds on each F
and the outer list gives the result. This
argument permits p in Y.

**An active row, with an outer shift.**
On the original active request retain g in
the labelled hole only. Shifting erases it
too. For F take any original shifted stop.
For f take the cut list at the **end of ρ**,
where g was erased. Up to this endpoint each
fresh stop is an actual positive of c⁻.

At any disagreement between two such actual
stops all three replies in section 2 are
positive again. On ρ a probe, if used, knows
its first child. Off ρ the query supplies
`A F` already. This avoids relying on a probe
of a child visited only after the surviving g.

Against the new fresh endpoint either the
outer stop is on ρ and answers, or F first
departs at a position on ρ. No outer stop
can extend past the erased g on ρ. At the
first departure the fresh input takes j and
the outer one i differs from j. The query
therefore gives `A F`, which hits. This
comparison requires no positive answer on the
fresh endpoint itself. It includes the case
where the outer stop was visited only under
g in the original result and went farther
along an earlier arm than **any** visit before
g. Thus the inner call meets its tests on
every outer shift.

## 5. At the quiet outer vector

Take F = δ. In particular Qₛ on an address
of ρ gives its exact required hole. For a
probe there use the erased c⁻ and the dark Y.

**Label main.** Keep c in N and use c⁻ for
the other callbacks. Take the original before
list for f. Two quiet copies at δ give exactly
the required projections in X, including those
used only under g. There is no disagreement.
For a fresh shifted stop, a stop on ρ wins.
At a departure the outer i equals both j
and h, so the reply is the actual positive
`A f`. Thus the inner call succeeds.

**Label (s,j).** Keep c only in Dₛⱼ. Up to
its occurrence in the comparison the main
tree is c⁻. The active occurrence of Dₛⱼ
is always applied to the whole F, hence
always to δ. Its value is `g I`. Use p
temporarily for this closed answer on
the current data. Nothing else in this
inner calculation needs g.

Take for f the cut list at the **first
visit to the h-child** of the labelled
position, where `h ≠ j`. The endpoint
has the projections of ρ up to that
position, then h. Every earlier stop
reaching a child there would contradict
first visit, so none goes through this
position to another child. Earlier stops
that disagree with F on a preceding
part of ρ are actual positives. There
`i = j′ = h′` for the preceding position,
so the fresh reply `A f` works. A stop
on the common prefix itself wins.

On the new endpoint, the first disagreement
is at the labelled slot. The outer choice
is j. Qₛ selects this j, the probe takes h,
and `Dₛⱼ F` gives the temporary p.
This is why we cut at the first child
rather than continuing through all visits
to the labelled position. The inner call
therefore gives p. Substitute `g I` for p
to obtain the required inner hit. No new
answer is substituted for a variable bound
inside g.

Together with section 4 this meets the
original sufficient outer list in each
case. In the second case erasing g in the
nonlabelled callbacks is essential to
the comparison. Restoration is allowed
by the positive order.

### Which requirements go to smaller problems?

In `Y (λF.Y (λf.N X))` include all auxiliaries
of Y as separate holes if it is an edited
head. In the comparisons just made they
have their original dark or inside values.
The argument shows success with only one
designated source hole on each active row.
The other holes are required only inside,
by the [erased comparison](sparse.md#1-inside-observations-of-an-erased-argument).
Thus one may apply the sparse rule to the
whole operator at once, giving a quiet
test to just the designated hole. Indeed
a before success with only that hole
unerased cannot use any other source.

For clarity, the initial holes are all
the corresponding written terms, including
Qₛ. Replace a designated child by any
solution of that quiet test and all the
required inside tests, and all the other
children by solutions of the indicated
inside tests. Sufficiency and restoration
give the same successes. On an existing
inside row one can always take all positives
of the actual holes. We need no bound on
the expression originally witnessing an
inside-only test. The bounded descriptions
are used later in [the second pass](two_pass.md).

When the labels differ, each hole has strictly
fewer before rows. Procedures reusing the
same hole under different fresh binders must
keep its written answer common across all
those tests. The label argument makes no
single-occurrence assumption.

## 6. Why both answers are useful

Take one binary slot f and two unaries r,t.
Write L,R for the two projections, `K z = λu.z`,
D for `K b` and `g r` for its long form.
Use these two local calculations.

```text
E c = c L (K (c R (λz.c L I (K z)) D)) D
a f r t = f (r (t b)) (g r)

T c = c L (λz.c R D (K z)) D
d f r t = f (g r) (t b) .
```

Both before calls succeed. In E the first
arm is L and the required one is R. The
third invocation uses L again, returning
the bound variable through t. In T the
first and required arms are both L. The
return under g uses R. On an outer L
against a fresh R at f the first call can
need the **outer** value after shifting,
the second the **fresh** value with quiet F.
A selector from an old projection R on
the first and L on the second works at
f. Erasing main in E and every side in T
still gives the required results as above.
The selector need not work in isolation
before earlier raw blocks have been kept.

The [typed controls](path_split.py) exercise
these two choices, tests off ρ and the
use of opposite arms first under g.
This lemma is part of an ordinary proof,
not a decision claim about arbitrary targets.
