# Saving a unary argument before the other call

**Draft bound at J for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
One unary can be needed before the branching slot f,
after f, and first under g without f, on three different
requests. There is no solution to the joint auxiliary
test in [section 1](#1-three-unary-requirements). Yet
there is a computable bound on simultaneous local returns
for the whole family of supplies in section 2, with any
number of requests in any combination.

The change is to let one saved unary answer **before**
consulting its fresh copy. Another saved unary can answer
when the two choices at f differ. It has no other job,
so its fresh copy can always be used unchanged in the
body. This allows arbitrarily many slots, including
one of arbitrary branching arity. The proof is ordinary
mathematics for review. The [checks](asymmetric.py) are
bounded. There is no general bound or Lean claim here.

## 1. Three unary requirements

Use one atom o of order one and arrow order the maximum
of one plus domain order and range order. Work up to
αβη with long normal forms and simultaneous substitution
avoiding capture. Write

```text
S = o → o        P = o → o → o        C = P → S → S → o
I = λx.x         K z = λx.z            x fresh for z
g : S → o        J = λg.g I            y : C → o .
```

The orders of S,P are two, C,g three, J,y four.
Abstracting over y gives order five. Before, b is the
ground spare and `g I` the required answer. Inside p
is the required pin. Darkening erases g to `λv.b`.
Write L,R for the binary projections, D for a constant
at b and H for a constant at p inside, using the
arity indicated by the position. Write `c⁻` for the
erasure of c. Consider these assignments of y and c.

```text
A    Y c = c L (K (c R D (λx.c L I (K x)))) D
     c f r t = f (r (t b)) (g t)

B    Y c = c D (K (c L I D)) D
     c f r t = r (g (λx.f x b))

C₀   Y c = c D I D
     c f r t = g r

D₀   Y c = c R D D
     c f r t = g (λx.f b x).
```

All four calls give `g I`. At A the first r takes
the computation to the R arm, where the t supplied
to g sends x through the L arm with r set to I.
At B there is a return through r before g, followed
by a first read of f under g. D₀ requires the other
projection under g. At C₀ even r is first needed
under g. The [unary prefix test](prefix_unaries.md#1-conventions-and-the-word-tests)
fails. On B inserting r before f can make the
probe succeed from a miss, forcing r into the
retained set. C₀ forbids that choice.

There is a stronger obstruction to keeping those same
tests. Write α for the saved vector of slots and β for
a fresh vector. Consider improving on the auxiliary
`Bᵣ z` of the [prefix formula](prefix_unaries.md#3-the-term).
It receives the extra ground argument z just under
the fresh r. Require it to hit in all three rows below.

| Row | α | β | z | Reason |
|---|---|---|---|---|
| A | L,D,D | L,I,H | p | transmit a fresh t hit past the missing saved r |
| B | D,H,D | D,I,D | b | use the saved r hit |
| C₀ | D,I,D | D,I,D | p | transmit the variable bound under g |

At C₀ transmission on this dark test is checked by
supplying p for the variable. Allow **all** terms on
the globals Y,`c⁻`, b, both vectors of slots and z,
of any intermediate types. There is no such term.

**Proof.** Interpret the ground type by the two answers
b,p. Relate all triples except (p,p,p). At arrows use
the pointwise logical relation, requiring related
arguments to yield related results. Variables,
application and abstraction preserve it by induction.
The columns for α,β,z are related, as is the triple
of callbacks `c⁻` since the third constantly misses.
Consider the triple of Y's. Give it related callbacks
a,d,e and suppose `e D I D = p`. Then

```text
u = a R D (λx.a L I (K x))
v = d L I D
```

cannot both hit. The three columns of arguments at
these two calls and `e D I D` are related. Each has
a constant miss somewhere. Now the column
`(K u,K v,I)` is related. The other two outer columns
`(L,D,D)` and `(D,D,D)` are related too. Thus the three
outer results cannot all hit. This proves the claim.
Every pair of rows is possible separately. Use z
on A,C₀, the saved r on z on B,C₀, and
`c⁻ (K (K z)) (K (saved_r z)) I` on A,B.

This obstructs just the listed joint requirements.
In particular it says nothing negative about solutions
of the four requests. We next change the saved tests.

## 2. Family and conventions

Allow one branching slot `f : oⁿ → o` with n ≥ 2,
a nonempty list of unary slots `r = (r₁,…,rₘ)`
and one more unary t. Powers denote lists of arguments.
Extend C accordingly. At a given y this partition
of the slots is fixed. Write i,j for any two different
projections at f. Let eₐ(u) be the list constantly D
except for u at index a of r. Write 0 and 1 for
the r lists of D's and I's. Allow **each** dark supply
Y of y to be any of the following, independently of
every other supply.

```text
A    Y c = c i (eₐ(K (c j 0 (λx.c i 1 (K x))))) D

B    Y c = c D (eₐ(K (c v))) D      where v is quiet and vᵣₐ = I

V    Y c = c v                      where v is quiet.
```

A quiet vector has projections or D at every slot.
The index a, directions i,j and v may all vary.
C₀,D₀ in section 1 are V examples. A constant miss
supply is harmless, since it cannot have a continuing
success. These hypotheses can be tested on normal
forms. Equality of the two [denotable tables](rows.md#2-computing-the-finite-data)
at both levels would also suffice. All comparisons
below use only the tables, including the open probes
whose selected projection is determined by pin tests.

Use the [preparation](rows.md#3-removing-nesting-from-the-input)
for repeated or nested occurrences with the [spare
and closing conventions](uniform.md#1-scope-and-the-spare).
For each fixed independent list seek a common ground
body on its leading parameters, called globals, and b.
It cannot name g or p. Turn initial inside tests into
before tests by substituting `g I` for p. The original
ground result could only be p or b. Let q be the number
of resulting before requests. Each before supply uses
b,g, and shifting uses the dark global tuple over b.
The hypothesis on Y is after this preparation. Permit
any number of such globals. Other globals may take
several callbacks but bind only unary or ground slots.

Use [positive tests](rows.md#1-terms-and-levels) and
[sparse moves](sparse.md). At a successful application
on a before request, a surviving g from the head allows
that request to stop, leaving only shifted tests.
Otherwise use the dark head Y, restoring the real supply
by monotonicity. On this request let c be the written
callback specialized at the older assignments with the
slots left free. An inside request likewise has a
specialized c over b,p. A sufficient menu means that
**every** denotable callback passing the indicated tests
makes Y succeed. It can be used even if a different
callback suggested it.

## 3. Menus with one quiet test

At A abbreviate the following tests.

```text
l = (i,0,D)      u = (i,1,D)       w = (j,0,D)       z = (j,0,I)
F = (H,0,D)      E = (i,eₐ(H),D)   T = (j,0,H)       N = (i,1,H).
```

The following before menus are sufficient. Every
successful before c meets one. In the second column
require `g I` at the listed vector. The third column
requires p on the erasure.

| Menu | Quiet | Shifted |
|---|---|---|
| Short | l | none |
| Left | u | F, E, T |
| Right | w | F, E |
| Return | z | F, E, N |

To check this directly put `s = λx.c i 1 (K x)`,
`a′ = c j 0 s`. The outer call uses `K a′` at rₐ.
A constant at a before hit and a constant at a miss
both shift to D. Changing a slot from constant miss
to constant hit at `g I` can change a before miss
to success only by reaching it before g. A read under
g alone cannot give x from a constant. Thus in this
case the shifted test with H at that slot hits. The
converse holds too if the shifted test hits. Its p
had to come from that H since all other entries are
dark. Substituting `g I` for p gives the before result
with g erased elsewhere. Restoring g preserves it.

Short is sufficient by monotonicity. For the other
three E allows the outer call to succeed as soon as
a′ hits. On Left the quiet test makes s constantly
`g I` and T then suffices. On Right the quiet test
already gives the hit for any s. On Return, N forces
s to be I. In its open body the only possibilities
are b, x and a g head. On erasure with x set to p
only x succeeds. Now z gives a hit. The redundant
F is convenient below.

Conversely suppose Short is unavailable. Then a′
has to hit and E has to hold. If w hits take Right.
Otherwise s has to supply a hit or transmit. In
the former case we get u and T, in the latter z
and N. In all cases outside Short, c must start
with f. A first unary different from rₐ would miss,
and a first rₐ would miss on re-entry at j. A
leading g cannot use the constant at rₐ to transmit
x. Hence F holds. Also c on arm i after reducing
repeated f must start with rₐ, by E.

At B take the all-D quiet test and no shifts when
it succeeds. Otherwise take v quiet with the one
shift `E₀ = (D,eₐ(H),D)`. The same constant calculation
proves both coverage and sufficiency. At V take v
quiet and no shifts.

**Inside menus.** Each of the above menus with its
quiet vector interpreted inside and its shifts retained
is sufficient inside. For a direct proof on A, Short
and Right work as before. On Left the inside u
makes s constantly p, and on Return N makes s at
least I. Use E as before. The other cases follow
from substitution. In particular

```text
{l}       and       {u,F,E,T}
```

are two different sufficient inside lists at A.
Any successful inside c at A gives a hit on E.
Indeed a hit on the outer call remains one on raising
its constant at rₐ to H. It also hits on F. If
it was not constantly p, it had to start with f
by the same argument about rₐ. At B any successful
inside c hits on **both** v and E₀. It is either
constantly p or starts with rₐ and needs the return
at v.

## 4. Keeping only unary parameters from the fresh call

Use capital letters for the saved block and lower
case for the fresh one. In the following displays
F,R,T inside a term are slot variables, distinct
from the test names of section 3. At placement use

```text
y (λF R T. y (λf r t. main X s t)).
```

Use the following terms, with separate callback
holes main and side₁,…,sideₙ initially filled by c.
All binders are fresh.

```text
P(a₁,…,aₙ) = y (λh d e.h a₁ ... aₙ)
Wₗ         = sideₗ Πₗ r t
Gᵢₗ        = P(T b,..., Wₗ at i,..., T b)         l ≠ i
u₀ z       = f z ... z
vᵢ z       = f Gᵢ₁ ... Gᵢ,ᵢ₋₁ z Gᵢ,ᵢ₊₁ ... Gᵢₙ
X x₁ ... xₙ = u₀ (F (v₁ x₁) ... (vₙ xₙ))
sₐ z       = Rₐ (rₐ z)                            for every a .
```

In P, d is a list of m unary binders. Thus the
only fresh data needed by the recursive body are
`u₀,v₁,…,vₙ,r,t`, all unary. Its saved block is
already in scope. The saved block has priority
at the r slots. At s the
saved R acts first. A saved hit answers even when
the fresh r misses. The last unary t is unchanged.

At X a fresh constant wins. If the fresh f projects,
a saved constant wins. Equal projections pass their
arm exactly. Saved i and fresh l different give
constant `Gᵢₗ`. At A the probe P on the dark supply
selects precisely A's first direction i. On a
disagreement the following two cases will matter.

* Saved i and fresh j give the fresh alternative
  `sideⱼ Πⱼ r t`.
* Saved j and fresh i give `T b`. In the tests where
  we ask for this second case the saved T hits.

No disagreement needs to be handled at B or V.
No decision on the input or on the syntax of c is
part of the lambda term.

## 5. Before and the new shifts

Apply one sufficient menu at the outer y. For
its quiet vector use the indicated inner before
menu. At every outer shift use an inside menu
at the inner y. Check each before request with
g retained in **one** designated copy of c, all
other copies and all uses of y dark. Their erasures
are unchanged by the designation.

* At V use its menu twice. Likewise at Short and
  at B on the all-D menu. There is no shift and
  the quiet vector is preserved. Designate main.
* At B on the other menu use it twice. On v,v
  every projected entry is preserved. On v,E₀
  the fresh hit at rₐ passes the saved I. For
  an outer E₀ use the inside list v,E₀. Either
  way the saved H at rₐ answers. Promise E₀
  in all shifted cases. Designate main.
* At A outside Short **always use Left outside**,
  even on Right and Return. Use the actual menu
  from section 3 inside. On u,u the relevant
  projections pass, so designate main for Left.
  On u,w or u,z the first encountered f returns
  the designated `sideⱼ` at precisely the fresh
  quiet vector, giving `g I`. Even the erased main
  starts with f. Designate `sideⱼ` on these requests.

Here are all of the shifts for the last case.

| Saved | Fresh | Sufficient promise to the erased main |
|---|---|---|
| u | F | F by fresh hit |
| u | E | E by saved I and fresh hit |
| u | T on Left | F by the positive fresh alternative on T |
| u | N on Return | N with the last unary left fresh |
| F | l | F by saved hit |
| E | l | E by saved hit at rₐ before the fresh miss |
| T | l | F by `T b` on disagreement |

The last three rows use the singleton inside
menu {l}. In every shifted promise a projecting
branching slot, if needed, has direction i. The
other two menus have the same agreement property
at B and V. In particular the two directions of
f in the outer tests at A need never be promised
together to the written body.

## 6. A different callback at a repeat

Use [written and physical locals](ray.md#4-the-invariant-at-a-cut).
Each implementation on the actual physical assignments
must dominate a promised entry on which we recurse
on the original written body. This includes the shift
of a before assignment. A written projection can be
weakened to D when it is unnecessary. An inside H
can replace any entry. This permits the promises
of section 5.

Work in an interval of unchanged before set Q. On entry
call all existing inside rows ordinary. Reserve a group
for each before request. All inside rows first shifted
from it in this interval and their descendants belong to
this group on its dark input. Require compatible written
projections within such a group, including the originating
before request. This means older entries can be arbitrary
constants but projections of a given local cannot differ.
For ordinary rows one can group by the same condition
among themselves on a fixed dark input. In this proof we
can even choose the same saved list for **all** ordinary
rows on that input.

At placement, on ordinary inside rows, use the following
sufficient saved lists. For a reserved group use instead
the whole outer menu of the originating request, with
its quiet vector read inside. At a repeat omit the
outer y. Every existing row has a saved vector from just
that list, even if its current callback c has changed.
A row newly shifted strictly after placement inherits the
saved quiet vector of its origin.

**Ordinary rows and the longer menus.**

* At V use v saved and fresh. At B use v,E₀ saved
  and fresh. Section 3 and the calculation in
  section 5 apply also to an inside c.
* At A save u,F,E,T. On F,E,T take only l fresh,
  as in the last three rows of the table. The
  promises F,E are positive on every inside success
  at A. For saved u take **all positive tests of the
  current c** fresh. Their sufficiency follows by
  monotonicity. The unaries are unchanged, since
  the saved r's are identities. If a fresh projection
  differs from i the corresponding W hits by this
  very positive test, and X can be promised H. All
  other entries at f are unchanged. Again the only
  projecting promise at f is i.

**Short reserved choices.** At A on Short choose l
saved and fresh. The older projections agree with the
before request. Normalize the common written callback
leaving the old locals and current slots free, then
give the current slots l. On the before request the
path to g can use only projecting older locals. The
corresponding inside computation follows them or
ends earlier at a constant. More explicitly, leaving
the current slots free, the before path uses no r or
t before g and can read f only at i. An inside hit
at Y must reach p or an earlier p cutoff on this path.
Indeed an earlier miss or erased g would also miss on
the outer invocation by Y, which always supplies i and
cannot send the computation elsewhere without first
reaching a unary. Thus the current inside c succeeds
on l. This reasoning includes the case of an initial
g. At B with the all-D vector, the before path to g
uses no slot at all. Every successful compatible inside
c is therefore constantly p. Use all-D twice. These
arguments use the actual written callback at the repeat,
without requiring it to be the one used at placement.

## 7. Splitting and counting

If all before requests still continue, distinguish the
following cases at y.

1. Different designations in section 5 allow a strict
   split. Use the displayed double application as one
   fixed operation on separate callback holes, including
   a separate hole per alternative direction. The probes
   use only y and b. With y fixed the operation on holes
   has order four. For each request, keeping g only in
   its designated hole succeeded. Apply the [sparse
   lemma](sparse.md#3-one-test-for-a-surviving-application)
   with the remaining holes erased. The continuing test
   belongs to that hole. The shifted requirements are
   met on restoration. Section 6 on ordinary rows shows
   that all existing inside requests succeed too. Each
   child now gets strictly fewer before requests and may
   keep the new block at its full arities.
2. If all designate the same side, every quiet reading
   uses f **before** g at that direction j. Use the
   [one-slot restart](retry.md#3-restarting-on-a-mismatch)
   directly, with fresh unaries. Replace f by
   `λx₁ ... xₙ.f W₁ ... Wⱼ₋₁ xⱼ Wⱼ₊₁ ... Wₙ`.
   The quiet j passes. On an inside test any other
   direction restarts c at its actual fresh test, so
   every positive is preserved. Only the main body
   continues before and needs only the j projection
   or constants. No promotion is required.
3. If all designate main, store or reuse as in sections
   4–6. Only the alternatives need auxiliary answers.
   At a repeat, the before saved vector is still the
   quiet outer choice. Use only the inner menu and its
   fresh shifts. All the new shifts and the existing
   inside rows satisfy the compatibility condition.

At local heads discharge hits and follow projections.
An ordinary call binding only unaries and grounds
preserves compatibility. A strict decrease of Q
resets the grouping. At any decrease allow a single
promotion on the path, meaning a block bound at full
arity for arbitrary subsequent use. In case 3 promote
just at the first occurrence of each record in an
interval. The record consists of y, Q and one menu
choice per before request. The ordinary saved choices
are fixed. There are at most four menu choices at any
request. Hence with m′ such globals one can use

```text
N = m′ 5^q                 d = q + (q+1) N .
```

Here 5 allows absence as well. The bound d counts
promotions on any branch. A fixed record requires
no extra promotion when repeated. In all three cases
the descent is to proper subexpressions of the original
written solution.

For the alternatives of cases 2–3 require the indicated
positive inside tests. The original c with the older
implementations substituted witnesses them, including
when a projection was fixed in W. Hence [inside
synthesis](cuts.md#2-a-finite-obstruction) supplies
the auxiliaries, using the physical older entries
and actual fresh unaries. The known probes P have
fixed shape. The bounded shapes up to words of unary
parameters in [the syntax calculation](colours.md#3-a-finite-list-of-operations-for-the-syntax)
apply, since the remaining data are the dark input
and the boundedly many promoted blocks. This uses the
project's projection result based on Padovani's
cellularization. Neither the choice of auxiliaries nor
the number of record types depends on an assumed bound
on the original witness.

Run the [bounded promotion procedure](promote.md#6-termination-and-scope)
with [the unary calculation](colours.md#6-the-finite-calculation)
at d. Coverage follows by the descent just given.
Expansion and testing give soundness. In the pure case
also check inhabitation of each original unknown type
and use an inhabitant to remove b. For open answers use
the spare and collapse extra names and atoms as in the
preparation. These steps allow duplication and avoid
capture, in particular of the variable bound under g.
On rejection use zero. Otherwise print and normalize
an original solution or enumerate one after deciding
yes. With h its ground-head height, M ≥ 1 an upper
bound on all child tests in any one [original
move](tokens.md), use

```text
q M^h
```

for simultaneous local returns. Sum for simultaneous
lists and take maxima over the finite preparation
alternatives. This is an effective sufficient bound,
with no claim of a practical growth rate.

## 8. Reproduction and limits

Run `python3 -B asymmetric.py` here. The [program](asymmetric.py)
uses 150 inside and 344 before callback tables for
one binary and two unary slots. It obtains representatives
by reading each slot at most once per path, reducing
repeats across g too. This suffices because a constant
would already stop a path, and after a projection the
same choice can be made at every later read. Inside
leaves are b or p. Before, after g the only wanted
leaf is its own bound x. Any further g gives a miss.

* For both orientations of A, six B choices with
  r retained and twelve V choices, all 9,880 original
  applications match the table calculation. All 1,308
  successes pass the designated double call, including
  18 where the alternative has to carry g in that rule.
* Checking the menu implications on all representatives
  gives 32 before menus. There are 240 checks on outer
  shifts, 152 on fresh shifts and 1,548 comparisons with
  the allowed inside callbacks on reuse.
* At (n,m) equal to (2,1), (2,2), (3,3), (4,4) there
  are four typed products at J, 32 routing checks and
  four failures when the saved `T b` answer is removed.
  Two successive visits give 22 successes and 22 wrong
  branch controls. Both the original term and the one
  using a single saved block are checked by long forms
  and head reduction. The checks include uses of old
  and new variables together under g.
* The three columns of section 1 and the pair witnesses
  are tested separately. The arrow argument there is
  mathematical.

The proof requires the specified supply family. It
does not show that one can find a last unary t, or
the indicated outer and fresh lists, for an arbitrary
Y. In particular the [unrestricted single parameter](uniform.md)
can have an arbitrary number of branching slots.
