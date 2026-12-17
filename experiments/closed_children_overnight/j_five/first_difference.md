# Choosing a direction at the first different slot

**Draft theorem.** At order five and `J = λg.g (λx.x)`, the
following test on before inputs gives a computable bound on
simultaneous returns. There is no restriction on inside inputs,
the number of callbacks, or the number or arities of their
slots. In particular the other arguments may themselves take
several branching slots.

At a successful application where all remaining before
requests continue in one callback, record for each request
the slots that the callback reads **before reaching g**.
Take just the initial unary word, followed by the name of the
first branching slot if present. Discard repeated letters.
When two requests need opposite projections of the same
slot, ask that their records differ at some position
**present in both**. Check section 1 for the finite
quantifiers, alternatives and weaker test.

A single query on the written callback can then choose
between several possible next letters. On an inside row
where that query could fail, the callback never reads a
branching slot. This gives a useful restriction on any
remaining example even without the test. The [three rows
in section 5](#5-a-limit-to-the-choice) defeat a stronger
statement in which comparable records would suffice.

This is an ordinary argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses the [two levels](rows.md), [single continuation](sparse.md),
[restarts](retry.md), [unary guards](outer_siblings.md#2-a-projection-with-a-unary-guard)
and [bounded promotion](promote.md). It has [small checks](first_difference.py).
There is no Lean or independent verification of the theorem.

## 1. The finite test

Use a single atom o of order one and arrow order
`max(1+domain order, range order)`. Use long forms, αβη and
capture-free substitution. Write `S = o → o`, `I = λx:o.x`,
`g : S → o`. J has order four. Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
and the [open and pure conventions](uniform.md#1-scope-and-the-spare).
Given q before requests and r inside requests, seek one body over
the leading parameters (globals) and b. The body cannot name g
or p. A before request supplies the globals over b,g and wants
g I. An inside request supplies them over b,p and wants p.
Leave these requests inside. Erase g to `λv.b` to obtain a dark
input d. This erasure gives the shift inside.

At a head y, call its arguments callbacks. They have types

```text
Cᵢ = B₁ → ... → Bₘ → o       Bⱼ = oˢʲ → o .
```

Each callback binds its own list of slots. A slot may miss
(D at b), hit (H at g I before or at p inside) or project to
one of its s arms. It branches if s ≥ 2. A quiet tuple has
no hits. Use the [order by preservation of hits](rows.md#1-terms-and-levels),
including all later tests and allowing only denotable terms.

Use the [before quantifiers](siblings.md#before). At each
y, for each subset of the before requests and each position
i, use the dark y of each request. Independently there take
dark siblings s (the other callbacks) and a before callback c
at i such that `Y_s(c) = g I`, writing Y_s for this partial
application. Use a [met sufficient sparse move](sparse.md#2-the-finite-menu)
on Y_s. It tests c on a quiet tuple δ, and also tests its
shift. Keep every positive shift if desired. Trim from δ
the projections unused in reaching g **and** its bound x,
replacing them by D. The new test is met and implies the
old one. For each such request a compute a string wₐ.

* Leave the slots free in c. Read its normal ground tree
  with δ up to g. Record unary names in order of first use.
  At the first branching head record its name and stop.
  If g comes first, simply end the word.
* A ground slot cannot be read in this part of a quiet
  success. A terminal branching letter records **no arm**.

The simple condition is that for every branching f, among
requests with `δ(f)` projecting, any two prescribing different
arms have **prefix-incomparable** w. The two words then have
different letters after a common string of unary names. Allow
also the [restart alternative](retry.md#1-the-finite-test)
when all first uses under g agree per branching slot. It
suffices to find a met move per request meeting one common
alternative for the collection.

These checks are finite. For clarity one can use reduced
trees for callbacks. They have slot nodes, leaves b and
possibly one layer of g with a fresh ground binder, and its
bound variable below it. A g nested under g can be replaced
by b since it cannot return that variable. On every path
replace subsequent reads of a slot by the arm taken on its
first projection. A constant would already have stopped
at the first read. This works across g too. Thus the
number of reads is bounded by the slot count, preserving
all the required tests. The unary records are taken on the
actual reduced trees. Alternatively enumerate the [finite
tables](rows.md#2-computing-the-finite-data) together with
these trees. Checking all independent choices overestimates
the applications needed in a common witness.

One may group requests with identical componentwise
erasures, taking [common moves](probes.md#1-erasure-and-common-before-tests).
Use common siblings and erased callback trees within each
class. Use a common quiet tuple and keep the union of the
projections needed by its members. The early record is the
same since the erased trees and δ agree. In the restart
test take all requirements within a class. Use only such
collections with a common met move on each class. The
common-source argument ensures one in actual use.

## 2. Reading the next letter with the actual argument

Use a successful written body. Suppose the same child i
carries the continuing before requests, all of which survive.
Use erasures in the head and siblings before. Write M for
the written argument at i **above** its fresh binders, with
all its older variables still available. At a before input
with the old quiet entries it gives the specified c, and
after erasure it gives its shift. At an existing inside row
it can give an entirely different callback.

Fix a branching slot f. Discard the requests with `δ(f) = D`.
Build a ground selector on one fresh hole zⱼ per arm.

1. When the requirements agree, return the common hole.
   For no requirements choose any hole.
2. Otherwise take the longest common prefix σ of the
   remaining words. No word can end there. Indeed such a
   word would have to agree with every extension. Also
   σ contains only unaries, since a branching letter is
   terminal. Partition by the very next letter. Build the
   subselectors on those nonempty, strictly smaller sets.
3. Apply M with identity for each unary in σ. For **every**
   other slot give a function ignoring its arguments and
   returning the corresponding subselector, or an arbitrary
   hole for an absent letter. For a ground slot use the
   answer itself. The subselectors use M on new arguments,
   never the binders of this invocation.

At each required d this returns the prescribed hole. Repeated
reads of a prefix unary transmit again. The first letter outside
σ returns the subselector even if it was a branching slot in
the original callback. This proves the claim by induction.

Here is the inside guarantee. On a fixed old inside row,
suppose the open normal tree of M there contains **any**
branching node. Then every selector above returns a hole
or p. In an application at step 3 the tree cannot pass
through the identity unaries alone to b. Such a chain would
be the entire tree, since there is just one child at each
node. It must reach a slot outside σ. That slot returns
a subselector or a hole. Induct on the finite construction.
The same reasoning applies to the shifted before inputs.
No information about *which* arms the inside tests will
take is needed.

If there is no branching node, all their entries can be set
to D on every inside test of this M. This includes new shifts.
More precisely, take every positive test on M in the inside
move and weaken its branching entries to D. These tests are
still met by M. By monotonicity the new list suffices in place
of the old one. This is why ignoring this row in building the
selectors is valid. There is no assumption that a query ending
at b can choose a direction.

## 3. Keeping only unary parameters

For each f take the positive obligations just proved. On
each required d give p to its specified hole and b to all
others. On the needed inside rows give p to all holes.
The old written locals stand for their implementations.
The comparison with promised values only improves the tests.
Get a query P by [inside synthesis](cuts.md#2-a-finite-obstruction)
on these obligations. This uses Padovani's projection result
as in that argument. No recursive use of the sought answer
is assumed. The term from section 2 only proves existence.

Use [the factorization](outer_siblings.md#2-a-projection-with-a-unary-guard)

```text
G(z) = P(z,...,z)          P₀ = P with older unary names set to I .
```

Then `G(P₀(z₁,...,zₖ))` meets the obligations. With the other
globals supplied, P inside is a word of the old unary names on
b, p or a hole. If an old unary stops the word, G gives that
same answer. Otherwise the endpoint is the one in P₀. Before,
at required projections the dark data cannot yield p, so
both transmissions are forced and persist on restoring g.

Take a term A hitting on all inside rows of the active child
including the new shifts. The old child witnesses existence.
For arity k pass the following unaries, with the expressions
shown as their implementations.

```text
u z = f z ... z          vⱼ z = f A ... A z A ... A  (z at j)
G z = P(z,...,z)
X z₁ ... zₖ = u (G (P₀ (v₁ z₁) ... (vₖ zₖ))) .
```

Use X for the written f. At a required quiet projection j,
u, G and vⱼ transmit and P₀ chooses j. This also works on
shifting. On an inside H, u already hits. At an inside
projection j, vⱼ transmits and all the other v's return p.
Thus if the old j-th argument hits, all inputs to the
factored selector hit. On these tests its positive guarantee
applies. A miss has no requirement. These comparisons hold
on arbitrary arguments, hence under binders and copying.
Keep original unary slots and encode ground ones as constant
unaries read at b.

Use the original positive tests for the siblings. Their
old terms give inside solutions including on the erasures.
On the before assignments the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument)
makes the replacements valid before too. A, P and those
siblings all have [bounded descriptions apart from words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
In particular P₀ ranges over a finite list. Represent it in
the continuing body as a fixed first-order head with its
actual assignments. It uses globals, b and any previously
retained full blocks. G takes the word places. Every new
name passed from the fresh binding has arity at most one.

## 4. Counting and a weaker test

Descend on a successful witness using the [ordinary steps](union_probe.md#2-one-step-preserving-both-classes).
An application supplying g at the head for any request or
sending different requests to different children costs one
promotion of the fresh block. Each child has fewer before
requests. At a first-order head follow the projections and
discharge hits. With no remaining before requests use inside
synthesis. At a continuing step use sections 2 and 3, or
[restart all branching slots](retry.md#3-restarting-on-a-mismatch)
if the late requirements agree. In the latter case the new
children are copies of the old children with projections
or unary proxies substituted. No new branching name is
needed.

Descend first on the before count, then the maximum number
of original global calls on a syntax path, then syntax size
at first-order applications. Give first-order implementations
like P₀ cost zero, without expanding them. After either
continuing step the transformed original child has smaller
global depth. The substitutions used in this comparison
are first-order in the new names and fixed heads. An
application can duplicate arguments but each path enters
at most one of them. The auxiliary inside terms belong
to the finite operation library. Retained blocks and fixed
heads need no new callback tests.

Thus at most q promotions on any path suffice. Apply the
[finite calculation](promote.md#6-termination-and-scope).
On rejection take zero. Otherwise print an answer or
enumerate to a successful one. Expand, perform any pure
substitution and long-normalize. For ground head depth h
and M ≥ 1 bounding the [original tests per row per child](tokens.md#2-a-smaller-kind-of-move),
`(q+r) M^h` suffices by completeness and the count per
step. Count all initial requests before any grouping. Use
the finite preparation across all alternatives.

**Optional reductions.** One can also remove a class
by [the early move](union_probe.md#3-removing-one-class)
when a direction used before g is not prescribed by any
other class. This charges one promotion and decreases the
before count on both children. A second option is to
[restart a single slot](retry.md#5-what-remains-on-an-arbitrary-list)
with no late disagreement, in any callback. Retest at the
new symbol. To decide a sufficient test beforehand use
all possibilities at descendants in that finite library
as well, requiring at each collection a move, success
of the record criterion, or a restart. At each same-head
edit the vector of callback counts by positive branching
count decreases lexicographically, highest count first.
The implementation on copies does not raise original
depth below that head. This adds a finite secondary
measure before descending to the children.

In particular for **two** before classes take all available
single restarts. At a remaining conflict only the active
callback can bind branching slots. Each such slot projects
on both classes, in opposed directions first needed under g.
Both early words therefore consist only of unaries. A
first difference settles the step. Otherwise the words
are comparable, and after excluding an early move **all**
letters in the longer word project on both quiet tuples.
This is a reduction of the remaining case, with no
conclusion yet about its general solution.

## 5. A limit to the choice

Take `P = o → o → o`, `C = P → S → o` and globals
`y : C → o`, `e : C`. Their orders are four and three.
The common body `y e` abstracted over them has order
five. Write L,R for projections, K for a constant unary
function and D for a miss at the stated arity.

```text
         y c                          e f u
A        c L I                        g (λx.f (u x) b)
B        c D (K (c R I))              u (g (λx.f b x))
T        c L D                        f p b
```

A and B are before requests and T is inside. Direct
substitution gives g I, g I and p respectively. The early
words are empty and u. The quiet tuples are (L,I) and
(R,I). Both first need f under g. On the two erasures
the probe `y (λf u.u (f l r))` selects l and r. On T it
misses, even though e needs the L projection there.

**No expression over y,e,b and fresh ground l,r can select
these opposite holes on the erasures and return a hole or
p on T.** Use a logical relation on triples of ground
answers with l,r still distinct. If all three answers differ
from b, require equality of the first two. Lift at arrows
by taking related inputs to related outputs. The diagonal
constants b,l,r are related. The e triple is related since
its first component after erasure always returns b. For
any related triple of callbacks c, the arguments supplied
by y are related. At f the second argument function is
constantly b, and at u the third one is constantly b. This
proves the arrow clauses regardless of the result of the
extra call in B. Induction on terms proves the assertion.
Equivalently use the full set model over `{b,l,r,p}`,
which is sound for αβη.

This rules out the direct choice at that point. The three
rows have a solution and [the two-slot theorem](diagonal.md)
already gives a return bound for the type. An additional
saved slot is allowed in that argument.

## 6. An example with two large callbacks

Set `C′ = P → S → S → o` and `E = P → P → o`.
Use `y : C′ → E → o` and `e : C′`. Write K₂ for a constant
binary function. Use `y e (λa h.a b b)`.

```text
       y c d                                     e f u v
A      c D (K (d (K₂ (c L I D)) D)) D            u (g (λx.f x b))
B      c D D (K (d (K₂ (c R D I)) D))            v (g (λx.f b x))
T      c L D D                                   f p b
```

Again the results are g I, g I and p. In fact this y pair
passes the before test with **arbitrary** inside requests.
The active d could receive only constants at its two slots.
If c needs f to project, the successful source must be
the inner application of c. In A the outer invocation with
f and v missing can reach it only by reading u first.
In B it must read v first. One way to see this is to
normalize the written c with its slots free. A b or g
root cannot send the call into d. In particular using a supplied constant under that
g cannot return its fresh bound variable. A direct success from the outer
invocation needs no projection of f. The same reasoning
applies on B. Thus a conflict at f forces distinct first
letters. With no conflict the test is immediate. At e
itself the callbacks bind only ground slots.

Compare the queries `e D (K l) (K r)` and
`e (K₂ l) (K l) (K r)`. The rule in section 2 assigns a
hole also at f, outside the common prefix.
The first version fails on T. The second selects l there.
Run `python3 -B first_difference.py` for typed controls,
including a nested choice, repeated letters and the
opposite outcomes at T.
