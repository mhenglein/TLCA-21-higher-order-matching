# The exact pair 1 and 3 on pure inputs

**Draft ordinary result for review.** Given two tuples F,G of
closed pure terms of matching types of order at most four,
decide whether

```text
Z F = c a          Z G = c³ a
```

under the following restriction on **the input types**. Write
each entry type as `D₁ → ... → Dₘ → o`. Each D has the form

```text
(oʳ¹ → o) → ... → (oʳᵏ → o) → o.
```

In each D at most **two** of the r's may be positive. There is
no bound on m, on the number of ground slots, or on the positive
arities. We give two further sufficient cases without this
restriction in section 6. A [separate argument](chains.md)
extends the result to **three** positive r's per callback.
The same Z may call its parameters
repeatedly, inside the arguments of later calls. The input
purity is important. The supplies contain neither a nor c.

Use αβη equality, `ord(o) = 1` and the usual
`ord(A → B) = max(1 + ord(A), ord(B))`. There is one atom.
Here `a : o` and `c : o → o`. In solutions, collapse extra
atoms and replace extra names by constant functions returning
a. Equivalently, for a single input use pure observers of order
at most five returning Church numerals, by abstracting c,a
as in [the context argument](unbounded.md#6-pure-observations-and-credit).

[Minimal unequal pairs](positive.md) alone do not settle this
case. The smaller pair (1,2) might already work. Nor does
[the negative result for an unspecified starting length](adjacent.md)
settle this fixed pair.

## 1. Words and an initial test

Use fresh unary variables X,Y as letters and a as the leaf.
After supplying the globals, a ground term over these names
is a word by normalization. Write just the word, omitting a.
The problem asks for the two words `X,XXX` with one available
letter. Every constructed word operation can use an arbitrary
ground seed in place of a. Substitute for a and the letters
in its two conversions. This works because F,G are pure.
When used inside an argument all substitutions avoid capture.

Test first whether **some** ground expression over the globals,
a,X gives an empty word on one side and a nonempty word on the
other. This is effective by [the one-call test](unbounded.md#1-one-call-can-minimize-either-coordinate)
using the relation `i = 0 ⇒ j = 0`, then the reverse relation.
It is also the finite tree test of section 2. If yes we can
select any pair of words. Take a to the desired first outcome
on the empty side and X to a constant function returning the
desired other outcome. This finishes the problem.

Suppose henceforth there is no such distinction. Then all open
terms over the globals give the **same order of first visits**
on both sides in the following precise sense.

Leave any list of variables of types `oʳ → o` free together
with a. They include any rigid letters being tested. Supply
the globals alone in a ground body M. Its two normal forms
are first-order trees. Retain a first test of a variable
on a path, with a branch for each argument. At a repeated
test take the branch recorded at the first test, omitting
the repeated head. This is a contraction of the tree for
describing its behavior. It does not assert equality to the
original term. A branch reaching a ground variable simply
ends there.

The resulting two trees coincide. At a path common up to
the next fresh heads, assign the earlier variables their
recorded projections. If the heads differ, give one local
head the constant answer `X a` and all other new variables
the constant a. A head a stays a. The two answers would
violate the initial test. Thus the heads agree and induction
down the paths proves the assertion. In particular the first
occurrences of any finite alphabet of free unary letters
come in the same order. The argument applies also with
additional fresh tags inserted in a common term.

## 2. The finite trees used in the search

Seek a long ground body with the supplied parameters as
globals. For `X,XXX` its head must be a global. If the head
were X, its argument would distinguish empty from nonempty.
The same argument applies to the two auxiliary questions

| Name | F | G |
|---|---|---|
| strict | `XY` | `XYX` |
| weak | `XYˡ`, any l ≥ 1 | `XYX` |

For these a head X would leave an argument with X absent on
one side only. Set Y to identity to get the excluded distinction.
The other nonglobal heads cannot start the desired words.

Fix a global head y at a root. Its arguments are the callbacks
of types D. Each callback body after supplying just the globals
is a first-order tree with its own formal slots, the letters
and a. By section 1 it has the same contracted tree on both
sides. Call these shared trees the **core** at y. They are
finite choices with an effective bound. No formal slot or
letter occurs twice on a path, and there are just the finitely
many possible heads and their specified arities. The other
arms of a repeated test are irrelevant after its earlier
projection on the same path. Use a in those arms when
inserting such a test.

A **direct** term applies just one global y to common first-order
trees over the slots, the letters and a. We also use the direct
term consisting of y with the core arguments themselves. The
full procedure tries finitely many changes to such cores. Its
main lemma will sometimes give a strictly smaller answer to
the same question. In that case choose a solution with the
**fewest written global occurrences** to exclude this case.
A callback body specialized by projections and fresh letters
has fewer global occurrences than the parent, even after
normalization. These replacements only choose one child,
possibly prefix it with a letter, or stop at a.

### What a repeated test contributes

Here are details of the accounting. They apply separately
to F and G, never comparing lengths of different private names.
Walk the written syntax of the long supply for y. Its formals
are the callbacks, and all further bound variables in that
syntax are ground. At a call of a callback normalize each
supplied slot with the enclosing ground variables free. The
result is a word on the letters followed by either one of
the slot's own binders (a projection) or an outer ground
leaf (a constant). A ground slot is always constant. This
uses induction on the written slot bodies. At a callback
itself follow the tree using these projections and constants,
emitting the corresponding prefix at each visit. A literal
letter emits itself and continues.

For fixed cores the following facts result.

1. The final leaf at every written call and the projection or
   constant choices are independent of the omitted repeats.
   When a repeat is reached, its earlier test already selected
   the same arm. It can only add a copy of a prefix already
   emitted there. This is true also if that prefix came from
   a callback used deeper in the written supply. A change of
   length cannot change the final leaf.
2. Deleting any repeats deletes subwords and preserves the
   first occurrence of every emitted letter in order. Indeed
   at a given call it deletes a copy of a whole earlier prefix.
   In slot bodies use induction, shrinking all copies of
   that slot's output together. First appearances within
   every retained word are preserved. In particular a single
   surviving letter cannot be lost this way.
3. Fix one output letter to count. With the cores alone,
   trace its count through the written calculation. At a
   literal add a unit. At a slot add its prefix count and,
   for a projection, continue with its selected arm. Stop
   at a constant. With repeats restored, each visit to a
   projected slot or literal in the core has a multiplicity

```text
1 + sum of the copies of that head reinserted on this path
    after this first visit and before this call stops.
```

   A terminating constant has multiplicity one. Thus the
   final count is a sum of products, one product per unit
   in the core output. Follow a unit from the root into
   contributing slot prefixes down to its literal. Multiply
   the multiplicities at exactly those visits, including
   the literal. These factors have constant term one.
   This follows also by distributing multiplication over
   addition in the preceding computation. Calls on the
   same callback can give different factors, but a written
   insertion in that callback applies to **all** calls
   passing it.

A position to reinsert an old head x is the gap after
some path of the core, before the next fresh head or leaf.
The path includes x and its selected arm. We may insert a
copy of x there, selecting that arm with continuation in
it. There are finitely many choices. Say a particular
slot or literal **contributes at the gap** on a side, for
a given letter count, if at least one contributing visit
to it on that side follows the path through the gap.
Thus repeating it there increases that count precisely
when the corresponding factor occurs in some product.
For a slot this means its supplied prefix contains the
counted letter on such a call. A visit through the gap
always projects at every head on the specified segment.

The preceding argument uses open ground leaves in the
written supplies. It does not assume that a slot call
terminating at an outer binder is a projection of the
slot itself. It also explains the first test in section 1
by core enumeration: deleting repeated tests preserves
the presence of a letter. If an empty versus nonempty
test is possible, the context lemma gives a direct one,
and contracting its trees preserves the distinction.

## 3. A single extra visit

We will use this observation several times. Suppose the G
count in the core is r and the actual count is r+1. Exactly
one product has increased and exactly one factor in it has
changed, from one to two. Therefore **one** further copy
of a head x at a gap on a path supplies the increase. It
acts on just this one contributing factor for that count
in the entire written calculation. All other repeats
can be omitted for this count.

Suppose also that inserting that copy on F would increase
a count that has to stay one. By the factor description
there is an F visit contributing to that count through
the gap. The actual F callback tree therefore cannot
have repeated x anywhere along this path through the
gap. The actual G tree has visited x exactly twice there.
The second visit is in the gap, so it comes after the
intervening fresh heads.

**Extract a word operation.** Work with the original
callback body before supplying globals. At old heads on
the path use the recorded projections. At x precede
that projection by a fresh letter X. At an intervening
head v precede its projection by Y, if requested. This
also works for old letters, of arity one. Assign all
unused variables constant a. The images are simultaneous,
using fresh names for the new letters. The next fresh
head therefore stops the two paths or they already end
at a. In the two trees this reads all occurrences of x
and v on the path including the gap, with exact order.

With v present the answers are `XYˡ` on F and `XYX` on
G if v appears just once in the G tree through the gap.
Here l ≥ 1. The operation is strict if v also appears
only once on F. To force one appearance it suffices that
v contribute through the gap to a count held at one.
More generally, in the one-extra-visit calculation on G
it suffices that v contribute to the same count. All its
factors stayed at one. This is an extraction from a
proper callback with fewer globals.

### Inserting an operation into a core

Take the path from x through the gap, and the remainder
R at the gap. Write f for the unary function obtained at
the first x by leaving its selected arm as a ground hole
and keeping its other arms from the core. Write g for
the unary function made from the intervening heads up to
the gap with their off-path subtrees. Use identity for
an empty intervening sequence. The original piece is
`f (g R)`. Both functions in a call have the form of a
word on their hole or a word on a fixed leaf.

A strict operation applied to f,g,R gives

```text
F     f (g R)
G     f (g (f R)).
```

On a visit which fails to reach the gap, f or g ignores
its hole. Both results then behave just like the original
piece on their respective inputs. On a visit through the
gap this is exactly the additional x on G. A weak operation
instead gives `f (gˡ R)` on F. It is enough when **no**
intervening head contributes on any F visit through the
gap to any count we need preserve. Repeating a constant
function makes no change, and repeating a projection
with empty prefix also makes no change. In using this
case below the F output is a single X, or all its letters
are protected.

There is also the simpler operation `X,XX`, called doubling
below. Apply it to the **whole** endomorphism `f ∘ g` with
seed R. This gives `f (g (f (g R)))` on G. It is enough
when no intervening head contributes on a G visit through
the gap. To check this under copying, use the factor
description. On such visits the extra g adds only factors
absent from the contributing products. The extra f is
the specified additional visit. On other visits the
composed function is constant, so there is no change.
In all three constructions the outcome is checked on the
two actual supplied globals. Fresh binders and capture-free
substitution are understood.


## 4. The two guard questions

**Weak.** At arbitrary arities, if a weak operation exists,
a direct one exists. Moreover the finite search need only
try common cores and a single repeated head on one path of
a core.

Choose a weak term with fewest global occurrences. Its
contracted F word is `XYᵇ` with b ≥ 1. Its contracted G
word is `XYX` or `XY`, by section 2. In the first case
we already have a direct weak term. In the second case
the extra X on G is one repeat as in section 3. Keeping
just this repeat on G gives exactly `XYX`. The first and
second X come from the same prefix. That prefix contains
only X since Y occurs just once. The Y between them must
come from an intervening fresh head v on the path to the
gap. Indeed another repeated test emitting Y would also
have emitted Y earlier. In the word with just the one
repeat the intervening segment consists of the indicated
fresh heads and their supplied prefixes.

Insert the same repeat in the core on F. If its X count
stays one, only more Y's can have been introduced. The
first visits remain in order. This is a direct weak term.
Otherwise section 3 applies. The head v contributes Y on
G through the gap, so it occurs just once on that path in
the actual G callback. Extraction gives a weak term with
fewer globals, a contradiction. This proves the claim.
All direct weak terms in this proof have actual finite
words even though the definition gives no bound on l.

**Strict.** When every callback has at most two functional
slots, decide the strict question by trying cores, one
direct repeat and insertion of a previously obtained weak
operation on one segment of a core. For arbitrary arities
each such success still certifies a genuine strict operation.

Take a strict term with fewest globals. Its core words are
`XY` and either `XYX` or `XY`. As above we need only discuss
the second case and a repeat that also increases a required
F count if inserted directly. Again there is a head v in
the intervening segment contributing Y on G. If it contributes
on F through the gap as well, extraction gives a smaller
strict term. The F contribution here may be either letter,
since each is required just once.

There are two cases to check carefully.

* **x is the literal X.** The first X in the core G result
  is from this node. On F this node also contributes X
  through the gap by the assumed increase on insertion.
  Thus there is exactly one visit to this node on either
  side. The same is true for the occurrence of v in this
  segment, since every path to it passes that X. Put two
  different fresh unary tags in the shared core, one just
  before this v and one on its selected arm. In each output
  each tag occurs exactly once. On G the Y lies between
  those tags. The order-of-first-visits argument of section 1
  applied to these tagged core arguments places Y between
  them on F as well. Hence v contributes on both sides.
  A literal Y at v gives the same conclusion directly.
* **x is a slot.** If a literal occurs in the intervening
  segment it must be Y, since the first X is already in
  the prefix at x. This Y contributes on both sides on the
  visits through the gap. Otherwise there is just one possible
  intervening head, the other functional slot, and it must
  be v. A ground slot cannot lie on a continuing path.
  If v contributes on F we have the smaller strict term.
  If it does not, extraction gives a weak term. By the weak
  result a direct weak operation is available. Use it on
  the single segment as in section 3. On F there is no
  intervening cost to repeat and G has the desired order
  `XYX`. This produces a strict term.

The selected repeat on G cannot be a literal Y because it
adds X. The cases exhaust the possibilities. The construction
uses an already solved weak question, with no recursive
assumption about strict probes.

## 5. Deciding the pair

Take a solution of `X,XXX` with fewest global occurrences.
Write r for the G length in the common core. The F length
is one and `1 ≤ r ≤ 3`.

**r = 3.** This core is a direct solution.

**r = 1.** In the product description the unique G unit
has multiplied to three. As three is prime, one factor has
gone from one to three, all others staying at one. The
corresponding x has two extra visits in this call. Take
the **later** gap of those two visits, allowing the same
gap twice.

If x does not contribute on F through that gap, insert
two copies of x there on both sides. No other G factor
can be affected. A contributing call passing the later
gap already saw the repeat there in the original G tree,
and only this one factor had any increase. This gives
a direct solution. Otherwise the actual F callback used
x just once through that gap, and the G callback used it
three times. Extract as in section 3, tagging just x.
This gives `X,XXX` with fewer globals, impossible.

**r = 2.** The core itself provides the doubling operation.
Use the single extra G visit of section 3. If the direct
repeat works we are done. Otherwise x contributes X on F
through the gap. If there is a strict operation, insert it
to obtain the required answer. If no intervening head
contributes on G through the gap, use doubling on the
whole segment instead.

Suppose therefore that some intervening v does contribute
on G through the gap. Its count factor remains one since
only the factor at x increased. Extraction supplies a weak
operation. If v contributes on F through the gap as well,
the same extraction supplies a strict one. Thus the only
case left has a weak operation and we have not obtained a
strict one.

* If x is a **slot**, no literal X can lie in the segment.
  An F visit through it already gets the sole X from x.
  With at most two functional slots there is only v in
  between. It contributes nothing on F, or we would have
  obtained a strict operation. Use the direct weak operation
  on this segment.
* If x is **the literal X**, the contributing G visit to
  v through the gap already uses two G units, one from
  that X itself and one from v. These are distinct units
  because v is another head in the same invocation, after
  X. Thus there is exactly one invocation reaching this
  gap on G, counted with its multiplicity in the core, and
  the prefix at v contributes exactly one. On F the
  literal itself takes the entire budget. Insert one
  extra copy of **v** at the gap instead of x. It changes
  just the second unit on G, adding one, and leaves F
  unchanged. This is a direct solution even with many
  other intervening heads.

This proves completeness. In particular a situation with
r = 1 cannot require going into a smaller callback forever.
It either has the direct solution or contradicts the minimal
choice of the original solution.

## 6. Finite procedure and wider scope

Use the following search. Every positive result is witnessed
by an actual expression checked on F,G. One can use any one
witness of each operation in the steps that ask for it.

1. Try one-letter cores at every global. Check the empty
   versus nonempty distinction first. Keep direct successes
   and try the single and double insertions from section 5.
2. Unless some core gives X versus XX, failure so far
   rules out a solution, at every arity. This follows from
   the r = 1 and r = 3 cases. For every such doubling core
   try an insertion of the doubling operation on every
   segment as in section 3.
3. Use two-letter cores to test the weak question and
   search for a strict operation as in section 4. Try
   the strict operation, if available, on every segment
   of each doubling core. If just a weak one is found
   try that one.
4. With at most two functional slots in each D, failure
   now means no. At **arbitrary** arities failure still
   means no if a strict operation was obtained, or if
   the weak question was negative. The proof in section 5
   used the arity restriction only after both of those
   cases were excluded. Otherwise return unknown.

A core uses at most the number of its slots plus the
number of letters on any path. There are only finitely
many arms, insertion gaps and ancestors of those gaps.
In a one-letter core with no occurrences of X on F and
some on G, the corresponding direct program with a
constant step already suffices to answer yes. The
symmetric case is the same. No unbounded search for an
operation or for an optimal word length is required.
Soundness of all insertions follows from the word
identities or directly from checking the resulting typed
terms. For a negative answer the completeness proofs are
essential.

The remaining case in this approach has at least three
functional slots in some D, a weak operation and no
strict operation found by the finite test. In particular
one intervening slot may matter on F and a different
one on G. A weak operation repeats the entire intervening
function on F. The one-slot argument for ignoring that
extra use no longer applies. Failure of the finite test
alone gives no impossibility result there. The
[chain argument](chains.md) resolves this case when
every callback has at most three functional slots.


## 7. Worked examples and checks

Let `S = o → o`, `D = S → o`, `I = λu.u` and
`K b = λu.b`. These inputs have type `D → o` of order four.

```text
F = λd. d I
G = λd. d (K (d I))
Z = λy. y (λs. y (λt. X (s (t a))))
```

The type of Z has order five. On F both slots are identity
and the result is `X a`. Write `D₀ s = G (λt.X (s (t a)))`.
Then `D₀ I = X² a` and `D₀ (K (D₀ I)) = X (D₀ I) = X³ a`.
The inner callback needs its reference to the outer s.
For a direct term giving one X on F, the callback body has
the form `sⁱ X sʲ a`. Here the letters stand for composition.
On G this gives two X's just when i = 0 and j > 0. Otherwise
it gives one. Thus direct calls alone miss the solution.

For a negative example let hₙ be the Church numeral n
with an ignored leading argument of type D. The pair
`h₁,h₂` gives doubling, but cannot give `X,XXX`. More
generally, normalize any open ground expression over these
globals, X and ground leaves after the two substitutions.
Its two words end at the same leaf, have identical zero
status, and if the first length is one the second is a
power of two. Use induction on a long body. The only
interesting case has head h and arguments `d,λu.P,Q`.
If P ends in an outer leaf the first application ignores
its input on both sides. Otherwise the lengths are
`p₁ + q₁` and `2p₂ + q₂`. For a first length of one
exactly one summand is nonzero, on both sides. The
invariant follows. It also covers the two guards

```text
p = λd f k u. f (k u)             e = λd f k u. f (k (k u))
q = λd f k u. f (k (f u))
```

used as input pairs `p,q` and `e,q`, with `d : D` ignored.
At the root apply the arguments f,k in their displayed
order down to the first constant function, or to u if
there is none. The same functions are reached in the
same first-visit order. Each reached argument has positive
multiplicity on both sides, at most two on the right.
The first nonprojecting function, if present, gives the
same final leaf. Again a first length of one leaves a
single nonzero summand whose right multiplier is one or
two. This proves the negative controls even allowing
nesting. Zero length and powers of two here refer to
outputs of these examples under the stated conditions,
not a general numerical characterization.

From the repository root, run

```sh
python3 -B experiments/closed_children_overnight/j_five/three.py
```

[The prototype](_three.py) implements the finite tests. For
a formal argument absent from both long supplies it uses a
constant callback. This is harmless even inside a larger
term because that argument is never read. The arity check
still looks at the whole type. It returns `UNKNOWN` in the
uncovered case. Resource limits raise an exception and
convey no negative information.

**PASS with Python 3.9.6.** [The controls](three.py)
check 19 inputs with 3,686 candidate tests and nine returned
witnesses. They include both directions of the empty-word
distinction, the nested example, direct insertion, a
two-slot example and both guard questions. Three additional
tests include a shared wide input. Two receive negative
answers by section 6 and the weak-only one receives
`UNKNOWN`. The controls compare 864 insertions with explicit
word expansions at binary heads, including off-path exits,
and 75 nested counts with product and constant formulas.
These use the same typed constructors and normalizer.
This is bounded evidence, without Lean or independent review.

The next question is whether one can keep different
intervening heads from being repeated on different sides
without a bound on their number. A proof should account
also for calls that leave the segment before the gap.
