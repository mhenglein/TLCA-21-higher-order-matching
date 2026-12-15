# Testing a finite graph at order five

**Draft ordinary reduction for review.** A family of order-five
equations at J can express the finite graph conditions below.
The graph size is unbounded. The reduction goes **from graph
existence to matching**. [Flat tests are decidable](flat.md). The general graph conditions
are a separate question. In particular the reduction alone gives
neither hardness nor decidability of matching.

The point is to use states only on a single checked path. It is
unnecessary to infer from a few tests what a selector would do
after an arbitrary change of branch. The
[replay example](argument.md#substitutions-that-replay-a-suffix)
shows a danger with that inference. This construction uses the
[two guard observations](crossing.md) and adapts
[Takeshi Tsukada's word and ring argument](https://hexagonmath.org/pdf/2612.02069v1#page=33).
It also uses [the J product](../../../research/fixed_target/child.md).

## 1. A finite specification

Fix a finite nonempty alphabet and a positive number m of ports.
A model consists of

* finitely many positions 1,...,n in **allocation order**, with one
  letter per position,
* a second total order V of the positions, and
* for each position i and port a, a list `P(i,a)` of positions
  strictly earlier than i in allocation order.

The lists may be empty. One can require a nonempty model, require
an occurrence of a member of a specified set of letters, restrict
the letters in a list by the receiver letter and port, and require
a nonempty list at a specified port of every position with a
given letter. The last two tests can also enforce emptiness where
desired. In addition allow any finite set of the following tests.

**One position at a time.** A test applies to all positions d
whose letter belongs to a specified subset. Write + for success and
− for failure. Give each letter l a list of ports `B(l)`, and
give each pair of a letter l and a port a another list of ports
`G(l,a)`. Supply instructions at the distinguished position d:
one for its body and one for each port. These instructions can
be +, −, skip, or use the ordinary list. They may depend on the
letter at d. Choose a final default + or −.

For each d, read bodies in order V. An ordinary body at i reads
its list B. At i, reading a list of ports means doing this for
each port a in turn:

1. Visit each j in `P(i,a)`, in list order.
2. At j read the ordinary list `G(letter(j),a)`.

At d, replace the body or port action by the specified instruction.
A skip reads nothing. Stop at the first + or − and use the default
if none occurs. Recursion in the instructions always goes to a
strictly earlier position. Thus evaluation at a fixed finite model
terminates. Require + at each tested d.

In words, an incoming list of port a refers to output a at its
earlier positions. The G lists allow a reference to continue through
other ports of the earlier position. This is a definition of a
restricted language, with no general tests of equality of positions.

## 2. Types and syntax

Use the [project conventions](../../../research/problem.md).
All inputs use one atom o, no constants, a single repeated X and
the literal fixed target J. Arrows associate to the right.

```text
P = o → o → o        S = o → o                     order 2
R = S → S → S → o    C = Pᵐ → S → S → S → o       order 3
A = Pᵐ → C → o                                      order 4
X : Aˢ → R → o       s is the alphabet size         order 5
J = λg. g (λx. x)    g : S → o                      order 4 for J
```

Give the solution formal parameters Yₗ, one per letter, and the
reader r. An allocation calls Yₗ on m incoming selectors p of type
P and one callback Φ of type C. The latter binds m binary operations
f and three unary slots. The reader takes three unary words. Call
their channels V, T and H.

Use fresh auxiliary names b of type o and g as above. Write I for identity,
`K u = λz.u`, `Z = K b`, `D = K Z`, L for first projection and R₂
for second. A row with reader body `g W` makes the call to X directly.
A row with an outside binder makes the call under `g (λx. ...)`,
so the call has to return x. All rows ask for g I. Remove b and combine
by the [same product as before](permutations.md#the-equation). This
retains exactly the solutions and the order of X.

Except where explicitly changed, an allocator immediately applies
Φ with all binary operations D and all unary slots Z. Every restart
is a new application of that *same* Φ with the specified changes.
Nothing in the construction tests the syntax of a proposed solution.

## 3. Extract the common sites

Use these rows, with the same supplies for each letter.

* Prefix uses the default allocator and reader g I.
* For each channel U, Word U supplies I there and the reader is
  g Wᵤ, where Wᵤ is the corresponding reader argument.
* For every two distinct channels U,W, use Ring U to W. Give
  out I on W. Give out on U the operation taking u to a restart
  with `K u` on W and defaults elsewhere. Under the outside
  binder apply the W word to the U word applied to x.

Consider any long solution, with extra rigid or ambient symbols
allowed and all binders fresh. Prefix forces a chain of allocations
in the original syntax ending at a reader. No earlier use of any
bound slot, f or external rigid head could give g I. Each allocation
on the chain goes into the callback body, leaving its m incoming
arguments aside. Under Word U the reader argument Wᵤ must reduce to
identity. In its long body the path to its ground input uses only
U slots and allocations entered through their callback. Every other
possible head gives b, a further g or an external rigid head.

In the independence arguments below we may work in a full set
model with two ground elements. Compare values on arbitrary fixed
inputs at the indicated types. All terms that are equal modulo
αβη have equal values in this model. An expression independent
of x cannot be equal to x for both choices. This suffices for the
contradictions. The actual paths are read from syntax.

The rings imply that each word uses only prefix slots, and all
three use the same set of prefix positions. In the next two
steps write V′ for a second channel distinct from U.

* In Wᵤ suppose a slot of an allocation internal to that word is
  used on the path. Choose the deepest such allocation. In Ring U
  to V′ its restart kills its own U slot. With older slot values
  fixed, the composition Q to the first use of its slot in its
  callback is independent of the word input. Deeper calls can be
  skipped since their own slots are unused and they ignore their
  incoming arguments. Thus the restart returns Q(b) and the
  initial call returns Q(Q(b)). Its own V′ slot is absent from the
  path. Independence propagates outward through unary applications
  and equality of callbacks. Changing the reader base x to b now
  preserves the output. Indeed at the reader Wᵤ gives the same value
  with fixed prefix slots, Wᵥ′ agrees on that value, and a backwards
  induction through the prefix preserves equality of entire callbacks.
  The changed expression has no x and cannot return it.
* With internal sites skipped, the composed V′ and U words start
  with identities on V′. Each U slot restarts its own prefix
  callback. If that site's V′ occurs, the first such use in the
  restarted V′ word returns the saved remainder of U. All the other
  V′ slots are identities there. Suppose a first missing site j
  occurs in U. All preceding U operations return their saved
  remainders, so the missing site is reached. Its restart passes
  through V′ unchanged since the deposit at j is absent from V′.
  The restarted U still goes through the earlier, covered sites.
  Each of their restarts supplies its deposit at a present V′
  position, with no competing visible deposit. Returning the saved
  argument always resumes in its original environment. Thus the
  restarted U reaches j again, now with its slot Z, and fails.
  This proves inclusion. The opposite ring proves the reverse.

Keep the common support, called the active sites. Use their prefix
order for allocation order. Use the order of first appearances in V
for the second order. A nonempty or label occurrence test gives
the V slot `K x` at the selected labels and I elsewhere, with
outside reader `V b`.

## 4. Extract the backward lists

For each port a use two guard rows on two different channels U.
In both rows supply fₐ = L. On U supply `λu. pₐ u b`. Use reader
g Wᵤ. An active position i occurs in each such word. Its supplied
U slot must be identity. Indeed the prefix is instantiated outside
the fresh variable tested by g. In a composition of unary operations
independent of that variable, a nonidentity in long form has a
fixed other head. The composition can return the variable only
if each is identity. Internal allocations in the word cannot
intervene since none of their slots is used. Thus the incoming
argument `pᵢₐ = λz z′. e` at i, after the prefix assignment,
satisfies `pᵢₐ z b = z` in both rows.

Follow one path in the original long body e. At an allocation
enter the callback body. At fₐ take the first argument. The path
must end in z. A different binary port gives b, and a unary
slot gives b in at least one of the two rows. A reader gives g
and an external name keeps its own rigid head. Finally z′ would
give b. These facts apply also at allocations internal to e.
Up to the first excluded head both rows follow exactly this path,
so they really do exclude it. The guards impose no restriction on
the unchosen children of binary heads.

One further row for port a makes the path into an actual list of
earlier active sites. Give out I on T, `λu. pₐ u b` on V, and
the following binary operation on port a.

```text
λu v. restart the current callback with K u on T and defaults elsewhere
```

Use the outside reader `T (V x)`. The displayed row is
a ring for the **concatenated selector paths**.

First suppose one of the active selectors uses an fₐ bound by
an allocation internal to e on its path. The argument from section
3 applies to the deepest such allocation on that path. At its restart its own
fₐ is D. No T or V slot occurs on the selector path, and only
the first argument is used when triggering any fₐ. The last
internal call therefore gives Q(Q(b)) for fixed older slots.
Its result does not depend on z. Here Q is the composition of
the first-argument operations up to that first use. Deeper
allocations are skipped, since the only slots they could use
here to inspect their own incoming arguments are V slots, absent
from the path. More formally the result holds for any fixed older binary
operations which ignore their second inputs, by induction back
along the path. For a preceding allocation it holds on its
callback for all such assignments, including its restart with D.
The ordinary fₐ it supplies is determined by this restart, so the
ordinary call also agrees. No unused second branch can affect the
result.

Consequently V, which uses this position, ignores its input.
The outside result could not depend on the base x. To justify
this comparison through the whole prefix, keep the earlier binary
operations equal and ignoring their second input. Keep earlier
unary slots equal as well. Incoming selectors at all active sites
have paths as just proved, contain no reader on those paths, and
are independent of which reader base is used. Even before removing
internal fₐ uses, evaluating such a selector on fixed inputs
agrees by induction along its path. At an internal allocation
compare the callback with D and any fixed T deposit first, then
with the resulting ordinary first-argument operation. Its other
supplies are not inspected. Their values on a
first input with second input b agree in the two runs. Only
active V slots can be used. An inactive V slot need not agree,
since it occurs on no word or selector path. At an allocation
first compare the restarted callback on equal arguments, with
dead binary operations and a fixed T deposit. This gives equal
ordinary fₐ operations. Compare the ordinary callback next.
Backward induction proves equality for the two full runs, which
is impossible when replacing x by b. This excludes internal fₐ
uses.

Now the V word in this row is just the concatenation of the
selector paths, using only prefix fₐ's as first-argument operations.
A use of such an fₐ from a prefix site outside the common support
would be a missing deposit in T. Choose the first such use in the
concatenation. As in section 3 the earlier triggers return their
saved arguments, but on the restart at the missing site this
very binary operation is D. The V slot of that site is absent
from V and all other V slots again implement the same lists,
now on the new assignments. Thus the same first missing use
returns b. This contradiction leaves only earlier active sites.
Take the resulting list, in occurrence order and including repeats,
as P(i,a).

**Scope of readout.** For any further row entering the callback
directly, at the ordinary call or at a restart, the word paths use
just the assigned prefix operations. The same holds for a selector
path when the fₐ's use only their first argument. All allocations
internal to those paths can now be omitted, since none of their own
bound variables is inspected on the path. This conclusion follows
by substitution along the path. It permits arbitrary incoming
arguments, internal allocations, and unused subterms containing
the reader. It gives no rule for a changed second branch.

For a letter restriction at a port, use V slots `λu. pₐ u b` at
the designated receiver letters and I elsewhere. Supply fₐ = L at
allowed senders and D elsewhere. With reader g V this excludes
every forbidden reference. For nonemptiness at a port use
`λu. pₐ b u` at the designated receiver letters and I elsewhere,
with fₐ = R₂ everywhere and reader g V. An empty list already
forces first projection by the path description, so its V slot
would give b. This test uses only that implication. It does not
assume what a nonempty list does on R₂ for an arbitrary solution.

## 5. Testing every distinguished position

For one test of section 1 let + and − mean the unary constants
returning a saved u and b respectively. Skip means I.
To read a list of ports at position i, compose in written order
the operations `λz. pₐ z b` at its entries, first on the outside.
The empty composition is I.

* At an ordinary call give fₐ the binary operation that applies
  the composition for G(l,a) to its first argument and ignores
  the second. Give V the composition for B(l) and T the identity.
* Give H the identity outside the selected letters. At a selected
  letter supply `λu. restart`. The restart gives V and the fₐ's
  the operations from the distinguished instructions, still
  ignoring second arguments. Give T the constant for the default
  and H the dead operation Z.
* Use the outside reader `V (T (H x))`.

Initially all fₐ and V actions on the recorded lists pass their
argument, by induction on allocation order. Thus the H word is
reached. A trigger at d saves the remainder u of this H word and
re-enters the suffix with the specified changes. Earlier sites
cannot have referred to d, so holding their bindings fixed is
correct. Later sites are evaluated anew, with the changed bindings
on just this one position. The readout in section 4 and induction
on position now identify the first non-passing instruction in V
with the first sign in the graph computation. A + returns u,
a − returns b. If no sign occurs the T word definitely encounters
d and returns the specified default. This is why a separate T
channel is useful. The computation stops before it can run H a
second time under the change.

A successful return of u resumes the original unmarked computation.
Consequently H passes exactly if every tested d passes. Repetitions
in H are harmless. An entire V body that passes can also be
repeated without effect. Hence considering just first occurrences
in V implements the stated total order.

## 6. Converse

From any finite model print a prefix in allocation order with
one call per vertex. For its incoming selector at a use the fold

```text
pᵢₐ z z′ = fⱼ₁ₐ (fⱼ₂ₐ (... (fⱼₜₐ z z′) ... ) z′) z′
              where P(i,a) = [j₁,...,jₜ].
```

For the empty list use z. All references are in scope. At the
reader compose the V slots in order V, and the T and H slots in
allocation order. Each word ends in its own variable. With an
empty model there are no allocations and the words are identities.

These pure terms pass the prefix, word, ring and guard rows.
In the ring on selector paths every mentioned fₐ has its T
deposit, so it returns exactly the saved remainder. Under the
second-projection test a nonempty fold returns z′. The preceding
calculations give precisely the requested label and graph tests.
The construction of the equation from the specification is finite
and effective without knowing any model size. This proves the
claimed equivalence.

## 7. What can be compared

Write Fₐ(d) for the first position in V whose a-list contains d.
The following tests work for any chosen source letters.

* To require Fₐ(d) to exist, use B = [a] at all positions and
  empty G everywhere. Set output a at d to + and use default −.
* To require that **all** such recipients follow d in V, use the
  same lists, give the body at d sign + and output a sign −.
  It also passes when there is no recipient. Exchanging signs requires some
  recipient before d. A self-reference is impossible.
* Given existence for a and b, require Fₐ(d) ≤ Fᵦ(d) in V by
  B = [a,b], empty G, output a at d set to + and b to −.
  Reversing B but keeping the signs tests strict inequality.
  Two weak comparisons enforce equality. With equality known,
  giving [a,b] only to a prescribed set of recipient letters
  and [b,a] to the rest tests the letter of the common recipient.
* With B = [b] and G(l,b) = [a], a sign + at output a and default
  − require a path from d along an a edge then a b edge.
  Other lists are empty, other distinguished instructions ordinary.

For example, take vertices 0,1,2 in allocation order, with 0 the
only source letter. Apart from empty lists use
`P(1,a) = [0]` and `P(2,b) = [0,1]`. These are the first three
orders below. For the fourth row change the b edge 0→2
to 0→1, so `P(1,b) = [0]` and `P(2,b) = [1]`.

| V | All a recipients after 0 | First a ≤ first b | First a < first b | Path a then b |
|---|---|---|---|---|
| 012 | yes | yes | yes | yes |
| 102 | no | yes | yes | yes |
| 021 | yes | no | no | yes |
| 012 after change | yes | yes | no | yes |

A caution for composition. If a goes from 0 to both 1 and 2,
but b goes only from 2 to 3, then in order 0123 there is an
a-then-b path. The first a recipient 1 has no b recipient.
Thus a test of existence of a path need not follow first
recipients. An argument needing composition of these functions
must address this issue.

## 8. Bounded checks and status

From the repository root, with Python 3.9.6 and no packages, run

```sh
python3 -B experiments/closed_children_overnight/j_five/graph.py
```

[The code](graph.py) uses two letters and two ports. It computes
the table above and compares each entry with two evaluations of
the typed row. Separately it checks seven printed models, including
the empty model, with 91 graph queries (41 true and 50 false)
and seven positive products. On two additional terms a selector
references either a dormant prefix site or an allocation inside
the selector. Both pass the guards and fail the intended selector
ring. This gives 263 row comparisons plus the 16 table entries.
The tests use the [long normalizer](../check.py) and
[finite interpretation](crossing.py). The tests do not search
arbitrary witnesses. In particular the unrestricted converse
depends on the argument above. No Lean check or independent review
is claimed.

[With empty G lists there is a stopping rule](flat.md).
[One common recursive traversal](traversal.md) also admits a
stopping rule by first visits to the gaps in the lists. Two
traversals obstruct that particular subsequence proof.
[Three length measurements](clock.md) synchronize two
maxima along the same tile path if a separate clock condition
holds. Six clock positions refute the version without that
condition. The next question is whether a finite computation can be forced
despite the freedom to repeat a vertex or to choose several
recipients, possibly using additional rows at the same types.
