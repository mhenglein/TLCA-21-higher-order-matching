# A failed test of an address cannot repeat

**Order five at J. Ordinary proof for review.** This is the
counting argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
A local test asks whether the current slot is on the way
to g, and if so which arm it uses. A failure determines
a small record. On a continuation through the original
body one can never charge the **same record** again.

For binary slots and q initial requests, `5^q` bounds
the number of charged calls on a path with no loss of
before requests. In this count an uncharged call can
still bind a whole block. The proof does **not** start
by restricting these uncharged calls to one direction
per input. This matters because a later test needs
actual earlier assignments. See [the split](path_split.md)
and [the second pass](two_pass.md) for the application
to the return bound.

## 1. Terms at a cut

Use [packing and the prefix](uniform.md) or just the
following setting. The atom o has order one and
`ord(A → B) = max(1 + ord(A), ord(B))`. Terms are simply
typed with capture-free substitution and αβη equality.
Take long normal forms. Use different fresh names under
different binders. Let

```text
Bₙ = oⁿ → o             n ≥ 1, powers list arguments
I = λv:o.v              g : (o → o) → o
J = λg.g I              C = Bₙ₁ → … → Bₙₘ → o .
```

At one or more slots C has order three, as does g.
J and the parameter `Y : C → o` have order four. A
witness abstracting over Y has order five. With packing
there are just binary slots. We also allow unary slots
in an edited callback. The result below about the
query works for arbitrary finite positive arities.

There are q root indices after preparation. At each
index t, before inputs to the globals use b and g.
The required answer is `g I`. On an inside row use the
**same** tuple with g erased to `λw.b`, called the dark
tuple, and ask for p. In particular the global tuple
has **no p**. Initial inside requirements can first
be turned into before ones as in
[the spare argument](uniform.md#1-scope-and-the-spare).
Keep the root index even on inside descendants of a
request that has ceased to be active.

At the cut we have some older local variables, all of
types Bₙ. The number of them is arbitrary. Before
there is one row for each active t. Each older slot
there is a projection or D, the constant b. Inside
there may be any finite number of rows per t, with
the additional possibility H, the constant p. These
are the two levels of [the comparison](rows.md#1-terms-and-levels).
The term may use the globals, b and the available
variables. It cannot mention g or p.

Consider a written callback `M : C`. Its slots are
fresh. Specialize M on a row with just its own slots
free. Inside take the resulting tree on slots and
b,p. Before erase g in the result, obtaining the
tree on slots and b. We can equivalently use the
dark globals for this latter tree. Reduce a repeated
slot along a path by taking its earlier selected
child. The reduction on a path is valid since a
constant would have stopped at the first use.
An address is a particular position in this reduced
tree, not just a slot name.

For each active row we are given a quiet assignment δ
of projections and D at M's slots making `M δ = g I`
on its actual before data. In its tree this gives a
path ρ to the g, identified by a b leaf after erasure.
Use the same directions for repeats, also across g.
No information about the argument of g is needed in
the following test.

## 2. The query and a blocked family

Fix one branching slot s of arity n. Use an auxiliary
block F with the same types as the formal slots, and
ground holes `z_out,z₁,…,zₙ`. Seek one ground term
`Qₛ(F,z)` over these names, the globals, b and the
older variables. Test it inside, on the dark data
throughout. For **each** address of s on each row,
give F just the projections up to that address,
with D elsewhere, **including at s**.

* On an active row, if the position is on ρ and
  takes arm j there, give p to `zⱼ` only and b
  to the other holes. Otherwise give p to `z_out`
  only. Require p. With the holes free the query
  must therefore pick the specified hole. Call its
  label j or out.
* On an inside row, give p to **every** hole and
  require p. With the holes free the query can
  return p or pick any of the holes.

No requirement is made on that row for s if there
is no such position. When actually using the test
one can give F **more** than the specified vector.
A required hit persists by monotonicity. In
particular on a dark active assignment with F
still quiet the specified hole is still selected.
On an inside extension of the active test it may
also give p independently of that hole.

These are finite positive tests when M and the cut
are given. We need just an existence argument for
the count. Apply [the inside obstruction](cuts.md#2-a-finite-obstruction)
with the auxiliary slots and holes counted as locals.
The only globals in this argument are those of
the initial problem. In particular **place none of
the retained first-order blocks among the globals
for this argument**. Any padded ground constant
can be treated as a unary constant.

If the query fails, choose a nonempty blocked
sublist S of these test rows. Two properties will
be used.

1. At every local, including the older variables,
   F and the holes, either some row of S misses
   or all of S have one identical projection.
2. No expression on just the original globals,
   b and two ground holes selects one of the two
   holes everywhere on the represented dark tuples
   and takes both values among them.

For the second property a nonconstant selection
would be a binary column splitting S without a
miss. Equivalently one can prove existence of
such an S directly. If no sublist satisfies both
properties, on any nonempty sublist take a local
with no miss that discharges some rows or splits
by projection, or a global query splitting that
sublist. Recurse at the indicated projections on
strictly smaller sublists. This constructs a
term meeting all the tests.

Property 1 for the ground holes implies that
at least two **different** labels are prescribed
on active rows of S. With no active row any
hole works. If all active rows have the same
label, its hole works.

## 3. One common path

For each t occurring in S, specialize **only**
the original globals of M on its dark tuple.
Keep all older variables and all formal slots
free. The long body is a first-order tree on
these variables with b leaves. Write this
tree as Tₜ. Different t can give different trees.
A formal slot is identified with its corresponding
column of F in the following reading.

**Lemma.** On the rows of S there is a single
list

```text
(x₁,i₁), …, (xₖ,iₖ) ; s
```

of distinct variables up to and including s.
The projections of the rows at all x's are
the indicated ones. In each Tₜ, following
these choices, including at repeated reads,
leads to s. On every row of S this reaches
exactly the tested position of s. The list
may mix old variables and fresh slots.

**Proof.** In Tₜ follow the row, first on the
old variables, then at the formal slots as
specified by the address, or equivalently
by interleaving the two kinds of choices
in tree order. Each test row reaches s.
Before it does, every variable encountered
projects. Constants at earlier variables
would have cut off the address. Give s a
special mark. There can be no earlier query
of s on this route, since we reduced repeats
on a path of formal slots.

Suppose some common first choices have been
obtained. Substitute those literal projections
in M, applying its argument block with the
same convention. At every other local, old
or formal, put a constant returning a separate
ground name. This is a query on the **original**
globals with ground holes. On each row it
gives the name of the first as yet unspecified
variable. Such a variable exists, since the
reading still has to reach s. The name is
the same throughout S. Otherwise identifying
names with two holes would contradict property
2. If the variable is s we have finished.
Otherwise it projects everywhere on S, and
property 1 forces one common projection.
Continue. Repeated reads of a fixed variable
already take its fixed arm. Only finitely many
variables are present in M. This proves the lemma.

At each active t in S the label is thus unique.
The fresh slots in the list describe just one
position of s after specializing the older
variables on that active row. The label is out
when its path deviates from ρ. A disagreement
of labels at two different positions on a
single active row cannot survive blocking.

## 4. Keep the actual block on a failure

At this failed query descend into M with its
slots now actual variables. Give each active
index its old entries and δ. On every inside
row sent into M require that **M hits p on
that row**. This includes shifts from the
active rows. For example one can use every
positive inside assignment of M on each such
parent. Keep the actual entries on continuation,
also through later shifts. This uses the
[sparse rule](sparse.md) without deleting
an older hit on a later transfer.

The following property holds at every later
point descended in this way, before any change
of older entries. At each represented t, take
the variables present at this earlier cut
including the block just retained. The restriction
to these variables is either

* the old before assignment extended by δ,
  also when that assignment has since shifted
  inside, or
* one of the inside assignments making M hit p.

Indeed a later row is a descendant of one of
the rows just sent to M. This assertion refers
to the written M at the earlier cut. It is
unaffected by how large a later expression has
become. In particular a shift can occur at
**any** intermediate step.

Use the list of section 3 with the actual
variables of the retained block in place of
the formal columns. Form the following query
on these older entries alone.

```text
Rₖ₊₁ = s z₁ … zₙ
Rᵣ   = xᵣ (z_out, …, Rᵣ₊₁ at iᵣ, …, z_out)
R    = R₁ .
```

Here an application with a list means curried
application at the variable's own arity. The
term does not need to know an address in a
new callback. It ignores the new F completely.

**Lemma.** On every later inside descendant
at a represented t, R gives p or a hole.
On every surviving active index listed as
active in S, R selects the recorded hole.

**Proof.** On an old positive inside assignment,
until a difference from the path list, evaluation
of M follows the same route in Tₜ. A miss here,
including at s if reached, would give b. This
contradicts the old hit. A hit at any such
position gives p in R. A different projection
before s selects `z_out`. Otherwise s selects
a hole. Only first uses need be tested.

On the old quiet assignment, the same Tₜ is
the erasure of the before tree with older
variables and formal slots left free. A local
head still present in Tₜ was present before
erasure. Erasing a rigid g can only cut a
subtree to b. Consequently the before hit
also precludes any miss on the list up to
the first difference or through s if reached.
R therefore selects a hole. This reasoning
does **not** require that the old quiet test
hit after erasing g.

If t carried an active label, its older
variables on this list have the common
directions. If the formal path is on ρ,
δ follows it and selects the indicated j
at s. If the active label is out, δ must
deviate at some preceding formal slot.
Indeed without such a deviation the tree
would reach that very s on the way to g.
Thus R selects precisely the required hole.
The quiet entries are unchanged on shifting.

This proves both conclusions. It explains
the need to keep the preceding tests. Merely
reading the old s could meet D after an
earlier change of branch.

## 5. The count

For binary slots record one of five possibilities
at each initial index t.

* It is absent from S.
* It occurs there only inside.
* It has active label out, 1 or 2, respectively.
  It can have inside representatives too.

Nothing about the length, the address or the
older entries goes in the record. Nor do we
need the number of copies of a row or even the
identity of the binary slot. The two arms use
the same hole numbering at all such tests.

If another blocked S′ had this record on the
continuation, every row of S′ would have an
index represented in S. R would answer on
the inside tests of S′, since their holes
all have value p. On the active tests the
recorded label gives p too. This contradicts
blocking **on S′ itself**. Indeed R is just a
tree on local columns and holes. A constant
miss cannot be used at its root, and in the
absence of a miss all rows would have to
project to the same child. Continuing must
end at a ground column, each of which has
a miss. It would be incorrect to require R
to work on test rows outside S′.

Thus one may keep an unedited first-order
block on each such failure at cost at most
`5^q` on a stretch with unchanged active set.
Here unedited means passed to the child with
its full current types. The bound counts
the **charged** calls only. For arbitrary
arities bounded by a one may use `(a+3)^q`
by recording the arm number and sending each
extra old hole to `z_out` on reuse. This still
gives p on inside tests. Equivalently include
the arity in the record and sum `(n+3)^q`
over branching arities n.

### A small illustration

Suppose the common list is
`(u,1),(r,2),s`, binary at each place.
On active rows retaining the two projections
at u,r, the two directions of s can be needed
at different indices. Another index in the
record can have passed its old quiet test by
taking arm 1 at r and missing at s. It can
move inside **later**. Replay gives

```text
u (r z_out (s z₁ z₂)) z_out .
```

It returns `z_out` at that third assignment,
despite the miss at s. On a genuine earlier
inside test even H at u is enough. In contrast
a row with the old projections at u,r and
a miss at s cannot satisfy either old premise
in section 4.

This is an ordinary count, not a Lean result.
[Finite controls](path_query.py) test the
common path and replay separately. The count
alone does not limit how long the intervening
sequences of calls can be.
