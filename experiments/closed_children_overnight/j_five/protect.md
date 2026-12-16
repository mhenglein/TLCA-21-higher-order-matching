# When one input prevents another from recovering

**Ordinary results for review at order five.** We seek a
computable bound on the number of simultaneous local returns at
`J = λg.g (λx.x)`. The [test on a single operation](gates.md)
can fail even with just two inside inputs. Here is a different
test, using **the starting words as well as the operations**.
It can exclude arbitrarily long calculations at once.

* Section 2 gives a finite necessary test with no restriction
  on the inside inputs. It forgets the order of old names.
* Section 3 identifies inputs that must transmit all the way
  back to the root, even though some unary term can supply a
  hit there.
* Section 4 gives a decision with **any** number of such inputs
  and opposing orders at a stop. It includes the obstruction
  from [the earlier test](gates.md#7-a-limit-of-the-local-test).
* Sections 5–6 give examples, including a separate direct
  impossibility proof, and a sharp limit on forgetting order.

The general bound remains open in this draft. These arguments
do not rely on a stopping theorem for unrestricted matching.

## 1. Exact search used here

Use [the two levels](rows.md#1-terms-and-levels) and
[reverse search](insertion.md#1-input-and-meaning-of-a-state).
There is one atom o of order one, arrow order
`max(1+domain order,range order)`, αβη equality, long normal
forms and simultaneous capture-free substitution. The target
has order four. An unknown of order at most five has global
parameters of order at most four. Fix one prepared list for
one unknown. On q ≥ 1 before inputs demand `g I`. Replace
`g : (o → o) → o` by `λu.b` and normalize. Assume this gives
one common tuple d. On the r inside inputs in T demand the
fresh ground pin p. Allow a spare b. As usual reject if the
inside tests alone fail, and otherwise use their answer to
implement h, given b at d and p on T. Actual solutions cannot
mention g or p. Use `S = o → o`, identity I and constants H,Z
returning p,b respectively.

Here are the parts of the reverse search we need.

1. Take the [finite list of starting descriptions](source.md#2-bound-the-argument-trees-independently-of-k)
   and the [finite operations](insertion.md#2-a-finite-set-of-operations).
   On each input t a state is a word of unary gap names and
   an endpoint b or p. The name stands for the same syntax
   everywhere. Keep first occurrences in each word. A name
   can be split into consecutive copies everywhere, deleted
   everywhere or identified with another by a common filling.
   It suffices to use the actual search with no identifications.
   Add a common gap at the front of each state, including
   the starting one. For r=0 just check existence of a start.
2. Each operation E has fresh gaps w and k indices.
   At d with w all I it transmits the continuation
   `C : Sᵏ → o` as `C I ... I`, an open equality. On t we
   have a table on reduced words ρ of its indices, computed by
   giving it `C = λv₁ ... vₖ.ρ(v) z`. The result is a reduced
   word on w ending at b,p or the fresh variable z.
   Insert a string of indices in each old name with fresh
   pieces before, between and after them. Make the same
   insertion wherever the name is read. Use the
   [prefix scan](insertion.md#3-read-an-operation-by-a-finite-table).
   A track is the word for one input. Copy its old pieces.
   At the empty prefix and after each new index output the
   table word and stop if its end is b or p. If there is no
   stop, keep the old endpoint. Reduce the output as usual.
3. Permit live operations using the actual inside supplies
   and dark operations with p replaced by b **in E only**.
   A dark stop can only give b. At most r live operations
   suffice by [marking](insertion.md#mark-at-most-r-steps).
   Alternatively allow arbitrarily many live operations.
   Their restoration cannot hurt. Either convention works
   for the necessary tests below.
4. At the end fill the remaining gaps by
   [unary expressions from Γ](insertion.md#free-unary-operations)
   over globals, b and h, identity on d. Include I and
   close the finite vectors on T under composition. One
   witness for each feasible positive prescription suffices,
   since improving an entry from Z to I or from either to H
   can only help. Each filled word must give p. Call this a
   successful run. In particular the first nonidentity on
   a word, if any, must be H.

All these reductions are on existence, including expansion
and implementation of the extra operations. Local substitutions
are uniform across copies and inputs. No restriction on the use
of a bound variable is implicit here.

## 2. Forget the order of old names

The support of a name is the nonempty set of inputs reading it.
Store the endpoints, the **set** B of current supports, and if
used the remaining allowance for live operations. Ignore
multiplicity and order. Use the following finite graph, starting
with the actual B of each start. Every B includes T.

For one operation choose a reduced index word ρₜ on each
track. This is the full order of first readings, *without*
truncation at a stop. For each index i require

```text
{ t | i occurs in ρₜ } is a union of members of B .          (1)
```

The empty union is allowed. Scan these prefixes with the
operation tables. Let D be the set of tracks stopping, and
update their endpoints by the stops. Keep the others. Form the
next B by taking the union of the following lists of supports.

* Include T and the actual nonempty supports of the fresh w's
  read in these scans.
* For each S in B include **all** nonempty S′ with
  `S \ D ⊆ S′ ⊆ S`.

Occasionally we need only the final table at ρₜ to compute
the fresh supports. Scanning all prefixes avoids any assumption
about how the table was printed.

Accept a vertex when there is a set A of inputs containing
all the b endpoints with the following property. For each t
in A there are S in B containing t and γ in Γ with

```text
γₜ = H     and     γₛ ≠ Z for all s in S \ A .                (2)
```

**Proposition.** If no accepting vertex is reachable, that
start has no solution by this search. Satisfying the test
alone gives no conclusion. For fixed live allowance r there
are at most `(r+1) 2^r 2^(2^r−1)` vertices.

Indeed maintain inclusion of actual supports in the recorded
set. The choices in an actual step satisfy (1), by taking
the union of supports into which i was inserted. Each
surviving old piece from S is still read on **every**
nonstopping track in S. Its support can lose only stopping
tracks. The w supports and endpoints are computed exactly
for the chosen words by the scan lemma. The inclusion follows.
At termination take A to consist of the tracks ending their
evaluation on a first H. On every other track all read
entries are I. The name giving this H and its filling witness
(2). This proves necessity.

For clarity, (1) is exact for the following relaxation of
index placement alone. Allow as many copies of each support
as desired, in independent orders on its tracks. For each
index make a distinct copy for each support used in its union.
On each track order the copies by blocks in its prescribed
index order, resolving ties arbitrarily. This realizes ρₜ.
Likewise (2) is exact for independent orders in the final
filling alone. Make a separate copy for each chosen γ and
put that copy first on its own t. On tracks outside A only
I and H can be seen, and their endpoints are p. Neither
claim supplies consistent orders across successive steps.

## 3. Inputs forced to transmit

Here is a useful inductive proof of a negative answer. Call s
**protected** for a start if in every successful run it

* has start endpoint p,
* never stops in a scan, and
* reads only I in the terminal filling.

An input with no γ giving H there is protected. A stop at p
would give such a unary term by the probe of that step with
every w fixed to I. This is identity at d by open transmission.
A dark stop cannot be at p. Without a p stop or an H at the
end the assertion follows. In particular a b start there
rejects the item.

Now let P be any set already proved protected. Fix t outside
P. Seek an upward closed family F of subsets of P, with the
following properties.

1. P belongs to F. For every S in F no γ gives H on t and
   avoids Z on all of S.
2. For every starting name read on t, its readers in P form
   a member of F.
3. Test each possible operation on arbitrary reduced index words
   on P and t. Use the full words before the stops. Test only
   cases with no stops on P, and where for each index occurring
   on t the set of inputs in P with that index belongs to F.
   Require no stop at p on t. For every fresh w emitted on t,
   including at a stop, its readers in P must form a member of F.

Compute the least candidate by starting with P and the sets
required by 2, and closing upwards. Whenever the premises in
3 hold, add all required output sets and their supersets.
Reject the certificate on seeing a forbidden p stop or failure
of 1. Otherwise saturation gives F. This is finite and exact
for the stated test since every addition is forced.

**Extension.** If such an F exists, t is protected too.

Fix a successful run. Maintain condition 2 in each state.
The common front has reader set P among the protected tracks.
Every index read on t occurs in some old gap on t, hence its
full set of readers in P includes the readers of that gap in
P. By upward closure the premise of 3 holds. No track in P
stops. Thus **every piece** retained on t is still read by
all the old readers in P. Fresh w's satisfy the same invariant
by 3. This also covers a step cutting off most of the t word.

At the final filling a first H on t would have to give Z on
some protected reader, impossible. Therefore every letter
read on t gives I, and the endpoint must be p. There is no
stop at p in this run by 3, so the endpoint was p from the
start and t never stopped. This proves the extension.

Use any chain of extensions. Rejection when a protected
endpoint is b also works on the graph of section 2.
In that graph use (2) in place of
the first H argument. The initial protected inputs cannot
belong to A. Each further protected input likewise cannot
belong to A given the earlier exclusions. Nonstopping readers
are never lost in the graph either.

### A finite decision criterion

Suppose a start has certified P. For each remaining input t
with start endpoint b, try section 3. If it succeeds reject.
Alternatively find a starting name read on t and a γ with
H on t and **no Z anywhere on the support of the name**.
If this works for every such t, and every protected endpoint
is p, accept. Concatenate the chosen operations for a common
name in any order. Every name read contributes I or H, and
every b endpoint sees H. There is no conflict. Put I in the
remaining names. Thus neither test requires any bound as input.
When the alternatives exhaust all starts this decides the list.
The tests can be used with arbitrary operation tables.

For example, for each t one can precompute an upward closed F
satisfying 1 and 3. Suppose that for every set S of readers in
P outside F there is a γ giving H on t and avoiding Z on S
and on **all** inputs outside P. Then any set of starting
names either satisfies 2 or directly provides a witness on t.
This is a sufficient test, without any order condition. Both
the family of sets and its complement are finite.

## 4. A decision with many inputs and opposite readings

Here is an application where the local reproduction test can
fail. Use disjoint sets P and R of inside inputs. Choose a
map `s : R → P`, allowing the same s for many t. Use any number
of the following globals.

* Put `C = S → S → o`. Each `y : S → C → o` has value D
  at d. Use the following supplies on inside inputs.
  On P choose D or Q. On R choose D, Q or A. Allow A on t
  only with Q on s(t), for that y. The choices at distinct
  y's may differ. Write `K z = λx.z`.

```text
D f c = c f I
Q f c = c Z (λx.c f I)
A f c = c (λx.c I (K (f b))) Z .
```

* Give each t in R a unary global vₜ with I at d, H on t,
  Z on s(t), and I everywhere else. It is enough that such
  a vector is available as a unary implementation.
* Allow arbitrary globals of order at most four with
  **constant b** at d. At the actual before inputs they may
  provide the surviving g. Their inside entries are unrestricted.
  The spare b and h have the usual entries.

For simplicity in the proof take the vₜ as the only additional
globals besides the two displayed classes. If obtained by
implementations, require the underlying globals to be from
those classes. S, C, the y type and its abstraction in the
unknown have orders 2,3,4 and 5 respectively. These are
genuine order-five instances as soon as there is a y.

**Theorem.** After the inside test and the starting enumeration,
an answer exists exactly when some start satisfies

1. every endpoint on P is p, and
2. for each t in R with endpoint b, some name read on t is
   absent from s(t).

In this case there is a solution [with the source first](joint.md#1-exact-question).
There is no hypothesis on how different arguments at the
source can be read, or on agreement of before requests beyond
the common erasure. The theorem gives a computable bound on
simultaneous local returns for this family.

**Unary restrictions.** No member of Γ can give H on P.
On denotable inside arguments Q is below D. For the empty
callback word they agree, for words starting in 1 the Q
result is b and for words starting in 2 it is `c f I`.
Here and below write the word of c with its two formal
arguments free, retaining first occurrences. Improve every Q
on a fixed input in P to D and every Z of a unary vₜ to I.
After erasing p, this improved input dominates d. In particular
the other globals on d give only b. A unary expression equal
to I on d must still be I on the improved erasure by
monotonicity. A constant there cannot dominate I since p has
been erased from the supplies. It is I also before erasing p
since a constant erases to a constant. Hence the original
entry could not be H.

Fix t in R and put u = s(t). If γ gives H on t, it gives Z
on u. Use the [inside relation](joint.md#3-a-relation-excluding-every-first-order-split)
on d,t,u excluding the triple of three hits, lifted at arrows
on denotable arguments. Each unary global triple has a Z
or consists entirely of I. The other globals constantly b
at d automatically preserve the relation. A triple of D's
preserves it, as do triples with individual
entries decreased from D to Q by monotonicity of success. For D,A,Q apply the related
callbacks. Their first arguments have Z on u, and their second
arguments have Z on t. Thus both triples of arguments are
related regardless of re-entry. If a unary expression gave
I,H and a nonmiss, applying it to (p,b,p) would violate the
relation.

**Which operations are needed.** Use the
[reduced list](dense.md#9-a-family-of-order-five-inputs)
with m=2 and exponents (1,0). Here are the details relevant to
this use. Start with the ordinary source list. A preceding
head constantly b at d cannot transmit. A first-order head
or a continuation into the f argument leaves no new unary.
A continuation into c with f equal to Z at d keeps only the
second variable, replacing f and the first variable by
`K h`, since they were Z before and the new value is greatest
inside. All operations with zero or one index can be removed
by [the word construction](blocks.md#zero-new-inputs) and
[the two probes](probes.md#3-the-two-probes). Use these
arguments on the **actual** operations before any marking.
They dominate the original on all assignments to the older
variables and all denotable continuations. Removing such a
step therefore only introduces words in older names and Γ,
plus the common front gap. No assumption about a bound on
live operations is needed here.

With f equal to I at d use that same word construction for
the unary argument f. The only remaining operations are

```text
E = y w C .
```

No inside supply in this table mentions p. The before test
and arbitrary uses of these globals inside arguments are
covered by the reduced-list argument. The exponents matter
when dropping the one slot in the Z case.

**Necessity.** All of P is protected. On a fixed t with
all its starting names also read on u, take F to be the
sets containing u. Here is the whole table, indices numbered
from one and z the continuation endpoint.

| ρ | D | Q | A |
|---|---|---|---|
| empty | z | z | z |
| 1 | w z | b | z |
| 2 | z | z | b |
| 12 | w z | b | w b |
| 21 | w z | w z | b |

A first reading of w on t requires index 1. The same index
occurs on u. On a nonstopping scan on u this forces a
reading of w, whether the supply is D or Q. No stop gives
p on t. Section 3 now protects t, proving both conditions.

**Sufficiency.** For every b endpoint on R put the
corresponding vₜ into a name witnessing 2. Concatenate
choices for a shared name in any order. Fill other names by I.
No track can read a Z from any such choice by the condition
on u. Every bad endpoint gets H, and good endpoints remain
good. All choices are identity at d. This prints a solution
by the starting construction alone.

Thus the same finite starting test gives both directions.
As in [the original bound argument](source.md#bound-in-the-original-rules)
one can compute a bound in the unmodified row rules. On a
negative answer take zero. On a positive answer implement the
chosen fillings and h, restore actual supplies, normalize and
read off the finite derivation from the syntax. Use the usual
inhabitation test and replace the spare when pure terms are
required. For a nested equation take the finite choices of
[prepared lists](rows.md#3-removing-nesting-from-the-input)
and apply this conclusion only when the needed lists are
covered.

## 5. A negative and a positive input

Use one y as above and `e : C`, v of type S and a ground
parameter h given b before and p inside. This last parameter
supplies the inside-only solution, so rejection cannot be
at that check. The three inputs are as follows.

| Input | y | e u w | v |
|---|---|---|---|
| q | D | `g (λx.u (w x))` | I |
| t | A | `u (w b)` | H |
| s | Q | `w (u p)` | Z |

**Negative.** There is no solution. By section 4 it suffices
to exclude a source-first solution. Only e supplies g.
A unary prefix passing before must be I on s since it cannot
be H there and must transmit the final p. Thus it must also
be I on t by the triple argument. On d both arguments to
the source must be I to return the fresh variable under g.
They use the dark globals before. On s they both have to be
I for the same reason as the prefix. So neither can be H on
t, making the b endpoint impossible.

**Positive.** Replace the last entry for e by `w p`, leaving
the others fixed. Now `λy e v h.e v I` works. This is one
name read only on t. The local test of reproducing a step
at arbitrary positions sees the same opposing A,Q orders in
the two tables, as in [the example with both endpoints good](gates.md#7-a-limit-of-the-local-test).
It is the use of the source information that matters here.

### A direct check independent of the search

Here is a second impossibility proof of the negative. It uses
only the [two-level semantics](rows.md#1-terms-and-levels)
and logical relations. It also suggests a separate finite test
for arbitrary supplied tuples, including different erasures.

At the root take the coordinates q,t,s. At ground type
exclude the tuple of three hits, a hit meaning `g I` on q
and p elsewhere. At two child tests use d,t,s and d,s
respectively. These are purely inside tests. At each child
exclude all simultaneous hits at ground type. Lift at each
child separately by requiring related outputs on all related
tuples of denotable arguments. At the root require related
outputs on all root-related arguments, and require the shifted
tuple at the type in question to be related at **both**
children. Shift q to d and project as specified. At ground
type this last condition is automatic as every before term
misses inside.

These requirements give the fundamental property. A common
expression over related variables and the spare has related
results. Prove it first at the children by term induction.
At the root an application uses the root arrow condition.
Abstraction uses the induction hypothesis with each related
input, and its two shifted obligations follow from the child
property on the shifted environment. Substitution commutes
with shifting to the inside observations and with taking
the indicated coordinates. Equivalently erase g from the q
entries in the child calculation. On its own this is a
computable refutation test for supplies through order four
by the [finite lists of denotable arguments](rows.md#2-computing-the-finite-data).
We need no enumeration of the unknown at order five.

Here are all the obligations for the table above. At each
child the y triple D,A,Q preserves relatedness by section 4.
On the pair D,Q use Q ≤ D and the related arguments f and I.
The e entry on d is constantly b. The v and h entries work
directly. At a unary type a root tuple has a Z or consists
entirely of I, and additionally if the q entry is I the s
entry cannot be H. These are exactly the conditions. Indeed
without a Z a constant hit could complete the tuple on an
input missing only in that coordinate. The pair condition at
the child accounts for the extra restriction. A before unary
constant hit shifts to Z. The symbol H at q in the following
proof means the before constant hit.

At the root the entries v,h satisfy the requirements. For e
to hit at q both argument entries there must be I. Hence on s
they cannot be H, and for a hit there they must both be I.
The two unary triples then exclude H on t. This contradicts
a simultaneous hit at e.

It remains to check y at the root. Suppose y hits everywhere
on related arguments f,c. Write `c_q,c_t,c_s` for the callbacks.
In particular

```text
c_q(f_q,I),    c_t(H,Z),    c_s(f_s,I),    c_s(Z,H)
```

all hit, by the two definitions, monotonicity inside and
Q ≤ D. We reach a contradiction by giving the callbacks two
root-related triples on which they all hit.

* If `c_q(Z,I)` hits, use `(Z,H,H)` and `(I,Z,I)`.
* Otherwise, if `f_q = H`, then `c_q(H,H)` hits. To see
  this, normalize the before callback with its arguments
  free. Its outer word of unary arguments ends in b or a
  g head. If the word never reads the first argument, the
  change from H to Z cannot affect a hit under g, since both
  shift to Z. Thus the outer word must read the first
  argument. Giving both arguments H hits immediately.
  Use `(H,H,Z)` and `(H,Z,H)`. These are related also
  after the shift on q.
* The only remaining case has `f_q = I`. Then `f_s ≠ H`.
  If `f_t = H`, relatedness gives `f_s = Z`. Use `(I,H,Z)`
  and `(I,Z,I)`.
* If `f_q = I` and `f_t ≠ H`, then `c_t(I,I)` hits. Indeed
  A uses first argument `K (c_t I Z)` and second Z since
  `f_t b = b`. A hit requires an empty word ending in p,
  or a first letter 1 and `c_t I Z` hitting. Both imply the
  assertion. Also `c_s(I,I)` hits since `f_s ≠ H`. Use I
  at all coordinates of both arguments.

Every alternative contradicts root relatedness of c. This
proves the direct obstruction. No constraint on the use of
any variable or on the form of a proposed body was made.

## 6. Why forgetting order is only a necessary test

Use the [two inside inputs of the earlier example](joint.md#4-three-starting-requests)
with an explicit ground h again. Now y has type `C → o`,
e has type C. Use these supplies.

| Input | y c | e u w |
|---|---|---|
| q | `c I I` | `g (λx.u (w x))` |
| t | `c H Z` | `u (w b)` |
| s | `c (λx.c Z (K x)) I` | `u (w p)` |

The start `e a c` with unary gaps a,c passes before. The
words on t,s both read ac, ending at b,p respectively.
Use the operation `y C′` with two indices. The graph can
choose 12 on t and 21 on s. Each index uses the full support.
On t this gives a stop at p. On s the second argument I
passes, and the first argument applied to z returns
`C′ Z (K z) = z` on this 21 probe. Thus both endpoints
are good after just one operation.

**There is no solution.** Only e can be the marked source.
Use its actual before supply there and d elsewhere before,
as in [the common source argument](source.md#1-setting-and-route).
At just that site replace its supply on all three inputs by

```text
λu w.u (w z)
```

with a fresh ground hole z. With the other supplies dark
before, the result must be z. More explicitly, abstract the
term at the source over the older unary variables as in the
[transmission representation](source.md#1-setting-and-route).
On their identity entries at d the two arguments to e must
both be identity. The replacement therefore returns z there.
The surrounding part transmits it by the open transmission
property. Inside, z=b on t and z=p on s still give p.
This would implement a unary expression identity at d
returning H on t and a nonmiss on s. It contradicts the
[triple relation for these y supplies](joint.md#4-three-starting-requests),
unchanged by h.

Change just the s entry of e to `w (u p)`. Now
`λy e h.y e` works. The two starting descriptions above
have the same endpoints and supports in both examples.
It is the order needed for that first step that was lost.
The negative instance can also be rejected at that start
by the [prefix test](source.md#necessary).

## 7. Checks and limit

Run `python3 -B protect.py` in this directory. The
[bounded check](protect.py) uses Python 3.9.6 and the local
typed terms. It compares 2,400 actual insertions (seed 23056,
one to four inputs, three old names plus the common front,
two indices) to the upper bound in section 2. Of these,
1,140 have strictly fewer supports than the estimate. All 54
eligible pairs of table readings in section 4 preserve the
invariant. The graph gives the stated answers on all 16
two-input families of supports and endpoints with those
operations. It accepts the false positive of section 6.

For the direct proof, enumerate the ten inside callback
values at C, and 25 before descriptions. The latter consist
of five reduced outer words ending in b or in a g test on
any subset of the two arguments. In a hit beneath g the
word must transmit the fresh variable through every argument
used. Its order there does not matter. All other bodies under
g give the always failing alternative. Shifting retains just
the outer word ending in b. The checks for y cover 13,528
related argument pairs at the root and 234 and 7,180 at the
children. The program also checks twelve typed rows by two
evaluators and four packed J products by normalization.
These are checks of examples, not a formal proof.

The unresolved step for arbitrary tables is to retain the
order information needed for later placements without storing
all the words. Even if the support test says yes and the
first placement is consistent, one still needs a common
layout through the whole calculation.
