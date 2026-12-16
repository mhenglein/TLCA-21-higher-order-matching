# Words with pointers to earlier positions

**Ordinary lemma for review.** We want to describe the
steps building a [word of blocks](centres.md#5-appending-a-block)
when several names appear at once. One name at a new block
may also be read at an **earlier** block. The reference to
the earlier block has an important direction. A second
construction can have that extra occurrence later, if an
independently available copy can supply the desired reading
earlier. This leads to the following comparison.

Let the alphabet be finite. Each letter has a fixed
nonnegative number d of fields. At position i, each
field points to a position strictly before i, or to 0,
the left boundary. Positions start at 1. An embedding
of u into v is a strictly increasing map f on positions.
Extend it by `f(0) = 0`. Require the same letters and,
for every field j at every i,

```text
f(pointer of u at i,j) ≤ pointer of v at f(i),j .       (1)
```

For example a position pointing one step back need
not map to a position pointing exactly one step back.
Its new pointer can point anywhere from the image of
the preceding position through the last skipped
position. It cannot point to a position strictly
**before** the image of that preceding position.

**Theorem.** This comparison is a well-quasi-order.
There are effective finite basis calculations for
positive tests, for appending letters with specified
earlier pointers, and for any finite sequence of
stages using such appends.

Section 1 proves the comparison theorem. Sections 2–4
give the effective statements, including the precise
meaning of positive tests. We use [Graham Higman's
lemma](https://doi.org/10.1112/plms/s3-2.1.326) as
the reference case without pointers. The proof with
pointers is given here. We make no priority claim.

## 1. The comparison theorem

Recall that a quasi-order is a reflexive and transitive
comparison. It is a well-quasi-order if every infinite
sequence has an increasing pair in index order, allowing
equality. A sequence without such a pair is bad. We use
finite products and finite disjoint unions of
well-quasi-orders. For products, first extract an infinite
nondecreasing subsequence for each factor in turn.
Such a subsequence exists by the infinite two-colour
theorem on pairs, colouring by whether the pair increases.
Equivalently, choose successive indices each seeing one
colour on an infinite remaining set, then take infinitely
many choices of the same colour. Badness excludes the
other colour.

### External references

Fix a maximum arity h. Give the letters of arity d
labels in a well-quasi-order Q_d. The arity must agree,
and labels may increase. Let E be **any** well-quasi-order
of external values. Each pointer can now be either an
earlier position in this word or a value in E. Compare
fields as follows.

* An internal position must map to an internal reference
  satisfying (1).
* An external value may increase in E, or be replaced by
  **any** internal reference.

These rules are reflexive and compose. Taking E a
singleton gives 0 in (1). The quantifier over E lets
us move a cut through a word without increasing the
arities of any letters.

**Earliest embedding.** Read u from the left. For each
letter choose the first available position in v after
the previous choice satisfying the comparisons with the
already mapped references. Whenever an embedding exists
this works and its values are pointwise least. Indeed,
if all earlier greedy values are at most those in some
embedding, at the next position the proposed image in
that embedding is still admissible. The bound in (1)
can only have become easier. This proves the assertion
by induction. The choices for a prefix are unchanged
by a longer source or by adding unused letters at the
end of the target.

### Induction and concatenation

Prove the generalized assertion for every E by
well-founded induction on the tuple of ranks of

```text
Q_h, Q_(h−1), ... , Q_0
```

in lexicographic order. The rank of Q here is the
ordinal rank at the root of the tree of finite bad
sequences, with extension by one element as children.
This tree is well founded. The rank of the suborder
`Q ∖ ↑a` is strictly smaller for every a in Q. Its
tree is the subtree after the first choice a.
This induction is only for termination. No ordinal
will need to be computed.

Suppose we have a family of possible prefixes P which,
**including all their prefixes**, is well-quasi-ordered
in the current comparison. To study an adjoining piece
G after such a P, move references from G into P into a
new external order

```text
E′ = E ⊔ {all prefixes of the possible P}.
```

This is a disjoint union. Encode a reference to position
j in P by the prefix of P **through j**. Keep internal
references within G relative to its own start. If the
recoded pieces are well-quasi-ordered, so are the
concatenations. Take an increasing pair in the product
of the old prefixes and the recoded pieces. Embed the
old prefixes by the earliest embedding, then use the
piece embedding. A recoded reference which goes to
a position within the new piece satisfies (1) at once.
If the two references encode old prefixes through j
and k, the former prefix embeds into the latter.
Therefore the earliest embedding of the entire old
prefix sends j to a position at most k. This holds
for all the required comparisons with the **same**
embedding. External values which stay external in
both old words obey their original comparison.
The same proof includes all prefixes of the enlarged
words when the piece family includes its own prefixes.

### The pieces missed by greedy matching

Suppose there is an infinite bad sequence and take
its first word u. It is nonempty. In each later word
run the earliest embedding of u until it fails. Pass
to an infinite subsequence with the same number of
matched positions. Each word now has the same finite
pattern of pieces

```text
gap, matched singleton, gap, ... , matched singleton, final gap .
```

A gap can be empty. Each gap corresponds to a particular
letter of u currently sought, of arity d and label a.
There is **no** letter in the gap of that arity with
label at least a and every pointer internal to the gap.
Otherwise it would have matched. The previously matched
positions are all before this gap.

Process the pieces from the left. The empty prefixes
satisfy the preceding hypothesis. Singletons after
recoding have just external fields, so use finite
products and unions, including the empty prefix.
For a gap use the external order E′ above. Keep every
arity and label except for the following change.

* In Q_d keep only the labels outside `↑a`. Every
  occurrence of a removed label has an external field
  in the recoded gap. When d is zero there is no such
  occurrence.
* For d positive, take the first such field out of the
  letter. Give it arity d−1 with a new label recording
  its old label, the field number and its external value
  in E′. Use a disjoint union with the old Q_(d−1).
  Leave every other field in its original relative order.

The new label set of arity d−1 is well-quasi-ordered
by products. All higher ranks than d are unchanged
and the rank at d strictly decreases. The induction
hypothesis applies with E′. An increasing pair of
these recoded gaps works for the original pieces,
since the removed fields compare as external values
in the same field number. The argument works for all
prefixes of the gaps as well. It was important to
leave **other** letters which refer across a cut
at their old arities. Recoding every crossing field
into a lower-arity label could enlarge a rank earlier
in the induction tuple.

By concatenation all full words in this subsequence
are well-quasi-ordered, a contradiction. This proves
the theorem, including the finite comparison (1).

## 2. Effective positive tests

Return to a finite alphabet and the boundary 0. We give
the algorithms explicitly. A **basis** is a finite set
of words denoting all words above at least one member.
Embedding is decidable by the earliest test. Ignore
covered additions and remove superseded members.
No sequence of strict additions can be infinite,
by section 1.

Use a fixed number of consecutive slots for words,
possibly empty. A position is coloured by its slot.
Concatenate them and use (1) on the entire concatenation.
Pointers may thus reference earlier slots. A finite
tuple of variables for positions is represented by
marks on the corresponding letters. Require exactly
one occurrence per variable. Several variables may
mark the same position. Embeddings preserve the
entire mark set of a letter. This is still the theorem
over a finite decorated alphabet, restricted to these
words. We allow a finite choice of additional flags
compared by equality. The empty word is legal when
no marks are required.

A positive test can use the following operations.

1. Check the slot and the letter at a marked position,
   the order and equalities of marked positions,
   or that a specified marked position is at most
   a specified pointer field at another marked position.
   Finite choices and comparisons on flags are allowed.
2. Use union, intersection, adding unused marked
   variables, or forgetting variables by existential
   quantification. Use the same variable in two
   places or require different positions as appropriate.
3. Take simultaneous least closures of **finitely**
   many predicates with fixed finite variable lists,
   with rules using these positive operations and the
   predicates already obtained. Each rule has a finite
   number of premises.

No equality to the actual target of an existing pointer
is among the tests. The lower bound checks are essential.
We can require two marked positions to be different,
since a strict order is preserved by an increasing
injection. We do not test for the absence of unmarked
positions in an open interval.

### Finite computations

For the atomic tests keep just the marked positions,
using the least pointer fields meeting all lower
bounds, with 0 for an unused field. If the position
would not be strictly earlier than the letter it
cannot serve as a bound. Try every possible joint
order, colour and flag choice. The corresponding
finite words form a basis.

For intersection take one generator from each
premise. Enumerate the possible ordered unions of
their images, allowing them to overlap in positions
of the same letter, with all marks reconciled.
Respect slot order. At a common position give each
field the **maximum** of the images of the required
pointer targets, with 0 fixed. All these references
are still strictly earlier. Keep every position
of at least one image, including its unmarked letters.
The length is bounded by the sum of the premise
lengths. This is exact. In a common extension,
restrict to the union of the images. The actual
pointer there may go outside the union, but it
dominates that maximum. Conversely each premise
embeds in this ordered union by construction.
This is where equality of references would fail.

Adding a new mark works the same way with a
one-position generator in each possible slot and
colour, imposing a unique location for the mark
and ignoring it in the old comparison. Forgetting
marks just erases them in the generators. Any larger
unmarked word can put the forgotten marks back at
the chosen images. Substitution of variables follows
by using equality of marks and then forgetting.
Use ordinary finite union. Finally iterate strict
basis additions for the closure rules until there
is none. An infinite iteration would add infinitely
often to some fixed predicate. This is impossible
by the theorem. The result is the least closure
since each operation computes exactly its stated
extension, with each addition justified by a
finite derivation.

All these assertions hold relative to fixed slot
choices and equality flags. The ambient words may
include words that would never be generated in
the application. Testing that a whole given history
was generated is **not** needed.

## 3. Generating a slot by appending

Consider a slot being built, after a fixed number
of earlier slots. Previously chosen marks and flags
can persist. Give the current slot an empty or
nonempty flag. In the latter case give its last
letter a special mark. Work relative to words
satisfying that convention. This comparison with
the same flag and end mark is still well-quasi-ordered.
In computing intersections keep the common marked
last position last, with no trailing position in
that slot. Include that mark even in generators
of tests with no other variables. To add the
convention to a basis without it, allow either
an empty slot where possible or the extra last
mark. In the latter case put it on the last
existing position of the slot or add a new position
there. Give any new letter all possible colours and
minimal fields. For an arbitrary larger word take
the union of the old image and the last position.
This proves the restriction is effective. A slot
known empty is also handled simply by disallowing
all positions in it.

Each append rule chooses by a positive test some
positions in the existing word, possibly using
the last mark. It appends one letter of a chosen
colour, setting each new pointer to **exactly**
one of the chosen positions or 0. This is a
construction of a new letter. It imposes no
equality test on the pointers of old letters.
Transfer the end mark and set the flag to nonempty.
Allow a finite choice of such rules.

**Predecessors.** For a target generator with the
nonempty flag, its marked last letter must map to
the appended letter. Check that its colour agrees.
Remove this last letter, keeping all its pointer
targets other than 0 as temporary marks on the
remaining generator. The new fields must be at
least the respective images of those marks.
These are just order tests against the positions
chosen by the append rule. A field set to 0 fails
a positive demand. For an old slot of either flag
add the appropriate old end convention, intersect
with the rule and the tests and forget the temporary
choices. A generator with empty final slot has
no predecessor by an append. All persistent marks
in this calculation belong to earlier slots. If
the rule uses auxiliary marks on the current slot,
they are chosen afresh and forgotten for this step.

This computes exactly the predecessors of the
upward set. Indeed restriction of an embedding
witnesses the described tests. Conversely extend
the restricted embedding by the last letter.
The old pointers have only earlier targets so
there is no further test on them. The use of
the flag and end mark is why extra **earlier**
letters cause no error at a rule testing the
last block.

Starting with a basis of acceptable final words
with the end convention, repeatedly add predecessors.
The theorem proves termination and the union is
exactly the condition for reaching the target in
finitely many appends, including zero. Restrict to
an empty current slot. This gives a basis on the
previous slots. For an actual successful choice
one may keep witnesses at every finite comparison
or enumerate the finite sequences fairly once
the decision is positive.

## 4. Composition

Between slots, allow a finite choice of flags,
positive tests and the introduction of a fixed
finite set of new persistent marks on already
constructed slots. To move backwards past this
choice impose the tests by intersection, then
forget the introduced marks and flags by taking
all their possibilities. For a bounded list of
such stages, run the preceding predecessor
calculation on the **last** slot first. Eliminate
its initialization and continue in reverse order
until the empty starting history. A finite choice
of the entire list of stages is harmless. In
particular one can reserve separate slots for
several words whose respective append tests
only use earlier fixed data and their own word.

The conclusion is decidability for these positive
calculations. The proof does not require an
effective list of all diagrams produced by one
slot, a finite bound on lengths given in advance,
or an algorithm recognizing nonmembership of an
upward test as another positive test. It gives a
decision for reaching a **specified** final test.

## 5. Checks and limits

Run [pointers.py](pointers.py) with `python3 -B pointers.py`.
The test alphabet has a nullary a, a unary b and a binary c
with pointers as in (1). Use all 298 words through length
three. Check earliest embeddings against all injections,
including the end-mark case and 1,800 further pairs with
seed 2116. All 181,208 comparisons agree, including
pointwise leastness. On generators of length at most two,
186,250 intersection decisions agree with testing both
original embeddings. This includes overlapping images.
For a six-rule system with guards referring back into a
matched prefix, 88,804 one-step predecessor decisions agree
with direct generation using all guard embeddings.
The test also computes the predecessor closure for
15 five-step goals and two restricted rule systems.

These finite checks exercise the comparisons and
operations. Termination relies on the proof in section 1.
Even with fixed letters, testing a pointer for **equality**
to the first A in `A A b` is not upward in (1).
A pointer to the first A can increase to the second.
The [application to matching](lists.md#8-all-predicates-used-are-positive)
must justify separately why inequalities suffice.
