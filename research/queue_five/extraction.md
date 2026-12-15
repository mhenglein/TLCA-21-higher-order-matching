# Recovering one run from an arbitrary answer

**Proof guide.** Read section 1, the [direct field proof](fields.md),
then [sections 4 and 5](#4-references) below. This is the route
checked in Lean. Sections 2 and 3 preserve the first argument
using tandem duplication from [7b13a04](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7b13a04c49697aa4cb7250ded44876be209f317f).
The current proof does not need that argument or its Count step.
The passage from arbitrary terms to one ground body is explained
[separately](result.md#why-one-body-suffices-for-arbitrary-terms).

Here all rows refer to the [printed equation](protocol.md). The argument
is ordinary mathematics. A **frame** consists of four unary fields and
one or two binary tags. We first find out which earlier frame supplies
each field. We then check that all four choices describe the same
subsequence of moves.

## 1. The spine

Take a long β-normal replacement, with distinct bound names. Use
ordinary normalization and uniqueness up to α of long forms in
the simply typed lambda calculus. Extra free parameters behave like
rigid heads. At the result atom the term is an application of a
fully applied variable or rigid head. A rigid head never yields the
fresh row endpoint x. Its arguments cannot change that fact. When
reasoning below we may stop at that head and report failure.

Follow a move into the body under the lambdas of its last argument,
ignoring all other arguments. No new ground variable is bound there.
The Spine row gives every field and tag the constant failing answer.
Hence this path consists of zero or more moves followed by a stop.
In particular a controller with no stop has no solution. On this
path number the root frame 0 and the fresh frames 1 through n in
order. The move binding frame r takes arguments in frames 0 through
r−1. The stop has all n+1 frames available.

The field arguments on this path have the form `λz.T`. The reference
arguments have the form `λl r.T`. There is **no other free ground
variable** of these T's from the candidate, apart from rigid
parameters. Deeper arguments inside T can capture any surrounding
ground variables. We retain them.

## 2. Project a field

Fix i. In a symbolic version of Charge, use a fresh unary letter e
at each execution of the stop rule (the same letter on every
execution). Leave the older i-fields as distinct unary letters.
Supply all other fields and tags as failures. A fresh i-field at a
move is its i-argument, exactly as in Charge. We call this the flat
interpretation.

A ground answer is a finite word over the unary letters, ending at
one ground variable, x or failure. In this description we can give
each occurrence of a failing head the same opaque end. This is
sound even under later substitution. A unary argument is such a
word, ending either at its own input or elsewhere. In the latter
case it ignores its input. In particular **a captured endpoint is a
reset**, not a shift by zero. These facts follow by normalizing
under the displayed variables. Equivalently, use induction on long
forms. At a move evaluate its child symbolically, then substitute
the unary argument for the fresh letter. At a stop prefix e to the
application of its i-argument to x.

For a field argument on the spine, call it clean in the flat
interpretation if the result is a word of earlier i-letters ending
at its own input, with no e. Denote that word by U. An unclean
argument reached in the full flat expansion either fails or adds an
e. In fact, ending at the private x requires a stop. The e is put
**before** calling its argument, so even a captured endpoint
inside that argument cannot hide the charge. The only other
non-rigid ground end available to the outer argument is its own
input. Earlier i-letters in this symbolic calculation are still
uninterpreted.

The final stop on the spine adds one e before any of these calls.
In Charge the root field is I and e is f. Success means the expanded
walk encounters no further stop or failure. It follows that every
field argument reached in expanding the final argument is clean.
One way to see the last inference is to read symbolic words in
order, expanding a called earlier field before continuing. At the
first reset or extra e, all calls already returned were shifts. A
reset at the outer argument can end only in failure or through a
charged stop. If an earlier call prevents reaching that reset, it
has the same problem. The frame number decreases in every such call.

We now have actual words. Put `wₙ = U_stop`. In descending order of r,
form `wᵣ₋₁` by replacing each letter r in `wᵣ` by `Uᵣ`, the word of
the i-argument of move r. If r is absent that argument need not
be clean and is never needed. The Count row has exactly the same
walk, with e erased and letter 0 read as f. Hence `w₀ = [0]`.

### First rules out a missing link at the front

In the flat interpretation erase e, set the root i to the constant
`f x` and give the stop argument the endpoint bad. At each move one
may change the value of its newly supplied i-field from h to
`λz. h bad`. This gives the First row. It follows the same evaluation
as far as the first demanded endpoint replaced by bad, if any.
This statement includes calls inside the computation of h. For a
direct proof, write the new definition as `λz. h b` and the old one
as `λz. h z`. The two head reductions agree until the replaced
ground expression is selected. At that point the new walk ends
in failure. Ignored ground arguments make no difference. In
particular a reference to an older endpoint inside h has the
same destination until such a cut is reached.

Thus on success the first letter of each `wᵣ` reaches the root
letter by repeatedly taking first letters of the expanding words.
Each `wᵣ` is nonempty since `w₀` is. To see the claim, start with
the first call of the stop argument. If the word of a reached
frame were empty, its first demand would be for its own input,
now bad. If nonempty, the first call is to its first earlier
letter. This descends to 0. The intermediate words `wᵣ` merely
expand an initial segment of that descent. Cuts made inside a
field argument can only fail earlier.

### Copy rules out a missing link later

A tandem duplication replaces a contiguous block by two consecutive
copies of that block. In the symbolic Copy calculation, keep e for
the moment. Its output is obtained from the flat output by finitely
many tandem duplications of letters, with the same end. This holds
even for terms with captured endpoints.

* Substitution of a fixed unary word preserves this relation. For
  a shift, duplicate the substituted block. For a reset, stop at the
  first occurrence of the replaced letter. A duplicated block
  containing that occurrence cannot change the part up to it. An
  earlier block can still be duplicated. Duplicating within the
  supplied word itself amounts to doing so at each reached copy.
* Induct on the term. The only other change is at a move. With
  the fresh letter h still symbolic, let the copied child word be
  `P h Q` where P has no h. Write A for the result of substituting
  the copied argument for h. The outer call supplies `K[A]`, so
  the result is `P A`. Since A starts with P, this is one more
  tandem duplication. With no h there is no extra change. All
  other constructors preserve the relation directly.

The actual Copy row simply erases e and reads the root field as f.
Since the flat result has exactly one root letter, there can be no
duplication contributing another root letter. In particular if r
occurs in `wᵣ` after a nonempty prefix before its first occurrence,
the copied child has that same first letter, still before r. The
extra duplication just proved repeats it. It survives twice by
First. Later substitutions cannot remove either occurrence. Indeed
all reached words are clean, duplications preserve their support
and their ends, and substitution only expands letters here.
This contradicts Copy.

It follows that **every `wᵣ` is a singleton**. Induct up from
`w₀`. If r is absent the word is unchanged. Otherwise r comes
first and `Uᵣ` is nonempty by First. Replacing r could not shorten
the word. Thus `wᵣ = [r]` and `Uᵣ = wᵣ₋₁`. Call this move active
for i. The argument at the stop and at every active move reads
one earlier i-field. In the symbolic Copy calculation each such
argument still reads exactly that one letter. Duplication cannot
have added another one there because it would survive to the root.

## 3. Pairs force the same moves

We need more than agreement of four numerical counts. The following
facts about arguments on the spine allow other row interpretations
to be used. For distinct j,i consider the Pairs row with j first.
Keep old j and i fields symbolic and distinct, using failed values
at all omitted positions.

* A j-argument active for j, or the final j-argument, has exactly
  its previously found value. On that argument the row runs Copy
  for j, except that some previously failing i-values now have
  other values and the stop rule is changed. A successful clean
  copied word never demands any of those failures or enters a
  stop, by the charged duplication argument. Changing those
  clauses cannot affect its head evaluation through to its
  own endpoint.
* An i-argument active for i, or the final i-argument, has either
  its previously found value or a prefix ending in failure.
  In the successful case it reads just one **old** i-field even
  by the direct walk described next.

For this second fact strip out each internal move by descending into
its child body, with the child's variables still named. Read the
raw unary fields in order, stopping at a tag, a rigid head, a
stop or a ground end. A field already in scope at the argument
is old. A field bound by a stripped move is local. Before the
first local field the only possible letters are old i-fields.
Any other field or tag would have failed in the flat calculation,
and a stop would have been charged. If a local field is reached
first among local fields it too must be of kind i. Up to this
first local call no argument of any stripped move could be used
by the flat walk.

In the Pairs row this first local i-call fails. Each stripped move
starts its child with the new i set to failure, and can change that
only upon a call to its **local j**. No such call was encountered
before that first local field. Older i's are still symbolic shifts.
If there is no local call, the walk is precisely the old i-word
ending at the bound input. It is a singleton by the preceding
section. This last description is stable under any interpretations
of the old fields. It is also stable under all later rows because
each move starts with a call to its child, and this walk uses
none of the child's new variables. These arguments concern an
arbitrary argument term, including nested moves, and impose no
restriction on ignored subterms.

Now evaluate the spine backwards. At the stop the result is
the current j-letter followed by the current i-letter and `f x`,
unless the second argument failed. When a move is active for j,
the first letter starts a second call with the two actual
arguments. It therefore replaces j by its earlier j-letter and,
if the i-letter is fresh too, i by its earlier i-letter or a
failure. If only i is fresh, the first call fails after the old
j-letter. If neither is fresh, nothing changes. A failure once
created still has the prescribed j-letter at the front and
failure at the end, possibly with intervening i-letters. No
earlier move can remove the failure by applying an untested
i-argument to that prefix. In the failing argument just analyzed
the prefix consists of old i-fields. At any move where such
an i-field is fresh, the first call fails unless j is fresh too.

**Point requiring care.** A failure after extra i-letters would
be unsafe if an earlier i-argument on an inactive move could
reset it. For a clean flat **singleton** i-argument its failed
prefix can have at most one old i-letter. If present that old
letter is exactly the intended predecessor, since the prefix
also occurs in its flat singleton. Thus the failing case has
either just the j-letter before failure or the same j and i as
the successful case before failure. In both cases the preceding
induction uses only the already tested arguments. The initial
fields are identities and cannot hide a failure.

Success forces every i-active move to be j-active, and every
reached second argument to have the direct old-letter description.
All ordered pairs are tested. Hence the active subsequences
coincide and **all four** fields at their moves and at the stop
have that description. At each of these operations they refer
to the preceding active frame or to frame 0. We can ignore
arguments of inactive moves once we have shown their tags are
unusable too.


## 4. References

In a Paths row the stop first charges f. Its field argument reads
the previous active c, which reads the previous one and so on.
The value supplied at an active move is `λz. u_c (V(v,z))`.
The [common path result](fields.md#the-ordered-pair-result) applies
regardless of the functions supplied. After the charge the computation
wraps the references of all active moves and the stop around x in
chronological order, with their actual environments. A field
of an inactive frame can still be in scope inside a reference.

Fix P and consider the two choices of c together. For each reached
reference `λl r.T` descend through move children as above, and at
every binary tag take the branch selected by P. Both choices of
c use P on all tags, even tags of inactive frames or internal
moves. If the walk first reaches any unary field, at least one
of the two rows assigns it failure, including fields of internal
moves. If it reaches a stop, that row charges another f before
doing anything else. Neither outcome is possible. A rigid head
fails. The only remaining end is l or r, and V makes the wrong
one fail. This proves by induction through the references that
each such walk reaches the expected bound variable, then both
computations proceed to the next reference. A special case of
the argument is the first reference, under the original charge,
so it does not assume that later references are tested.

The L walk must use at least one tag. Otherwise it has walked
through move children straight to l and the R walk does exactly
the same, contradicting its required end r. The L walk can be
longer than one. Record its list of tag names in order.

In Scope the initial call of a move to its child gives every new
tag failure. A call to its new a restarts the child with a set
to I and its tags set to L. Work back along the spine. The result
starts with the previously identified a-letter. At an active move
this letter is fresh, so reentry prepends the move's own earlier
a-letter and the checks of its references. At an inactive move
the a-letter is older and no reentry occurs. To make this argument
with unevaluated references, keep the old tags as formal binary
variables and keep their first branch. In these calls every
actual tag will either select that branch or fail. In particular
the second argument of such a tag can never rescue a failure.
Inside a reference the L walk uses no field, so an internal
move on the walk never restarts. Its local tags fail. This proves
that the result is `f x` only if the recorded lists use solely
root tags and tags of **earlier active moves**. Every such tag
passes. A failure in a list can cut off later checks, but then
the entire row fails.

## 5. Evaluate the surviving instructions

The same calculation now applies in the word rows. Normalize with
all older fields kept symbolic and each available tag interpreted
as `T(p) = λl r. p l` for its own unary letter p. By the result
on the L path, applying an active reference to z twice yields its
nonempty list of unary letters applied to z. This equality holds
after arbitrary substitutions for those letters, including resets
that refer to earlier answers. No substitution into a right branch
can affect it.

Induct back up the spine. Before the initial fields are supplied,
the result is the current a-letter followed by the word computation
of the remaining active instructions at the other three current
fields. At the stop this is its definition. If a move is inactive
the child's initial a is an older letter and the word computation
uses none of this move's fields or tags. Thus the call with failing
arguments leaves it unchanged. If active, the initial a is the
new one and immediately restarts the child through the displayed
move expression. Each call inside Bind uses a set to I and supplies
exactly the three word arguments and fresh tags in that expression.
Substitution in the inductive identity is valid separately for
each call, including calls inside the arguments of other calls.
The four fields of the move refer to its predecessor. This gives
the claimed computation with the move added in front. Finally
perform the initial binding with `a = I`.

We have recovered **one sequence**, with a fixed nonempty list
of earlier tags for each reference. It works simultaneously in
every word row. The [word calculation and colour argument](word.md)
give an accepting run of the original controller.
