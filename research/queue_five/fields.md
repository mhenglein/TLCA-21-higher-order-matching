# Why the four fields have one common history

A move can disappear from a successful term. Suppose its child
finishes with a stop taking all four fields and the state tag
from **before** that move. The result must be read as an immediate
stop. Taking the state tag from the skipped move instead must fail.
Both cases are [executable examples](../../experiments/queue_five/Recover.lean).

This is the field argument used in the Lean proof. Use the
[row definitions](protocol.md#structural-rows) with f interpreted
as successor and x as zero. The value called bad is 3. We assume
all rows give 1. The [first part of extraction](extraction.md#1-the-spine)
gives a spine of moves ending in one stop. Each move introduces
a fresh frame for its child. Old frames remain in scope.

## Keep the end of the word

Fix a slot i. Run a field argument symbolically. A value in this
calculation is a list of frame names and an end. An end is either
a particular ground variable or failure. Reading an old i-field
prepends the name of its frame. A ground variable gives the empty
list ending there. Reading another field, a tag, a rigid head or
an internal stop gives failure. A move calls its child as in Copy.
More precisely, the first call sets the new i-field to the constant
returning the result of calling the child with the actual i-argument.
Both calls fail at the other fresh fields and tags. Here and below
an assignment to an unused argument has no effect.

Denote this calculation by `record`. It applies to nested terms, with
all the old ground variables distinguished. A field argument
`λz.t` on the spine is **clean** with word W if its record ends
at z and has letters W. Its only ground variable is z. Deeper
arguments may see z and their own input at the same time.

We use the following rule to compare two calculations. Relate their
ground values by a relation R. Relate functions if they send related
inputs to related results, including at function types. If failures
are related and corresponding move and stop operations preserve
the relations, evaluation with related environments gives related
results. Induct on the [six constructors](QFSource.lean) of a
ground term. At a field or a tag, use the function relation.
At a move or stop, the argument bodies see the old variables and
new related inputs. At a child the frame and tags are new, the
ground environment unchanged. This is [transfer](QFCompare.lean).

For example, interpret each frame name by a unary function and
each end by a value. Evaluate a recorded word by composing these
functions, first letter outermost, on its end. This commutes with
the symbolic rules, including the two calls, by the rule above
applied to the graph of evaluation. The only qualification is
that the symbolic internal stop must still yield the chosen failure
value. This is [read_record](QFField.lean).

For a **clean** word the same prediction holds in actual Copy
and in the ordered pair row with i first. Here the old frames
can have arbitrary values in their other slots. To verify this,
use the relation that predicts the result only if the end is a
variable. A symbolic failure can be related to anything, so the
different stop and the extra slot of a pair cause no problem.
The two new i-fields in the inner calls are related by hypothesis.
The results of those calls are therefore related. The outer calls
then receive related constant functions. This proves the prediction.

## Charge and First

Mark the root i-field live. In Charge it is the identity. For a
move mark the new i-field live if the record of its argument is
clean and all its letters are live. Induct down the spine with
this invariant for every older frame r and every x.

```text
Charge field r returns 0 on x  implies  r is live and x = 0.
```

To prove the step, compare numerical Charge with the symbolic
calculation read in Booleans. Use the relation `n = 0 implies b`.
Interpret failure as false and an old letter r by
`λb. live(r) and b`. Interpret the own input x by the truth of
`x = 0`. Older fields respect the relation by the invariant.
An internal Charge stop is positive. For a move, suppose the
numerical child result is zero. Comparing with the inner symbolic
call gives true. Its constant return is then related to the actual
numerical field on every input. Comparing with the outer call gives
true again. Thus the symbolic word ends at its own input, each
letter is live, and x is zero, proving the invariant.

Independently, in First each old field r is constant with value
p(r). The root value is 1. The new value is obtained by evaluating
the argument at 3 as specified in First. Suppose a **clean** argument
at 3 gives 1. Its word must have a first letter r with p(r) = 1.
For this implication compare using `n = 1 implies b`, failure true,
the input false, and each letter r the constant Boolean `p(r) = 1`.
The numerical argument applied to 3 is related to the symbolic
argument applied to any Boolean since 3 is related to both Booleans.
Thus at a move the First field is related to the inner symbolic
field. If the First result is 1, the inner symbolic call gives
true. As before, the outer call gives true. A clean word has a
real end, so the empty word would give false here. See
[charge_zero and first_wins](QFTests.lean).

## Copy forces one letter

Use induction back up the spine. At each point there is a word
over the frames then in scope such that

* all letters are live,
* the first letter has First value 1, and
* in Copy, for arbitrary older i-functions and the other fields
  and tags set to failure, the result is that word applied to zero.

At the final stop Charge equals 1. The field argument at zero
therefore gives zero before the charge. The two comparisons give
the first two properties of its clean record. The clean prediction
for Copy gives the third.

At a move, write h for its new name. If the child's word has no h,
the same word works at the parent. Otherwise write it as `L h S`
with h absent in L. Because h is live, the argument supplying h
has a clean word W of live letters. On the outer call h ignores
its input and returns the inner call, which substitutes W for h.
Thus the parent word is

```text
L L W S[h := W].
```

All letters are live. If L is nonempty the first letter is unchanged.
If L is empty, h has First value 1. The second comparison forces W
to be nonempty with a successful first letter. These arguments
establish all three properties for every suffix.

At the root Copy interprets the sole name by successor. Success
forces length one. Read the induction backwards. If the move was
skipped, the child has the same singleton. Otherwise L must be
empty and W nonempty, so W is the parent's singleton. Substitution
of a nonempty word cannot erase a letter of S. Thus S is empty and
the child has precisely the singleton h. This proves
[one_field](QFOne.lean). It specifies a choice of retained moves
for i, each passing a clean singleton from its predecessor, as does
the stop. The separate Count test in the printed equation is
redundant for this implication.

## A clean singleton can still hide a local call

In the pair row j,i, with j distinct from i, the first new i is
failure. The only way to change it is through the new j. Suppose
the i-argument has clean record `[r]`. Then one of the following
holds for arbitrary old frames, tags and input z.

1. In **every** interpretation where a move returns a call to its
   child, the argument returns `iᵣ(z)`.
2. In this pair row it always returns 3.
3. In this pair row it always returns `iᵣ(3)`.

Here `iᵣ` is slot i of older frame r. In case 1 the actual child
arguments may themselves depend on other calls to that child.

To see the trichotomy, strengthen it to the following alternatives
for an arbitrary term and its record `(W,end)`. A real end can
give the direct evaluation of W at that end in every such
interpretation. Alternatively, a prefix of W can be the exact
word applied to 3 in the pair row. For a failed end also allow
the whole word applied to an unspecified argument in that row.
The prefix may be empty. Prove this disjunction by induction.
A point is direct. A field of slot i prepends its letter.
Other heads except moves give the last alternative with empty word.

At a move the symbolic outer call replaces the fresh h by a
constant. Up to the first h the child's old letters remain in the
parent record. For the direct and unspecified cases consider all
those letters. For the prefix case consider only the prefix already
guaranteed by the child. If the considered part contains h, then in
the pair row that call to h returns 3 regardless of its argument.
Use exactly the old prefix before h, which is still a prefix of the
parent record even if the symbolic constant resets the endpoint.
If there is no h in the part considered, the induction conclusion
passes through unchanged, dropping the unused fresh frame. For a
direct walk this uses only that the move returns some call to its
child. This proves [walk and cut_single](QFBare.lean). A successful
singleton has no choice of prefixes other than `[]` and `[r]`.

## The ordered pair result

Choose the two singleton paths found above. With any assignments
to the older frames, suppose the requested predecessors for j and i
are r and t. Induct back up the spine to get these three alternatives.

| Value in the pair row | Additional conclusion |
| --- | --- |
| `jᵣ(iₜ(1))` | Each move retained by i is retained by j. Every retained i-argument and the final one has the direct interpretation. |
| `jᵣ(3)` | Failure |
| `jᵣ(iₜ(3))` | Failure |

At the stop apply the clean prediction for j, then the trichotomy
for i. At a skipped j-step the first call sees the old j. If i is
also skipped, preserve the conclusion. If i is fresh it gives 3,
or a failure was already present without i. At a retained j-step
the first call restarts the child with both fields supplied.
Use the clean prediction to replace the fresh j by the old one. A skipped i-step
keeps its old field. For a retained i-step apply the trichotomy.
The only possible extra i before a failure is the designated i,
so no argument from a skipped step is ever needed to propagate it.

At the root both functions are identities. The failure alternatives
give 3. Success therefore gives inclusion and directness. Swapping
the slots gives the reverse inclusion. We get one common retained
path, with all four fields acting as their corresponding predecessors
in every later test. This is
[compare_fields and common_path](QFPair.lean).

Continue with the [tag paths and scope](extraction.md#4-references)
and the [queue calculation](word.md). The same direct interpretation
applies to [the external log reader](QFRecover.lean).
