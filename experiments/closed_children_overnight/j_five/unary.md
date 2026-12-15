# Repeated calls at J with several unary operations

**Draft ordinary proof for review.** Use the [project conventions](../../../research/problem.md),
with one atom o and no rigid symbols in the input. Write

```text
S = o → o                       order 2
G = S → o                       order 3
J = λg:G. g (λx:o. x)           order 4
C = B₁ → ... → Bₖ → o           order 3
H = C → o                       order 4.
```

In C, each B is either S or o and at least one is S. Each H can have
its own list. Call an H parameter a host. A host receives **one**
callback. That callback may receive arbitrarily many unary operations
at once.

**Theorem.** For each unknown take a type `T = A₁ → ... → Aₙ → o`,
where each direct parameter A has order at most three or is a host H.
It is decidable whether a left term matches J modulo αβη. The left
term may use any of these unknowns repeatedly, including nested
occurrences. The same substitution must work throughout. The result
holds both with arbitrary extra parameters or rigid symbols in
solutions and, separately, when solutions must be closed and pure.

For example, the type

```text
((S → S → S → S → o) → o)ᵐ → (S → S → S → S → o) → o
```

has order five for positive m. It allows several allocators supplying
four operations each and a reader. The state argument and the selector
slot of the [projection construction](argument.md#precise-statement)
are absent. A binary operation supplied alongside a unary operation
falls outside the theorem.

This proof uses the [three-colour observation](../../../research/fixed_target/child.md)
and the idea of tagging sites in the [single-call proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/480551623db173d6e176efe3c0da92465a1d749b/research/once_five/proof.md).
For repeated calls one site can see different inputs. Instead of
copying any one of those inputs into the solution, we prove that
**one fixed edit works for all of them**.

**Prior scope.** For unary slots alone the repository's
[C149–C152](../../../research/relay.md) already prove decidability by
this identity edit with a different argument, at arbitrary targets.
Even for mixed ground and unary slots with a spare, ground slots can
be encoded as unary constants. Decode by applying to b. The two maps
give a retraction, extended to arrow types by pre- and postcomposition.
Writing e for the embedding of a witness and d for its projection
back, replace X in the equation by d X′. Any old witness M gives
the new witness e M since d(e M) converts to M. A new witness N
gives the old witness d N. Thus we make **no new decidability claim**
for that unrestricted fragment. Here a single surviving head per
trial bounds the total number of retained sites, and we give the
pure variant without assuming a spare. The earlier
[one-operation theorem](../../../research/stretch-operations.md)
allows several callbacks each receiving one operation, of arbitrary
positive arity, and arbitrary targets. Its type test excludes a
single callback receiving two unary operations. Neither theorem
includes the other.

## 1. A test for J

For unrestricted witnesses it suffices to allow one fresh symbol
b of type o. Replace extra atoms by o and every external witness name
by the function ignoring its arguments and returning b. This
simultaneous substitution preserves conversion and leaves the pure
input unchanged. Conversely b is available under the unrestricted
convention. In the closed pure version b is only a tool of the proof.

Use the full finite function spaces V with

```text
V(o) = {0,1,2}      b = 0      g(f) = 1 if f(2) = 2 and 0 otherwise.
```

Use fresh g, unavailable to witnesses. A closed candidate succeeds
exactly when the substituted left term applied to g has value 1.
Indeed the long ground form over b,g must then be `g (λx.x)`.
Only a head g can give 1 and only x can return the pin 2 in its
body. The converse follows by evaluation. This tests the exact long
tree up to renaming.

We use two sets of denotable values at each type.

* Before, use terms over b,g. A hit at ground type is 1.
* Inside, also allow p of type o with value 2. A hit is 2.

Here and below a term over listed names is closed apart from them.
The first set lies in the second. Before, no ground term gives the
pin. Each set is finite and closed under application. We never need
to compute membership in either set.

Relate two denotable values at the same level. At ground type require
that a hit on the left implies a hit on the right. At arrows inside,
require related results on all pairs of inside-related inputs. At
arrows before, require this inside relation too, as well as related
results before on all pairs related before. At ground type the inside
condition follows automatically for a before pair.

The same term under related assignments gives related results. This
is induction on syntax. For abstraction, use the inside induction as
well when proving the before case. Denotability follows by substituting
representatives of the environment. The fixed b and the inside p
satisfy the ground condition. Inside, g never returns 2. Before, if g
accepts a function, use that function's inside comparison at the pair
of pins. Thus g respects both relations. In particular every denotable
value relates to itself. The relations are transitive by induction
on types, using reflexivity at the common input.

## 2. A common replacement

Write I for identity. Let L be the following closed term over b of
type H.

```text
L = λc. c u₁ ... uₖ      where uⱼ = I at S and b at o.
```

**Lemma.** Before, every host denoted using just b is related on
the left to L on the right. Inside, every host denoted using b,g
is related on the left to L on the right. The absence of g in the
first assertion and of p in the second is essential to the argument.

Fix one level. A ground value is safe if it misses the hit. At
arrows call a denotable function safe if it maps safe denotable
inputs to safe results. Every host in the stated smaller language
is safe by induction on its term. The generators are safe, including
g inside, and denotability is taken in the larger language of that
level throughout.

For any denotable callback c at this level we claim

```text
if c u₁ ... uₖ misses, then c is safe.
```

Normalize a representative of c with the argument variables open.
The outer ground path is a word of unary slots ending at a ground
slot, a ground name or g. Inside, if the word with identities and
zeros misses, its endpoint cannot be p. The other possible endpoints
miss on all safe assignments since g never gives the pin. Each safe
unary slot preserves the miss.

Before, the only safe ground value is 0. If the word ends at g,
look under its argument `λx`. The body again follows a word of
unary slots to an endpoint. With identities it would return the pin
at x = 2 if that endpoint were x. This would give a hit at g and
hence at the root. So the endpoint is b, a ground slot or another g.
On safe inputs these endpoints give 0 or 1, even under `λx`.
A unary slot supplied before cannot turn either value into the pin.
It denotes a term in b,g, so applying it to 0 or 1 still gives a
before value. Therefore the g test still fails. If the outer word
ends at a ground slot or b it also starts from 0. In all cases the
outer safe slots preserve 0. This proves the claim.

Consequently, if the host applied to c hits, then L applied to c
hits. For a related pair c,c′ now use reflexivity of the u's to
obtain the hit also at `L c′`. For the before arrow condition repeat
the inside proof. This proves the lemma, including hosts that
duplicate their callback or call it from within an operation.


## 3. Which sites to retain

Take one closed witness M of type T in β-normal η-long form. Write
`M = λa₁ ... aₙ. m`. Its only possible external name is b. A site
is one syntactic occurrence in m of an outer parameter a of host type.
Only these parameters can introduce further function binders.

For each level and each **whole tuple** of denotable inputs to M at
that level on which M hits, choose representatives in the level's
language. In this trial insert the representatives in m. In each
copy inserted at a host site give all occurrences of g before, or
of p inside, a fresh tag for that site. Think of the tagged names
as distinct free variables of the same types. The copies inserted
at other parameters need no tags.

Normalize with the tagged names free. Forgetting tags commutes with
conversion and leaves a long tree long. Before, the result with tags
forgotten is `g (λx.x)`. Inside, it is p. Thus at most **one** site
contributes a tag in this trial. Retain the union of these sites over
all trials. With the empty product equal to one, its size is at most

```text
B(T) = 2 ∏ᵢ |V(Aᵢ)|.
```

This counts input values, not syntactic representatives or dynamic
calls. In each successful trial replace the tagged names at every
unretained site simultaneously by `λf.b` before, or b inside, and
restore the other names. Apply this substitution to the whole
conversion to the tagged normal form. The result still hits since
none of the erased names occurred in that form.

Now in the **witness itself** replace each unretained host occurrence
by L. Call the result M′. In a fixed successful trial, first make
the simultaneous erasure in the preceding paragraph. Its unretained
host inputs now use only b before, or only b,g inside. Compare them
to L by the lemma. All other sites have unchanged inputs. Giving
separate variables to syntactic occurrences, the term induction of
section 1 shows that M′ hits on the original tuple. Hence M′
preserves every successful tuple at both levels.

This implies that M is related to M′ before. To see the full arrow
condition, follow a sequence of related input pairs down to ground
type. One may start inside or switch from before to inside after
any prefix. All previous pairs are related at the final level too.
At that level, use hit preservation on the left tuple, followed by
self-relatedness of M′ on the two tuples. This gives the required
implication. It covers switching part way through a curried call.
The argument needs no information about which tuples an actual
left term can produce.

For closed pure witnesses, a host with no ground slots uses no b
in L. If a ground slot exists, use in place of b in all such L's
one fixed pure expression in the outer parameters. For example,
choose a host a with a ground slot j and use

```text
a (λz₁ ... zₖ. zⱼ).
```

In each trial 0 is related to its value at either level. This
change can only preserve hits, by the same term induction with a
fresh ground variable in place of the filler. Use fresh binders
to avoid capture. If no pure witness existed to begin with,
nothing is assumed about inhabitation.

Apply this construction separately to every witness. Term induction
on the original left term applied to g preserves the hit even with
repetition and nesting of unknowns. In particular, it is unnecessary
to preserve a witness's full table on arbitrary set-theoretic inputs.

## 4. A finite search

Here are details of termination, including the ground variables.
They can also be compared with the project's
[general width argument](../../../research/fourth.md).

Fix a type T. Let P be the subtypes of T together with o and S.
Let l be the largest number of leading arguments of any type in P,
and v the largest size of a full value set for a type in P. Use

```text
N = n + (B(T) + 1) l
D = v^(N + l)
W = N + D + 1.
```

All numbers are computable from T. Contract the edited spines
`L (λz₁ ... zₖ. d)` by substituting identities at unary slots and
the chosen filler at ground slots. Contract the resulting identity
applications. This deletes each replaced callback's binders. In
long form each unary slot occurs applied to one ground argument,
so these contractions never copy a subtree of d. Inserting the
pure filler can introduce a new block of at most l function binders,
but the filler is fixed and contains no recursive edits. A path
entering a filler ends within it. The other heads in the original
body are parameters of order at most three, unary variables and
ground names, apart from the retained hosts. None of those lower
heads introduces a function binder in an argument. Thus the edited
normal witness has only types from P and at most N function
variables in scope at any node, including its leading abstractions.

A bound on function variables alone need not bound the number of
ground binders. For this step work in the **inside** language
b,g,p. Compare denotable values using equality at ground type and,
at arrows, equality in this sense on all pairs of so-related inputs.
Every term respects this equivalence by induction, since g tests at
the denotable pin. Reflexivity on denotable values follows. Symmetry
and transitivity follow by type induction. To show equivalence of
two denotable values it suffices to check equality of ground outputs
on all identical denotable argument lists that bring them to ground.
Indeed the second value respects equivalent changes of inputs.

Take any subterm in a context with at most N function variables.
Allow any number of ground variables. Fix denotable values for the
function variables and for enough additional arguments to bring the
result to ground. There are at most D such trials. Insert closed
representatives over b,g,p and normalize, leaving the ground variables
free. The result depends on at most one free ground variable.
It is a ground name or `g (λx.d)`. In the latter case a further g
at the head of d cannot return the pin, and otherwise d is a single
ground name. This proves the assertion for all ground assignments.

Keep one needed ground variable per trial if any is needed, adding
an arbitrary one from the context if the list is empty and the
context has ground variables. Rename all other free ground variables
to one of the kept ones. Leave a context with no ground names alone.
This is a capture-free renaming into a context of size at most
`N + D`. When weakened back it gives an equivalent result for every
denotable assignment. For different equivalent assignments use the
term's own compatibility as well. This is an existence argument.
No effective test for denotability is needed.

Compute all realizable full semantic tables by closure as follows.
Use all ordered contexts of length at most W over P, all result
types in P, and the finite full tables from assignments to values
at these judgements. Start with variables and, when allowed, b.
Close under well-typed application, abstraction and renaming into
another listed context, including weakening. Carry one actual term
per table. These operations respect equality of full tables. There
are finitely many entries and the iteration stops when none is new.

For coverage, induct on syntax size for terms with at most N
function variables along any path and root context size at most W.
First do the ground renaming just proved at the current root.
The reduced context has room to add one binder. Each immediate
child is strictly smaller and starts in a listed context, still
with the same bound on function variables. Use its equivalent
representative by induction, build the parent by the closure rules
and weaken back. The result is equivalent to the starting term on
denotable inputs. The initial renaming need not itself be a step
of the algorithm from a larger context. We are inducting on the
renamed children. This proves coverage at the empty context for
each edited witness.

Finally try the finite product of the closed lists, one per unknown.
Check the actual equation by βη normalization. An empty list for an
unused declaration correctly prevents a closed pure solution if
there is no inhabitant. Every reported solution is genuine. If a
solution existed, the site edit preserves success and the table
representatives preserve it by inside equivalence, including on the
final term applied to g. Hence exhaustion is a negative answer.
This proves the theorem. The bounds are for termination only.


## 5. Where the single call fails

A host with just **one binary and one unary** slot need not admit a
common pair of operations for a single invocation. Use

```text
P = o → o → o                order 2
R = P → S → o                order 3
A = R → o                    order 4
T = A → R → o                order 5
L x y = x       R₂ x y = y
a c   = c L (λu. c R₂ I)
c₁ f h = f (g I) b
c₂ f h = f (h b) (g I).
```

Use the two rows `X a cᵢ = g I` in the temporary b,g of the
[J product](../../../research/fixed_target/child.md). The shared
pure term `λy c. y c` passes both. In the second row the first
projection calls h, which re-enters the same callback with the
second projection.

Consider any edit of this term to `λy c. c (p y) (q y)` where
the two operations are computed without c. Even allowing b and
arbitrary typed rigid symbols, close the extra names by constant
functions returning b. Neither g nor the trial number is available
to the edit. Since y gets the very same closed a, the resulting
binary operation is L, R₂ or constant b. The unary one is I or
constant b. The first test requires L. The second then returns b.
Thus no such edit works, even with arbitrarily many probes of y
in p and q. This says nothing against edits calling c more than
once, or letting its result influence its own arguments.

Run [deletion.py](deletion.py) from the root.

```sh
python3 -B experiments/closed_children_overnight/j_five/deletion.py
```

**PASS** with Python 3.9.6. Six supplies, ten callbacks, two levels,
120 comparisons, 21 original hits and 15 additional hits after the
edit. The script checks two failures when a forbidden name is
available, the two mixed-slot rows, their actual product, and all six
fixed pairs for the two rows. Single rows use both the direct model
and comparison of β-normal η-long forms. The product uses long
forms. Each evaluation has a 200,000 step budget. The checks do
not implement the saturation or verify the general proof in Lean.

**Next question.** Can one use both the callback and the host in a
uniform replacement for two slots while reducing the number of live
function binders? The fixed-pair obstruction requires any such
argument to account for different projections at successive calls.
The [permutation family](permutations.md) uses this fact to force
many simultaneously live pairs.
