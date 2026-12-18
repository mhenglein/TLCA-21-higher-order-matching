# The first probe on a packed input

**A return bound at J with a syntax test alone.**
Use one productive parameter with one callback. One can
first [pack the parameters](uniform.md) to get this
form, then apply the test to the **packed** data.
The word calculation with [stops at placements](cut_bound.md)
then needs no extra hypothesis about initial emissions.
We give the precise test below. We also give a further
case of separation by restarting at just one slot.

This is an ordinary mathematical draft for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It does not establish that every packed input passes.

## 1. Test

Take o of order one,
`ord(A → B) = max(1 + ord(A), ord(B))`,
`g : (o → o) → o` and
`J = λg.g (λx:o.x)` of order four.
Use long αβη forms, simultaneous substitution
avoiding capture and the [open or pure
conventions](uniform.md#1-scope-and-the-spare).
Unknowns have order at most five. Repetitions
and nesting are allowed. Work on one
[prepared list](rows.md#3-removing-nesting-from-the-input),
converting initial inside tests to before
as in the packing lemma.

Use a single parameter Y of type `C → o`,
where C takes slots of types `oⁿ → o`,
n ≥ 1, and returns o. Assume at least one
branching slot, of arity at least two.
This gives orders 3, 4 and 5 for C, the
parameter and an abstraction over the
parameter respectively. A packed instance
has only binary slots. Use the spare b.
On every request require productivity on
a constant callback, before and on erasure.
For the packed supply this is immediate
from its body. In general the required
test here is that, with z a fresh ground
name and u the block of slots,

```text
Y (λu.z) = z .
```

Use the actual supplied terms. This
equation survives any substitution into
z avoiding capture. Later interior tests
use the erased supply of this same global.
The full slots of bounded steps are
additional parameters at those tests.

On each nonempty subset of the before
requests take independent before successes
of the **darkened** Y as in [the Exit
test](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours).
Use the quiet path to the surviving g,
then to its bound x. At a slot distinguish
the following first uses.

* A first use **on the way to g** is
  recorded in ρ, with the projection used.
* A first use **under g** is recorded in τ,
  with the projection used. Do not record
  a repeated query from ρ here.

These are computed on the reduced tree
with repetitions deleted as in [the
intrinsic path proof](retry.md#2-the-projection-is-intrinsic-to-the-call).
Each slot has at most one such direction
per request. A slot is compatible below
g if the directions in τ agree where
present. Say its combined directions
agree if those in ρ and τ together
agree where present.

Use any case already covering this
choice in the Exit test. In addition
allow the following.

> At some slot compatible below g,
> its combined directions do not agree.

In this additional case use a bounded
split. The finite test must cover **all**
choices as in the earlier test. One
can overestimate them by the given
independent enumeration. Equivalently
our policy only needs the cases actually
reached in coverage if they are known
by another proof. We make no claim that
the test before packing implies the one
after packing.

**Claim.** If the test holds there is a
computable sufficient bound on simultaneous
local returns. The proof uses the ordering
and payment lemmas of [the bound with
stops](cut_bound.md), including its treatment
of changes of readers.

## 2. Restart and the designated copy

At a continuing head let M be the written
callback. On each before colour use the
I,D assignment of [the coverage
argument](choice_words.md#why-every-written-solution-is-covered).
It puts identity on the old letters of the
required pair and a miss elsewhere. The two
selected positions giving ρ and τ are
unchanged from the identity test. Use a
quiet sufficient test δ there. Its path
uses those directions.

Choose a subset E of branching slots
compatible below g. At each of them choose
a preferred arm j matching τ wherever
required. Apply the [restart
construction](retry.md#3-restarting-on-a-mismatch)
on E only. For clarity the expression
uses holes indexed by partial assignments σ.
A fixed slot has its literal projection.
An unfixed edited slot presents a unary
proxy to the hole, to be used on the
preferred arm. On receiving z the proxy
calls the actual slot, giving it z at j
and a restart with that slot fixed to k
at each k ≠ j. Other slots are passed
unchanged. Use the appropriate instance
of M in every hole, starting at the
empty state. This is a finite operation
since each restart fixes a new slot.

On the quiet input of a request the state
that supplies its g is exactly

```text
σ = { s ↦ i : s in E first used on ρ with i different from jₛ } .
```

Indeed follow ρ. Up to the first unfixed
mismatch its projection choices are the
old ones. At the mismatch the proxy ignores
its argument and uses the larger state.
Each previously fixed slot agrees with
the quiet projection. Starting again
therefore reaches the same path, passing
all earlier mismatches. This continues
through precisely the stated ones. No
mismatch under g remains by choice of j.
A repeat along the path uses its earlier
choice, including through the binder.
The final hole supplies the quiet hit.
In every preceding state evaluation went
to a restart before reaching a g.

In particular keep g only in the designated
hole at this request, erasing the other holes.
The quiet calculation just proved still
works, and erasure has no effect on any
required inside tests. Inside, on every
tuple, restarts preserve the original
callback, since any first mismatch before
an inside answer restarts at a state that
agrees with the given projections. This
holds also for pruned callbacks at arbitrary
assignments of the older letters. The
[sparse rule](sparse.md#2-the-finite-menu)
now gives the designated before success
and the required inside comparisons.
This is an argument with the particular
old argument in the holes. The replacement
of those holes by stronger descriptions uses
[the join or unary coverage proof](bounded_choices.md#stronger-descriptions-of-the-children),
with fresh binders at every copy.

For the extra case of section 1 take E
to be just the slot in the test. If τ
is empty there choose as j one of the
different ρ directions. Otherwise take
its common τ direction. There is a
request with a mismatch and one without.
Thus there are at least two designated
states. Use the bounded join on these
holes, retaining **all** their actual
parameters as full globals in the
respective children. Each child loses
a before colour. The other branching
slots need not be compatible. This
case uses no one-child analysis of a
partial restart.

For a restart using **all** branching
slots with τ compatible everywhere,
different states again give a bounded
join. If the state is the same on all
requests one can ensure it is empty.
For each slot fixed in that common
state change j to the specified fixed
value. Every such slot is first used
before g, in that same direction on
every request. None has a τ constraint.
Every remaining used slot was already
aligned. Run the restart proof again.
Now the designated hole is the **initial
one on every request**. It binds only
unaries. We use the one-child operation
with that hole continuing and all other
states handled by the bounded descriptions
of inside sides. Those sides are still
needed for correctness on shifts and
inside tests.

It would not justify this last step to
assume that an arbitrarily chosen common
hole was reached without first reading
a side. The change of preferences takes
care of precisely this issue.

## 3. The only unbounded heads needed

Use the [single-prefix lemma](uniform.md#3-a-single-prefix)
on a successful written body, **before**
the word reduction. The same proof works
with different positive slot arities since
it uses only projections and constants.
We can take a prefix of calls to Y followed
by a tree using just b and the local slots.
There is no given bound on its length.
This is a coverage choice, not a test
on what an arbitrary solution must look
like. If desired one may instead use the
binary packing throughout.

At a recursive call with a nonempty
before set, a tree with no Y left cannot
suffice. All earlier full local inputs on
a quiet before request are projections or
misses. Older letters are identities in
the initial before check. No fixed
projection or unary proxy has its own g.
Thus the remaining head in the written
prefix must again be Y. Descending into
the proper callback body under one full
block leaves the rest of that prefix.
Giving slots fixed projections, unary
proxies or intended directions at this
descent affects only the final local
tree. It cannot introduce an original
Y application. In particular no
application of a retained full local
as a head with a further original Y
below it has to be turned into an
ordinary operation. If no before
colour is left use [the bounded inside
description](choice_words.md#3-small-descriptions-of-the-sides).

Use the syntax induction of [the word
reduction](choice_words.md#why-every-written-solution-is-covered)
on that prefix. At a loss, separation or
raw promotion it uses a bounded operation.
The new case in section 2 is also a
separation. Neither the additional case
nor the change of preferences adds
an unbounded class of promotions.
The original decrease on before colours
and the [finite accounting of
keys](choice_words.md#what-is-bounded)
still apply. The newly built expressions
involving probes and sides are not new
original prefix layers for this induction.
Each recursive hole receives the original
proper remainder with the stated slot
substitutions. A side used only inside
can be replaced by its bounded description,
including any of its old letters with
their obligations.

The unbounded applications on this
coverage choice therefore need only
the following heads, with any free
diagonal prefix represented in a gap.

1. The [double call with a probe](choice_words.md#the-expression)
   when the first-child condition holds.
   Its comparison form is
   `Y (λF.Y (λf.M X))` with the reading
   substitutions. All the auxiliary
   arguments, including A, occur inside
   the block supplied to M. The empty
   probe replaces the continuing child
   with the constant at a fresh name z.
   It gives `Y (λF.Y (λf.z)) = z`.
2. A restart of all branching slots with
   the **initial** hole continuing. In
   the empty probe this hole ignores all
   its arguments, including the proxies
   containing all subsequent states.
   Thus the result is `Y (λu.z) = z`.

In both equations the side letters were
left **free**. There is no initial ordered
emission, even a mark, and no initial
stop. These equations use productivity
also at the dark Y. They also hold on
a separate inside colour. The full slots
brought in at a bounded step change
neither equation. There can be arbitrary
emissions at actual placements, including
at stops on the allowed words. This
proves the hypotheses of [the bound
with cuts](cut_bound.md#1-statement-and-hypotheses)
on a sufficient coverage policy. Soundness
uses the actual applications with all
slots restored. It does not require
the printed expression itself to be
a single prefix.

Apply that bound and restore any original
parameter list by substitution, normalizing
again and using the separate pure inhabitation
check when required. After a positive
decision one may equivalently enumerate
for a witness to the original list. For
Q requests, maximum ground-head count e
on a branch of this final long body and
M ≥ 1 bounding the child tests from one
row, use [the original estimate](tokens.md)
`Q Mᵉ`. Use zero after rejection.
This proves the claim.

## 4. A remaining pattern

For a failing choice of successes every
slot with compatible τ has just one
direction among **all** its path uses,
if it is used at all. At least one slot
has conflicting τ, and some position on
a path to g has a first visited child
different from the chosen direction. The
mixed cases still require attention. For
example the slot at such a position might
have conflicting τ on *other* requests.
One cannot set one preferred arm there
on the strength of its use above g in
the current request. And a mismatch at
one of those other requests under g could
lose the bound variable. This argument
should not be applied at such a slot
without checking the hypotheses.

## 5. Example and checks

For a small restart take three binary slots f,h,t.
Let the supply apply its argument to R,R,L,
the right, right and left projections. Use
the callback

```text
λf h t. f b (h b (g (λx.f b (t x b)))) .
```

This is a local calculation after specialization.
The repeated f under g has already projected.
With preferred arms L,L,L the two restarts
first fix f to R and then h to R. The
designated hole has both fixed. If these
are the common mismatches, change the
preferences to R,R,L, so the initial hole
supplies the answer. Choosing R for t
instead would demand a restart under g.
The new expression there cannot supply
the x bound by that g.

Run `python3 -B packed_heads.py`. The
[control](packed_heads.py) checks all
three-request lists of first uses at
two binary slots, including unused slots.
It tests 12,000 applications of the
one-slot split. For compatible choices
of both preferred arms there are 13,248
separations and 3,136 common states,
including 220 changes to a nonempty
set of preferences.

The program also checks 512 typed
designations including eight successes
requiring two restarts, 16 designations
on nested examples and 56 empty probes
with the auxiliary letters left free.
The probes test the actual long forms
against z. These finite checks are not
a Lean proof or a test of every input
of the sufficient condition.
