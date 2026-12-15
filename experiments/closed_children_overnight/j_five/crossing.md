# Many earlier sites feeding one later selector at J

**Draft ordinary theorem for review.** At order five a single input
to an allocation can be forced to use k! different earlier binary
variables. Their k unary neighbours are all used **before the
receiving site's slot in the same word**. Both facts hold for the
same sites in every solution. This strengthens the
[permutation example](permutations.md) by connecting syntactic
allocation order to the order of uses. The minimum live width of
the family below is

```text
max((k+1) · k! + 2, k · k! + 4)     for k ≥ 1.
```

The one repeated unknown has three direct parameters. The input is
pure with one atom and the target is always `J = λg. g (λx.x)`.
Use [live width](../../../research/width.md) on the β-normal η-long
substitution. The lower bound permits arbitrary extra typed rigid
symbols and a common ambient environment. The upper witness is pure.

The checks of the paths and the return of a saved value adapt
[Takeshi Tsukada's word and ring tests](https://hexagonmath.org/pdf/2612.02069v1#page=33).
The application here needs just the first receiver on one path.
We check a selector on two disjoint channels to prevent a shortcut
through a new allocation.

## 1. Three kinds of input

Use these curried types, with powers for repeated arguments.

```text
S = o → o                P = o → o → o                order 2
E = P → Sᵏ → o           C = S → S → S → o             order 3
A = E → o                B = P → C → o                order 4
X : A → B → C → o                                   order 5
```

Write `λy a r. t` for a long candidate. The three parameters are
a sender y, a receiver a and a reader r. A call of y binds a
binary f and k unary operations. A call of a takes a selector p
of type P and binds three unary operations h, v₁, v₂. A call of
r takes three unary words H, V₁, V₂.

Use b,g and rows as in the [previous construction](permutations.md#the-equation).
Every row must give g I with `I = λx.x`. Write `K u = λx.u`
with x fresh, `Z = K b`, `D = K Z` and L,R₂ for first and
second binary projection. In an outside row put the whole call
under `g (λx. ...)` with x available to the reader and the supplies.
In a direct row use the call itself. Thus the expression tested
in an outside row must return the fresh x. Use the
[C211 product](../../../research/fixed_target/child.md) to eliminate
b and combine the rows. This preserves each solution in both
directions and leaves the order of X unchanged.

In the table give the sender by the arguments it supplies to its
callback Φ, the receiver by the arguments it supplies to Ψ on input
p, and the reader by its body. For a j row let vⱼ take the indicated
value and let the other v be Z. Unspecified v's are Z. The k
entries after the sender's f are all the same in these rows.

| Row | Kind | Sender | Receiver | Reader |
|---|---|---|---|---|
| Prefix | direct | D, Z | h = Z | g I |
| Path | direct | D, I | h = I | g H |
| Exists | outside | D, I | h = K x | H b |
| Word j | direct | D, Z | h = Z, vⱼ = I | g Vⱼ |
| Ring j | outside | D, I | h = jumpⱼ, vⱼ = I | Vⱼ (H x) |
| Back j | outside | D, I | h = I, vⱼ = λu. Ψ (K u) Z Z | H (Vⱼ x) |
| Guard j | direct | L, Z | h = Z, vⱼ = λu. p u b | g Vⱼ |

Here `jumpⱼ = λu. Ψ Z v₁′ v₂′` with `vⱼ′ = K u` and the
other entry Z. Use both j = 1 and j = 2. For each permutation w of
the k slots add an outside row, Seek w.

* Use the [permutation sender](permutations.md#the-equation) for w.
  It starts with f = L. Each unseen slot discards its argument and
  restarts Φ. On the next correct letter it consumes the letter,
  disabling that slot to I. On a wrong letter it disables every slot
  with f still L. On completion it disables every slot with f = R₂.
  In particular newly created senders always start at L.
* Supply `Ψ (λu. p b u) I I` at the receiver.
* Use H x at the reader.

There are k! + 11 rows. The outside binder on Seek matters. An
earlier experimental version used g H there. A restart then placed
one g under another and the positive example failed already at k = 1.

## 2. The common receiver

Under Prefix only calls of y or a can precede the first reader on a
successful head path. Each sends its dead operations and goes to
its callback body, ignoring p if present. No local operation or
external rigid head can give g I. Thus the original syntax has
a spine of senders and receivers ending in a literal `r H V₁ V₂`.
Call these sites the prefix. All row supplies enter the same first
callback and pass no data to the following body except through its
bound names. Hence this is the first reader in every row.

By Path, H has a path under its lambda to its ground input using
only sender and receiver calls and their unary operations other
than the v's. In particular f fails and an extra reader gives a
further g. By Word j, Vⱼ similarly has a path to its own input
using only the two kinds of allocation and calls of vⱼ. Each
allocation on a path goes under the leading binders of the callback
and skips the selector argument. These descriptions refer to the
original syntax. Selector arguments off the paths are unrestricted.

By Exists, the path in H has a first call to an h. Otherwise
it would return b. Let d be the receiver binding this h.

**Ring j forces d to be in the prefix and its vⱼ to be used on the
Vⱼ path.** Initially Vⱼ passes through to H x. At this first h, the
ring restarts the callback at d with h dead and a saved argument
on vⱼ. If d were internal to H, the path would reach this same
first h again with value Z. Indeed no h was used earlier on the
path and the new vⱼ is absent from it. The result would be b.
So d is in the prefix. Restarting there reaches the same reader.
If the Vⱼ path did not use this very vⱼ, it would again pass to H x
and reach the same dead h. This too fails. The two ring rows locate
the same d since its definition uses only H.

## 3. Two guards on the same selector

**Why Back is needed.** An allocation internal to Vⱼ can capture
the word argument and return it early. In the Back j row a Vⱼ
path using a vⱼ from an internal receiver makes that word
independent of its ground input. This contradicts the row.
For completeness, choose the last internal receiver with such
a use. In its callback, deeper internal allocations have no slot
of their own used on this path, so can be skipped. With all older
slot values fixed, write Q for the composition before the first
use of its own vⱼ. On restarting this receiver the new vⱼ is Z.
Its h is never used in Vⱼ. The restart therefore gives Q(b),
irrespective of the saved argument. The initial call returns
Q(Q(b)), also independent of the input. Propagating this fact
outwards, older unary applications preserve independence and
a preceding receiver gets an entire callback independent of the
input, hence also returns an independent result. Sender calls
only pass through.

To see the contradiction even with repeated invocations of the
prefix, compare the outside row with its version using b instead
of x at the base of Vⱼ. With the earlier slots fixed the Vⱼ outputs
are equal by independence. H on that same value agrees in the two
runs since its path has no reader and the supplies ignore selector
arguments. Induct backwards through the prefix, comparing equal
callbacks on every fixed assignment to their bound variables.
The two full outputs agree, yet the changed one cannot produce x
since it has no occurrence of x. Thus no internal vⱼ occurs on
the Vⱼ path. This is the inner-site argument of
[Tsukada, pp. 33–34](https://hexagonmath.org/pdf/2612.02069v1#page=33).

**Return of the guard variable.** Let p be the selector argument at
d. It can use only the context preceding d. In Guard j, the Vⱼ
word must return the variable bound by g. The used vⱼ's in it are
all prefix slots and none can capture this variable. A prefix slot
can return the fresh variable from its argument only by being
identity. Indeed in its long form the only other possible heads are
rigid or g. Applying this observation down the word, every used slot
is identity, including d's `λu. p u b`. We therefore have `p x b = x`
in both guard assignments with x fresh.

**Neutral evaluation.** Replace all prefix unary operations by
distinct fresh variables. Leave the reader neutral too. Use L at
all prefix f's. Inside p supply the following open functions.

```text
y Φ   = Φ L (U₁ Φ) ... (Uₖ Φ)
a q Ψ = Ψ (W₀ q Ψ) (W₁ q Ψ) (W₂ q Ψ).
```

The U's and W's are fresh of types `E → S` and `P → C → S`.
This gives an internal slot access to its own callback. In each
guard all U's and W₀ specialize to constant Z. Each other W
specializes to constant Z in one guard and to `λq Ψ u. q u b` in
the other. Each neutral prefix slot is also Z in at least one
guard. In Seek the U's can implement exactly the permutation
sender's initial slots, including all its later restarts. The W's
can likewise implement the Seek receiver.

Head-reduce `p x b` in this common expression. A free slot head
would give b on at least one guard. A reader head gives g in both.
Any external rigid head or b also fails. Thus the head is x.
We may also leave the second argument fresh because returning
that argument would give b. This proves that the selector returns
its first argument without consulting the reader or any of those
slots.

## 4. Distinct senders are necessary

Record the order of uses of prefix f's in that one neutral head
reduction to x. Concretely, keep each such f as a distinguished
constant with the rule `f m n ↦ m` and record its name on taking
the step. Keep the internal sender's L ordinary. The trace need
not be a path in the unexpanded syntax, since arguments may be
copied. Every recorded f is nevertheless free in the original p.
A change to unrecorded prefix f's cannot affect this reduction.
These are statements about p itself, with its contextual variables
open, before plugging in the particular assignments from a row.

In Seek w follow H up to its first receiver slot h at d. Prior to
this slot, the only possible interruptions are sender restarts.
Each such restart returns to the body of the same site and
discards the later environment. The path to the first h cannot
be skipped, and infinite restarts are excluded by strong
normalization. This also holds for senders internal to H.
No selector argument is required along this path.

For each sender j preceding d, read the sender slots of j on the
H path **strictly before** that first h. Keep the first occurrence
of each index, obtaining a list `sⱼ`. The binary f of j at the
first h is R₂ exactly if `sⱼ = w`. To verify this, take the current
lifetime of j starting at the last fresh opening by y. If a restart
at an older site discarded j, start the count after that restart.
The prefix between this opening and the reader has no slot calls.
In H a restart jumps backwards or repeats the current instruction.
Within this lifetime the first visits to instructions therefore
occur in written order. A repeated slot at j is already I.
This is the [first-use argument](permutations.md#how-replay-moves-along-the-paths).
Because j precedes d, every change to j also rebuilds d. Its h
uses p with the current bindings of the earlier f's.

At d the tested h returns `p b u`, where u is the rest of H.
If no recorded f belongs to a sender with `sⱼ = w`, all recorded
f's still take their left arguments. The neutral reduction from
section 3 specializes to this assignment, with arbitrary unary
slots and reader. It returns b, contradicting the outside row.
Thus there is a recorded j with `sⱼ = w`.

Apply this conclusion to all k! permutations. It is the **same d,
the same p and the same trace** each time. A single j cannot supply
two distinct lists. For each of N = k! distinct senders, its f is
free in p and every one of its k slots occurs in H before the first
h of d.

At the application of a at d these N(k+1) variables are all free,
as are a and r. At the reader the Nk unary slots, d's three
operations and r are free. This proves both lower bounds.

## 5. Attaining the maximum

Nest one sender per permutation in any fixed order. Write fᵢ for
their binary variables. Then call a once with p and a callback
`λh v₁ v₂. r H (λx. v₁ x) (λx. v₂ x)`. Use

```text
p x z = f₁ (f₂ (... (f_N x z) ... ) z) z.
```

In H, read the N groups in allocation order. Within each group
compose its k unary slots in the permutation for that site. Put
h last, applied to the ground argument. Use ordinary right folds
with the first operation on the outside.

The first three rows and both Word rows follow by substitution.
In either direction of the ring, the restarted callback reads
the saved argument on the other channel. Both guards have every
f equal to L, giving p = L. In Seek w the matching permutation
completes and supplies R₂. Other groups disable themselves on
a mismatch. On reaching h we have p = R₂, so h returns the
remaining argument x as required. All terms of the witness are pure.

Before d, a body with j < N senders open has at most j(k+1)+3
free functions, counting y,a,r. This is at most N(k+1)+2. No
occurrence of y remains after the last sender. The subterms of
p use only the N binary names. The reader call uses Nk+4 names.
Its arguments introduce only ground variables, and partial
applications and abstractions add no larger free set. This gives
the stated exact maximum.

## 6. Controls for the two guards and the reverse rows

An earlier version with only the forward ring rows had a gap.
There is a concrete bypass even with **no** sender. Write a sole
receiver `a p (λh v₁ v₂. r H V₁ V₂)`. Choose j and let i be the
other index.

```text
H x    = h x
Vⱼ x   = vⱼ x
Vᵢ x   = vᵢ x
p x z  = a (λu w. x) (λh′ v₁′ v₂′. vⱼ′ z).
```

In Guard j the inner vⱼ′ returns the captured x. In Seek it
passes z. Only Guard i fails. Thus both guards are needed with
everything else fixed. Now change one word to

```text
Vᵢ x = a (λu w. x) (λh′ v₁′ v₂′. vᵢ′ (vᵢ x)).
```

Guard i also passes because vᵢ′ returns x. The only failure is
Back i, by the internal restart. This shows that each Back row
too is needed with the remaining rows fixed. In particular a proof
using Word and Ring alone to establish the guard's conclusion
would be false.

Run [crossing.py](crossing.py) from the root.

```sh
python3 -B experiments/closed_children_overnight/j_five/crossing.py
```

| k | Earlier senders | Minimum width | Rows |
|---:|---:|---:|---:|
| 1 | 1 | 5 | 12 |
| 2 | 2 | 8 | 13 |
| 3 | 6 | 26 | 17 |
| 4 | 24 | 122 | 35 |

**PASS** on Python 3.9.6. For 32 terms, all 482 single rows agree
between β-normal η-long comparison and a three-colour evaluator
using explicit continuations. Each has a 200,000 step limit.
For k ≤ 2 the earlier recursive model also agrees. Up to k = 3
the checks include deleting each f from p and placing h just
before the last slot of each group. For k ≤ 2 they include the
four bypasses above and a receiver internal to H.

All 20 selected packed products ran in the continuation model
with a 3,000,000-step budget each. The first 19 in the smaller
cases also ran by normalization. At k = 4 the earlier recursive
evaluator exceeded its stack and the packed normalization exceeded
its budget. No verdict is inferred from either interrupted run.
The final k = 4 product check uses just the continuation model.
All computations share the same typed constructors. The lower
bound is an ordinary proof awaiting review, with no Lean run.

**Limit.** The argument constrains one common receiver. It need
not use the most recent sender, and after a relevant f changes
it can still enter syntax untested by the neutral reduction.
No general order-five classification follows.
