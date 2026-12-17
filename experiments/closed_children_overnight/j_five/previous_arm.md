# Using a previous arm to split a list at J

**Draft ordinary theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
In a successful call a branching slot can first take
one arm h, then reach g on a different arm j. A return
through h under g can go further than any visit before g.
A second call can instead reach g on h itself and only
then need a different arm. We can now handle both in
the **same** list, even with incompatible first uses
of the slot under g on other requests.

Save a real slot O the first time the required directions
occur together. At another such occurrence we know O
selects j on the continuing requests that need a choice.
We can also test for h. When the saved and fresh calls
disagree, use both pieces of information to decide
which copy to use. The proof must cover all the old
inside requests where O may have picked a different arm.

This gives a computable sufficient bound on simultaneous
local returns with one branching slot and any number of
unaries under [the tests below](#2-hypotheses).
It removes the restriction on how far one can return
after a switch in [the marked position proof](arm_tags.md).
The [example](#7-examples) includes the five losses in
[the first departure calculation](first_exit.md#8-checks).
An extra example makes one remaining test impossible.
There is no unconditional bound here.

## 1. Terms and readings

Use the [preparation](rows.md#3-removing-nesting-from-the-input)
for a pure one-atom problem with unknowns of order at most
five. Equality is αβη. Use long normal forms and simultaneous
substitution avoiding capture, with fresh names in all
copies. With o of order one take arrow order
`max(1+domain order, range order)`. Write

```text
S = o → o       I = λx.x       g : S → o       J = λg.g I
P = oⁿ → o      C = P → Sᵏ → o                 y : C → o .
```

A power stands for a list. Here n ≥ 2 and k ≥ 0.
C and g have order three. J and y have order four.
Abstracting over y gives order five.

Each prepared list needs a common ground term in the
leading parameters, called globals, with a spare b.
There is no direct use of g or of the inside pin p.
Allow arbitrary original multiplicities and nesting.
Use the [spare and closing conventions](uniform.md#1-scope-and-the-spare).
Convert initial inside inputs to before by replacing p by
`g I`. Write q for the resulting number of before requests.
Before we work over b,g and want `g I`. Inside we work over
b,p and want p. Erase g to `λw.b` to go inside. The globals
there are dark, over b alone. Use
[comparison by preservation of hits](rows.md#1-terms-and-levels),
including this shift.

Assume every global binding branching slots has the form
y with its own n,k, after making any ground slots unary
by constant supply and reading at b. Globals with no
branching slots can still have several callbacks.
Write Y for the dark supply of y on a request. The
unproductive constant b cannot succeed. Write c for the
argument at a successful call of Y after specializing
older variables, and c⁻ for its erasure. Write Πᵢ for
the i-th projection, D for a constant miss at b and H
for a constant hit at p inside, at the slot's arity.

Use the [sparse rule](sparse.md) and the
[reading of a branch](arm_tags.md#2-an-arm-and-its-word-of-positions).
When a requested g comes from the head itself we can
drop that before request and keep just its inside tests.
Otherwise we may take the head dark. On each before
success of Y there is a quiet vector δ of projections
and misses giving `c δ = g I`. It suffices with the
inside positives of c⁻. Reduce repeated slot queries on
a path, including under g. A constant would already have
stopped. A projection takes its earlier arm. Trim δ to
the path to g and from there to the bound x. The directions
on this path are [intrinsic](retry.md#2-the-projection-is-intrinsic-to-the-call).

Here f denotes the P slot and r the list of unary
slots. Write `U z` for applying a word U of the unaries
to z, outermost first. If f occurs before the surviving
g we say it is early. The shape up to g is then

```text
U (f (V₁ z₁) ... (Vₙ zₙ)).
```

Each U Vᵢ has no repeated letters. The quiet arm j
leads to `zⱼ = g (λx.T x)` with U Vⱼ T repetition free.
We may put b at the other ends. This preserves the
quiet hit and the erasure. Let h be the first arm read
using Y. In particular on independent ground names aᵢ,

```text
Y (λf r. U (f a₁ ... aₙ)) = aₕ .
```

To see this, put separate unary tags at the beginnings
of the arms and apply Y. With tags deleted the answer
is `g I`. The first arm tag must occur on the way to
that g. Replacing the tags by constants at the names
proves the formula. These definitions also work inside
for a success still reaching f, with b or p ends.
For a successful word ending at g or p before f we
need no h. Its inside stops are in U alone.

## 2. Hypotheses

Use a fixed dark representative for each supply. Impose
these two requirements at each y.

1. For each Y, inspect the long body with its formal
   callback free. Require one of the following.
   * **Projections.** At every invocation of the callback
     the f argument is a literal projection. Its direction
     can vary within Y.
   * **One direction.** Fix one i for this Y. Each such
     argument is Πᵢ or ignores all its own ground binders.
     Constant misses are allowed.
2. Apply just the [second test on marked positions](arm_tags.md#4-two-finite-tests)
   with its before bullet restricted to **j=h**.
   Keep its inside bullet in full. More explicitly, for
   each ordered pair i,h of distinct arms one ground
   expression in Y, a callback, saved unaries and b must
   hit on the following inside assignments.
   * For an early before success with j=h give it c⁻ and
     each shift's unaries from a visited stop on i. Include
     visits below g in the result.
   * For each common shape with a first arm h, take
     [the inside list B](arm_tags.md#an-inside-list-that-works-for-longer-readings)
     cut at the largest position visited on h. Give the
     expression each successful pruning still starting
     U then f and the unaries of every stop on i in B,
     even when that stop misses on the pruning.

The same expression must serve all supplies of y for
the pair. These are finite requirements. We can list
the shapes, prunings and before continuations and use
[inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization for the second test.
Use the [finite tables](rows.md#2-computing-the-finite-data)
and the chosen representatives throughout. In particular
all occurrences in a supply are checked after specialization
and normalization. There is no syntax test on a witness.

## 3. A previous arm

Consider an interval on a syntax path during which the set
Q of continuing before requests stays unchanged. At an
occurrence of y form a key consisting of y and, per request
in Q, the early direction j if there is one and a blank
otherwise. Do this after ruling out a loss at the head.

The first time a key occurs keep a full raw block by using
the original y with its actual callback. Call the P
variable it binds O. Keep O in scope for this key until
Q decreases. Use these choices of sufficient moves.

* In the projections case we can require **every** new
  entry of O to be a projection. Indeed replace the
  formal callback in Y by n separate formal callbacks
  on just the unaries, using number i at each literal
  direction i. Apply the sparse rule there to the
  arguments `λr.c Πᵢ r`. Translate the tests back by
  including Πᵢ. Inside use the same restriction of the
  callback and its positive tests. Substitution proves
  sufficiency on the original type. On each early
  before request O is j by uniqueness.
* In the one direction case use ordinary moves. On
  every early before request O is again j. For those
  supplies we will not need to consult O.

This choice is for the dark head. Restoring g in a
head can only improve the result. O is a raw variable
on every descent. On a later shift a projection stays
a projection. Older inside entries persist as well.
We can restart the group count when keeping this
block, retaining any earlier O's for the other keys.

## 4. Splitting with O

At another occurrence with this key give each continuing
request a label. For early j different from h the label
is sideⱼ. For everything else it is main. Suppose at
least two labels occur.

Use separate holes main, test and sideᵢ of type C.
Here F,R are an outer block and f,r are fresh. In a
probe use further fresh binders u,w. Write Kₙ for
the n-ary constant constructor. With O in scope put

```text
y (λF R. y (λf r. main X s))

sₐ z          = Rₐ (rₐ z)
X z₁ ... zₙ   = F (v₁ z₁) ... (vₙ zₙ)
vᵢ z          = f Gᵢ₁ ... Gᵢ,ᵢ₋₁ z Gᵢ,ᵢ₊₁ ... Gᵢₙ

P(a₁,...,aₙ)  = y (λu w. test (Kₙ (u a₁ ... aₙ)) w)
Sᵢ            = sideᵢ Πᵢ R
Wₗ            = sideₗ Πₗ r
Eᵢₗ           = O (Sᵢ,..., Wₗ at i,..., Sᵢ)
Gᵢₗ           = P (Sᵢ,..., Eᵢₗ at i,..., Sᵢ)         i ≠ l .
```

The notation for the probe P is local to this display
and proof. Use Y at y. Inside fill all holes with c.
Before use c only in the designated hole, c⁻ elsewhere.
Test therefore always has the shape up to the first g
or p. If that starts U then f, the probe selects h by
section 1. Thus on a disagreement of outer i and
fresh l, when O projects, the rule is

* take **fresh** Wₗ if i=h and O projects to i,
* take **outer** Sᵢ otherwise.

This is a term on the supplied slots. The labels are
for the proof of which occurrence can supply g, with
no test of a ground value during evaluation.

### One direction

If all f arguments ignore their own arguments or project
to a fixed i, there is no such disagreement. Formally
restrict the formal callback to `λv r.c (λz₁ ... zₙ.v zᵢ) r`
where v is unary. Y factors through this restriction by
writing its constants and projections that way. Apply
this to the two calls in the display. At the restrictions
on F and f only their i-th arguments are needed. Thus
all G terms disappear. Also the only possible early
choice is h=j=i.

Use the same quiet vector twice and the inside stops of
the single path on these unary arguments. To see why
these suffice, on unary slots only the path is a word
to g followed by a word to x, or a word to p. Its
inside positives are generated by the stops before g
or p and the endpoint for p. With a saved stop use
the fresh stops or endpoint for the word up to that
stop ending at p. The latter word succeeds under the
restricted Y by cutting at this position, or by putting
`g := λw.p` and shortening. A hit in either copy then
answers. With the saved quiet vector all required
letters pass, including on the way to x.

### Preparations for varying projections

Now we are in the projections case. For the outer
application take the [visited tests](first_exit.md#3-tests-at-visited-slots).
Briefly, tag the slots above g or p in the reduced callback.
Include a stop at each such position visited anywhere
in the result, and inside also the actual p endpoint.
A stop projects up to that position, gives H there and
misses elsewhere. Before take δ too. These tests
suffice. Unvisited positions can be cut to b without
changing the tagged answer. The remaining inside
positives and the quiet test suffice by the sparse rule.
Before we can use the version with only the selected g
and with path T under it. We use the original callback
in the holes. All needed tests and its erasure are
unchanged by discarding the other g's in this argument.

At each outer inside test α, including a shift, we have
`c α = p` inside or `c⁻ α = p` on shift. Until the end
of its path the outer slots project. An outer H wins
even against a fresh miss. If all disagreements on
the path give Sᵢ the fresh callback just follows the
path to p, with p also on every other arm. This suffices
by the [path fact](first_exit.md#3-tests-at-visited-slots).
In detail, before a shift first put `g := λw.w p` to
retain visits on both sides of g. Cut at the mark
to p and raise every other arm to p. Inside just
cut at the mark or use the endpoint and raise the
other arms. This also handles a stop before or at f.
No knowledge of the old O beyond projection was used.

### Taking the fresh answer at an outer inside test

The exception is α projecting at f to h with O=h too.
Then α reaches an actual p end on that arm inside,
or stops at a letter of Vₕ. Look at the resulting
callback on fresh slots.

* Up to f all outer letters pass. Fresh f constants
  answer as usual. On each fresh projection l different
  from h, Wₗ restores exactly the l-th branch of the
  actual callback inside or of the erasure on shift.
  In Wₗ the prefix U runs twice in the whole expression.
  A constant on its first use already stopped the word
  and otherwise both copies pass.
* At h the fresh letters run to the specified position.
  The outer stop cuts **before** the letter to p, or
  the actual endpoint is already p. Thus only this
  branch changes, by such a cut.

Inside this improves c. On a shift this case can arise
only when j=h since O=j for every early before request.
Every shifted stop on that arm lies before its g in
the written callback. The new callback improves the
one obtained by keeping just the surviving g and
putting `g := λw.p`, since it cuts the same arm earlier
to p. So the inner application hits in both cases.

### At the outer quiet test

If the callback starts U then g, only U can be needed
on shift. Use the original sufficient list again fresh.
On the two quiet vectors all projections needed below
g agree and all required unaries pass. There is no
need for a reply at a disagreement.

For early f the outer vector δ takes arm j and O=j.

* When j differs from h, every disagreement with j
  gives Sⱼ, which is `c δ = g I`. The inner application
  therefore has the callback following U to f, with
  `g I` on every other arm. After the j-th projection
  the remaining unary word on b in the erased main
  can only improve b. The callback with b there
  already succeeds by the defining equation for h.
* When j=h, the fresh alternative is used on every
  other arm. It restores exactly the other erased
  arms, with U repeated harmlessly. On h the outer
  unaries pass throughout Vₕ and T. The fresh
  callback therefore meets the original quiet test
  and all positive tests of the erasure. In particular
  a visit on another arm below g can still return x.
  The inner application hits.

Together these comparisons cover the entire sufficient
outer list. They prove the claimed hits with g retained
only in the designated hole on each before request.
The display is one fixed operation, of order four
on the holes once y and O are provided. In applying
the sparse rule on it take y dark and the actual raw
O. On each before request the erased holes alone
cannot generate g. Thus the only new before test
can be taken at the designated hole. All other tests
are inside tests of the original argument. We may
copy its proper body into the holes and allow all
slots to stay in scope. Every child has strictly
fewer before requests.

## 5. When the labels agree

If all choose one sideⱼ they all use f early, each
in direction j. Apply the [restart at j](retry.md#3-restarting-on-a-mismatch).
A fresh f projecting differently restarts with f fixed
to that projection. This preserves every inside
assignment. The quiet tests use the chosen direction.
Only unary parameters need to be passed and j is the
only new written projection needed for f in each child.
The same restart works with no early slots if all uses
first made under g agree.

Otherwise all labels are main. This is exactly the
part of the [marked position argument](arm_tags.md#5-the-two-calls)
where every early j equals h. Its first test is vacuous
on these calls. The required replies are just those
of section 2. We recall the invariants to explain why
the other cases of that proof are unnecessary here.

Group the inside rows on one dark input by compatible
projections of the older **written** variables. That is,
no variable may have two different projections in a group.
Constants are allowed. Reserve a separate group per before
request on its erased input, requiring compatibility also
with its older quiet projections. Hence the specialized
callbacks in each group are prunings of a common tree.
Keep the first full outer block of the marked position
operation for each record, which gives the current
before shapes and the common shape and list choice
per numbered group. The inner application can pass
just unary proxies to the original body.

In this operation the fresh unaries go **first**.
On disagreements out of the saved first arm take
the actual fresh answer. On a saved stop on i against
fresh h take the reply of section 2. This covers both
actual shifts from before and the longer list B at
placement inside. On agreement at h the saved letters
pass as far as needed. On a later occurrence use just
the inner application. For the latter reply one can
now take any common term for the current parent inside
rows. A quiet saved vector on an early request has
direction h already. A before callback starting U then
g has no shifts after U. These facts explain why that
common term is needed only inside. The full
[reuse proof](arm_tags.md#6-reuse-and-termination)
applies within each interval between changes of groups.
In particular only h is ever required as a new written
projection where the saved control is used. In all
these arguments the physical parameters of the term
may improve the written ones, including on shifting.

## 6. A computable bound

Charge a promotion when keeping a full raw block for
a new key and start a fresh set of ordinary groups.
This permits disagreements in the raw block. Also
start afresh after a strict loss of before requests.
Do **not** forget earlier keys or their O's on group
changes unless Q decreases. If nᵧ is the arity at y,
upper bounds on the key count per fixed Q and the
number of these changes on a path are

```text
P₀ = sum over y of (nᵧ + 1)ᵠ
L  = q + (q+1) P₀ .
```

Take B₀ at least one bounding the number of possible
inside assignments of a full new block, including
those of fixed operations. Use the maximum product
of arities plus two, with the addition in each factor.
The ordinary groups then need at most c_L numbers where

```text
c₀ = 0                 cᵢ₊₁ = B₀ (cᵢ + 2q).
```

Indeed at a change take the ordinary groups, up to q
reserved groups and up to q sets of new shifts, each
refined by the one block in its child. Count the
[marked position records](arm_tags.md#6-reuse-and-termination)
on c_L ordinary numbers and q reserved numbers, allowing
absences, say N records. Thus a sufficient promotion
budget on a path is

```text
d = L + (L+1) N .
```

The full place for a new key uses a raw y. In a split
the extra O in the operation is one of the promoted
variables, which may be used as a global in all the
children. No operation asks for a computation at a
larger original body. Copied arguments descend to
proper written subterms. A local projection sends
a row to one child and a hit discharges it. Strict
losses can use full blocks and decrease Q on every
child. These observations give the induction on before
count and written size, with inside-only ends treated
by [inside synthesis](cuts.md#2-a-finite-obstruction).
For fixed d all implementations belong to the syntax
of [bounded promotion](promote.md#6-termination-and-scope)
and [the unary procedure](colours.md#6-the-finite-calculation).
For the auxiliary inside solutions this uses their
bounded shapes apart from words of older unary names.
The finite search is sound by expanding the operations
and complete by this induction on passing lists.

Use zero on rejection. On acceptance print the witness,
expand, undo padding and apply the spare convention.
For pure solutions also test inhabitation of all the
original unknown types even on empty lists, replacing
the spare by the corresponding long inhabitant body
with fresh binders. This can only improve hits. Let
e be the resulting long ground-head height. For M at
least one bounding the number of children of one row
in the [original moves](tokens.md), a computable
sufficient bound on simultaneous local returns is

```text
q Mᵉ .
```

This bounds all descendant rows across a cut. Take
maxima over preparation alternatives and add for
simultaneous lists. This argument makes no efficiency
claim. It obtains a bound **after** the separate
terminating calculation.

## 7. Examples

For a binary f and unaries r,t write L,R for the
two projections and K for the unary constant constructor.
In the following formulas i,j are distinct. Take all
22 supplies on c listed below, in arbitrary mixtures
and with arbitrary repetitions.

```text
12     c v                                 v any quiet triple
 6     c D (K (c i I a)) D                 i = D,L,R     a = D,I
 2     Aᵢⱼ c = c i (K (c j D (λx.c i I (K x)))) D
 1     Xᴿᴸ c = c R (K (c L (λx.c R I (K x)) D)) D
 1     T c   = c L (λx.c R D (K x)) D
```

The first two lines use at most one direction each.
In the other lines all f arguments are projections.
Use the [replay](arm_tags.md#a-useful-term-for-the-second-test)
at h=R on saved L and `saved_t b` at h=L on saved R.
The [program](previous_arm.py) checks the second
hypothesis for the extra A,X terms. It uses the
earlier T check. To see the critical choices directly,
at A and X an invocation from a nonempty U can
start only via r. In A this meets D at r in the
next call. In X it can force the third call already
in U. Here U must be r alone to read an arm. A
further switch from R via t resumes the L branch
of the second invocation, where the remaining
t is D. Such a switch cannot precede a further R,
nor can t transmit a variable newly bound on R
in this case. With U empty, if an A or X reading
ends at the original arm, an off-arm visit must
precede g.
Indeed the first r restarts at a constant independent
of its argument, so it cannot transmit x under g.
This gives the replay at h=R. In A with h=L only
t on R can lead to a further visit on L. Its only
other unary is D. In T only t can return the
enclosing ground argument. Thus the indicated
reply at h=L works even for the longer saved lists.

For Aᴸᴿ and T take respectively

```text
c₁ f r t = f (r (t b)) (g t)
c₂ f r t = f (g r) (t b).
```

Both give `g I` and both first read L. In the
first, g appears on R. Under g a further visit on
L goes through r to t. In the second, g appears
on L and r under it needs R to return x. The
first requires side_R and O=R, the second main
and O=L. Neither assigning priority always to
the outer call nor the earlier cut at the first
arm handles these two calculations together.
Other requests may still require opposite first
uses of f below g, for instance literal supplies
at L and R applied to `g (λx.f x b)` and
`g (λx.f b x)`. Supplying the desired callbacks
in a further parameter e gives a common term
`y e` for the separate requests.

### Why one more reflection blocks the reply

Add the reflected Xᴸᴿ. Consider its common shape and
one pruning

```text
f (r (t z₁)) (r z₂)                 f p b .
```

The reading starts (L,0), (R,0), (L,0), (L,1).
The saved list B includes (R,H,D). The pruning
succeeds on Xᴸᴿ but fails this stop. For the
same pair R,L take T on c₂. There is a shifted
stop (R,D,H) on the erased callback `f b (t b)`.
Thus one ground expression of section 2 would
have to give p on both of these data.

This is impossible. Relate two inside ground values
if they are not both p. Extend to functions by
mapping related arguments to related answers, at
all types. The relation is preserved by every term
over b on related assignments, by induction on terms.
The pairs of saved unaries (H,D) and (D,H) are
related. The callback pair is also related. Both
are instances of `λf r t.f z (u (t b))` with
`z = (p,b)` and `u = (D,I)`. To see that Xᴸᴿ
and T are related, use the common term

```text
λc.c L (λx.c R (λz.c L I (K z)) (K x)) D .
```

It is related to itself since it uses only b.
Replacing `K x` on the right arm by D in the first
copy gives Xᴸᴿ. Replacing `λz.c L I (K z)` by D
in the second gives T. Both changes can only
remove hits on any fixed inside argument, by
monotonicity. This proves the relation on these
two supplies. The expression would now give the
forbidden pair (p,p).

This rules out precisely this common reply. It
does not rule out using more parameters, changing
the list B, or another bound on this family.

## 8. Checks

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/previous_arm.py
```

* The [program](previous_arm.py) tests all 344 before
  and 150 inside callback tables of
  [the finite calculation](asymmetric.md#8-reproduction-and-limits)
  on the 22 supplies. That gives 10,868 original
  applications. On the successful cases it tests
  2,781 before and 1,494 inside choices including
  the previous slot. All pass. In 34 switches
  giving g only to main fails.
* For the new A,X cases it checks 484 successful
  prunings and 23 early successes with j=h. There
  are 144 saved off-arm comparisons on the prunings
  and six on the early successes. Twelve saved
  stops miss on the actual pruning. The program
  checks both demands of the obstruction as well.
* There are 35 controls at two consecutive calls
  including four losses on forcing the wrong
  previous slot. In the two-call examples the
  two local continuations are composed under
  the surviving g. The program checks three
  positive and four negative products at J.
  Single rows use typed long normalization,
  the three-value observer and head reduction.
  Products use typed long normalization.

These checks do not implement the unbounded
search. The general implication from the tests
is an ordinary proof for review. There is no
Lean verification or independent review of this draft.
