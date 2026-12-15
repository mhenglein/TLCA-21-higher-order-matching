# An exact lower bound on simultaneous local returns at J

**Draft ordinary theorem for the original single-source moves.**
With seven fixed starting requests and k ≥ 4 unary inputs to a
callback, the minimum possible peak number of simultaneous local
returns can be exactly **6k−1**. Every successful derivation reaches
this lower bound while a before request is still present. There is
a derivation attaining it even counting the inside-only part. The
minimum peak counting **all** rows is 6k+1.

In particular the number of starting requests and the order alone
cannot bound this search. The example also rules out simply moving
the head supplying the before answer to the root. It does **not**
rule out a computable bound depending on the full input. The
arity grows. It gives no lower bound on an augmented search such
as [the one comparing presentations](orders.md).

The [earlier example](tokens.md#5-many-return-tests-can-be-necessary)
forces k tests at a specified move on a specified argument.
Here the heads, the argument, the use of other copies and the
locations of the sources may all be chosen by the solver. The
argument uses the order of first occurrences, related to the
[permutation tests](permutations.md). It uses the project's
[identity-child product](../../../research/fixed_target/child.md)
to package the starting requests.

## 1. The input and the measure

Use one atom o of order one, arrow order
`max(1+domain order, range order)`, αβη equality, long forms and
capture-free substitution. Let k > h ≥ 3. Let Π consist of all
permutations of the first h positions, extended by the fixed suffix
h+1 through k. Write r = h!. We prove the formula **rk−1** for
local returns and **rk+1** for all rows. Take h = 3 for the claim
above.

```text
S = o → o                     order 2
C = Sᵏ → o                    order 3
U = C → o                     order 4
X : U → C → o                 order 5
J = λg.g (λx.x)               order 4
```

Write I for unary identity, `K z = λx.z` and `Z = K b` with b the
spare. The two leading parameters of a solution are called d and y.
Use [the two levels](rows.md#1-terms-and-levels). In one before
request q ask for `g I` with these supplies.

```text
d₀ c = c I ... I
y₀ F₁ ... Fₖ = g (λz.F₁ (F₂ (... (Fₖ z) ...)))
```

For each π in Π ask for p inside on the following supplies,
where p is the fresh ground pin. Write πⱼ for the letter of
rank j and rank(i) for the position of letter i in π.

```text
yπ F₁ ... Fₖ = F_{π₁} (F_{π₂} (... (F_{πₖ} b) ...))
dπ c = Rₖ(c)
R₀(c) = p
Rⱼ(c) = c v₁ ... vₖ
   vᵢ = I                 if rank(i) < j
      = K (R_{j−1}(c))    if rank(i) = j
      = Z                 if rank(i) > j
```

These formulas abbreviate finite pure syntax with b,g or b,p
as indicated. In particular πₖ = k for **every** track.
A simple common answer is `λd y.d y`.

Count [single-source derivations](tokens.md#2-a-smaller-kind-of-move)
starting with exactly these r+1 fixed applications, a before
request on q and one inside request per π. On q only y can supply
the original hit. On π only d can. Erasure removes the source.
A **local return** is a row with dark globals and a single local
constant hit. The peak is the maximum number of these rows at any
one ground subproblem. Count distinct rows, allowing duplicate
rows to be dropped. The all-row peak additionally counts rows still
seeking their original global source. We do not use new auxiliary
columns, arbitrary splits, or replacement of entire mixed cuts.
The lower bound applies even if an inside-only cut may be solved
immediately by a different decision procedure.

Inside, the erased tuples of different π are distinguishable.
To tell two yπ apart take a pair in opposite order, give one
constant p and the other constant b, and give all other inputs I.
The yπ do not change on erasure. Thus returns on different π
cannot be identified as duplicate rows.

The rows can be given as ordinary tests of X, under `g (λp. ...)`
for the inside tests, and combined into a pure equation at J by
the cited product, which also eliminates b. The count is for the
fixed applications **before** packaging. It is not asserted for
every possible preprocessing of the packed equation. The lower
proof permits unrestricted substitutions. Extra names and extra
atoms can be closed to spares and o as in the two-level reduction.
The upper proof prints a closed pure answer.

## 2. Reading one callback

Normalize an inside argument c with its unary inputs left free.
It is a word on these inputs ending in b or p. For the next
calculation also allow free *outer* unary names in the word,
or an outer ground endpoint. In `dπ c` the outer call Rₖ
transmits through all own letters except k.

* If k is absent, delete the own letters and keep the other
  names and endpoint.
* If k occurs, consider the first readings of own letters up
  to and including that first k. The surviving endpoint is p
  exactly for the full list π, and b otherwise. Keep all outer
  unary names preceding this first k in their original order.
  There can be extra copies of names from that prefix, which
  have no effect on the order of first readings.

Indeed the first k starts R_{k−1} on the **same** word. At
stage j < k the first own letter of rank at least j must
have rank j. Otherwise the value there is b. Such a letter
exists since k occurs. Successively the first occurrences of
the last two, last three and so on must be in the indicated
order. If all tests pass the endpoint is R₀. Each restart reads
only a prefix ending no later than the first k, so all additional
outer names have been seen already. This calculation also works
for erasure, with R₀ replaced by b. Outer names are left free
here. Assigning them later may itself stop a word.

For a grounded inside c, let Tⱼ be the test with earlier letters
I, πⱼ constantly p, and later letters Z. The k such tests suffice
for `dπ c` to hit. If k occurs they force exactly the order above.
Otherwise Tₖ forces the endpoint p. Replacing Tₖ with the stronger
test at all I is sufficient as well.

A necessity observation will be useful. Suppose the actual c
has all k letters in the order π of first readings. **Any
sufficient move met by it requires a fresh test marking each of
the first k−1 letters.** To omit one of these, delete all its
occurrences in c. Every required trial on the other letters and
any continuation still succeeds. At the deleted letter the input
in such trials was I or Z. The new argument fails `dπ` since k
still occurs and a predecessor is missing. This contradicts
sufficiency, which is tested on all denotable arguments. If
the move has no continuation, k also needs its own test. For
that omission delete k and put b at the endpoint. The remaining
fresh tests work with the old source erased, so they succeed
on this changed word. But `dπ` now fails. Equivalently for
any omitted coordinate with no continuation use the erased
word with just that coordinate deleted.

## 3. Where the first k occurs in any common solution

The before request forces a particularly simple shape. Write
the solution as `λd y.M`. The outer path to the first y goes
through applications of d, entering the callback body, and
through unary variables bound by those callbacks, entering the
sole child. It must reach y. This follows by using d₀, which
gives identities, with no other possible source of g. At y
write the arguments as `Fᵢ = λz.Eᵢ` with separate fresh binders.
Each Fᵢ on q must be identity. A composition of unary operations
independent of the variable freshly bound by g cannot give it
back if one of them has constant or rigid head in long form.
Consequently each Eᵢ follows the same two kinds of steps to its
own z. In particular another y would give another g. This
description exhausts the ground syntax in these paths. A d
has just one callback, and each of its bound variables is unary.
The first y has precisely the k children just described.

Give each written d its own numbered block of unary names.
For π follow the outer path, then the paths of Eᵢ in order π.
Record unary occurrences with their owning block. Call a use
of coordinate k in **any** block a trigger.

**First trigger rule.** There has to be a trigger. At the first
one, the list of first occurrences in its own block through this
trigger has to equal π. Conversely this condition gives the inside
hit. To verify the rule, start with the concatenation prescribed
by yπ, on b. Eliminate d calls from inner to outer by section 2.
A call with no own trigger deletes just its own letters. With
a trigger it truncates at its first such letter, and may duplicate
an earlier prefix. First occurrences of enclosing letters strictly
before that trigger are unchanged. Equivalently, in a subterm with
the enclosing unary names free, retain their first readings before
the first internal trigger, and use the endpoint selected there,
or the original endpoint if none fired. A still earlier enclosing
trigger takes priority. This is an induction on the syntax,
including calls inside an Eᵢ whose endpoint is z. There, reaching
z means continuing with the next word in π. Thus copying by
normalization cannot change the rule.

There is no trigger on the outer path before y. Otherwise
its prefix would be the same on every track, incapable of
giving the different permutations. There is also **no trigger
in any of the first h arguments**. For each such i take two
different π starting with i. Their first trigger would have
exactly the same history if Eᵢ contained one. Here h ≥ 3 is
used.

So the first trigger is at the same written position of the
common suffix on every track. It belongs to a d on the outer
path, since within a block opened in that suffix the history
would again be identical. Denote this outer application by D.
**None of its own coordinates is used on the outer path before
y**, since its first coordinate read would then be fixed across
all tracks, whereas their first letters vary. This already
rules out a solution starting at y.

## 4. Count what must survive to y

Follow the ground subproblems on the outer path of any successful
derivation. The before row continues through every d, since
d₀ is dark. At each intervening unary head the current before
entry must be identity. This row is present at y.

Take any π. Its original inside row must continue through all
applications before D. To see this, suppose a move stops this
source at an earlier d. Only fresh tests can be sent by that
row. They are met with its old source erased in the callback.
Hence the **erased** callback itself on this track would make
the given dπ hit by sufficiency. We may improve every older
local assignment of this original row from miss to I. All are
misses or identities, and agreement on hits is monotone.
But with these identities, the first trigger in this subterm
belongs to D, whose source is now erased. It still fires by
the rule of section 3, giving b. The earlier d cannot supply
p. This contradiction proves continuation. Unary heads cannot
discharge an original row either.

At D make the same improvement of older entries to I for
the purpose of testing the chosen move. Applied to the actual
callback with D's names free, the calculation of section 3
shows that its first readings in this block give π through k.
Indeed that k precedes every inner trigger, and no other
outer block now interferes. So the necessity observation
gives at least k−1 fresh returns on **every** π, with a kth
one if the move stops that source. The finite implication
uses ordinary inside tests. The actual erased fresh tests
suffice for these by restoration. The argument deleting k
when there is no continuation can use the erased tests
themselves, with older misses improved as above.

All these marks survive to y. After erasure the globals are
dark. At each later d the move has to keep a continuation of
each local source. No head on the way to y uses a coordinate
of D. Different marks remain distinct, and different tracks
still have their different yπ.

If a track continues at D but stops its original source at
some later outer d, it too contributes **at least one extra**
return at y. With no continuation at that later d there must
be a test marking its k. Otherwise take the erased argument
which satisfies the fresh tests, delete k, and observe that
the result on dπ must now be b. In this calculation the erased
grounded argument has endpoint b. All other fresh tests
survive deletion. This additional mark persists to y because
**no** k of any block occurs along the outer path.

Finally at most one π can still have an original source row
at y. Improve all older entries of each such row to I.
The remaining Eᵢ now have only triggers of their **internal**
applications of d. None is in the first h arguments, and
the suffix is common. If no such trigger occurs the endpoint
is b. Otherwise the first one can give just one permutation,
by its common history inside its own block. The original
rows sought p, so there cannot be two of them.

Counting distinct marks at y gives at least

```text
r(k−1) + (r−1) = rk−1
```

local returns. Counting also any surviving original inside
rows gives at least rk inside rows, and q adds one more.
This proof is about **every** derivation in the stated rules.
In particular an alternative use of part of the term after
a trigger has been allowed. It accounts for the possible
saving of one return.

## 5. Attainment

Let ι be the identity permutation. In the following term the
last slot contains a second d call.

```text
M = d (λf₁ ... fₖ. y F₁ ... Fₖ)
Fᵢ z = fᵢ z                                       i < k
Fₖ z = fₖ (d (λw₁ ... wₖ. w₁ (... (wₖ z) ...))).
```

This works at q with d₀. On each π the first trigger is the
outer fₖ after reading exactly π. Use these moves at the
outer d.

* Continue q on all I.
* For each π other than ι take the k fresh tests Tⱼ of
  section 2. The erased actual argument passes each, reaching
  the indicated hit before its endpoint.
* For ι take T₁,...,T_{k−1} and a continuation on all I.
  The extra d in Fₖ supplies p in the continuation because
  its order is ι.

These are sufficient by section 2. At y the counts are
rk−1 local and rk+1 total.

For q at y send one fresh test on each Fᵢ with input p,
the f unchanged. This forces each unary argument to be
identity before, as only its input can give p inside.
For a local return with index j on any track demand one
continuation at input b on F_{πⱼ} and one fresh test at p
on each preceding F in the track order. Nothing is needed
later. Each earlier F transmits p or already hits, and
the specified continuation hits. These facts prove the
implication for arbitrary inside arguments. They hold
on the actual terms even with erasure for the earlier
tests. Use the same move with j = k for the remaining
global row of ι.

Before identifying duplicates, the child for Fᵢ gets at
most

```text
1 + ∑_{π∈Π} (k+1 − rankπ(i))
```

rows. At least two permutations do not put i first. Thus
this is at most rk−1 even counting all rows. At each unary
fᵢ a hit stops and identity passes to the argument.
Only the before row's fresh test and the ι continuation
reach the extra d. The former continues at all I with its
source the input z. For ι use all k fresh tests, which
work in identity order with z missed. This gives k+1 rows,
still at most rk−1. Only unary heads and the input remain.
This proves both upper bounds.

## 6. Checks and scope

For h = 3 and k = 4 the common outer call must carry at
least 23 local returns to y. The construction uses 23
there, along with one original inside row and q. For
k = 5 these three counts are 29,1,1. The simpler answer
`λd y.d y` uses all rk local returns at y in the evident
derivation. It cannot use the saving of section 5 since
with all the f set to I its callback misses on each π.

From the root use Python 3.9.6 with no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/sharp.py
```

[The checks](sharp.py) compare the two sufficient moves with the
direct recursion for all 4,696 first-occurrence words with endpoints
at k = 4,5,6 in identity order. They also duplicate letters and
entire words and make 496 checks of trials surviving omissions.
The implication for T₁,...,Tₖ is **one-way**. For example
`c = λf₁ ... fₖ.f₂ p` in identity order passes dπ and fails T₁.
A stronger equivalence failed in the checks. Only sufficiency
and the specified omission arguments are used.

The program builds the lists for section 5, counting after
identification. At (h,k) = (3,4), (3,5), (3,6), (4,5)
the peaks are respectively (23,25), (29,31), (35,37), (119,121).
Both witnesses give 92 typed trials and six complete seven-factor
products. Another 490 typed trials on 70 generated terms compare
the first trigger rule with normalization and a separate finite
evaluator. They include repeated uses, nested blocks, uses of
older names under younger binders and 400 inside failures.

These bounded checks do not search over arbitrary substitutions.
The minimum over all derivations is an ordinary proof awaiting
review. There is no Lean verification here. The example isolates
a forced cost even with unary locals and a fixed number of inputs.
It does not show that this cost can accumulate without bound for
one fixed signature.
