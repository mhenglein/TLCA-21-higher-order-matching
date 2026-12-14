# First visits and a partition of static trials

[Conditional decision](../formal/TraceCutDecision.lean) · [Partition](../formal/TraceCutGroup.lean) · [Independent mixing](../formal/TraceCutColours.lean)

Start with the finite positive tests for one component of a solution.
Open its leading lambdas, leaving a ground body of atom i over Γ. A
static trial supplies one open term per variable of Γ, all in a common
rigid context for that trial. Hold these terms fixed when changing
the answer.

We can partition the trials independently of the desired answers.
Above a threshold computed from Γ, **one term per group at width n
suffices to get one term for the whole list at width n**. In each
group we also get a common order of first visits, preserved by
independent mixing of the supplies. These results have Lean proofs
at arbitrary order. [There is no computable sufficient width in general](scans/README.md#one-ordered-group-is-enough).
The ordered rows of Tsukada’s reduction form one group. One fixed
row supplies a prefix of every raw visit word for every marking. Its
demand and the remaining demands separately fit at width zero.
[Joint realization is undecidable](scans/ScanVisitMachine.lean).

## Reading the visits

Place marks of type i → i in the answer. Each mark is a free
unary variable with a natural number label. They can be nested or
repeated. For a trial, read the sequence of marks encountered before
the first ordinary head, including repetitions. For example a callback
using its argument twice can give two visits to the same position.

[Evaluate directly in lists](../formal/TraceCutBase.lean), interpreting
each ordinary rigid head as returning the empty list at full
application, and each mark as prepending its label. For arbitrary
actions assigned to the marks in the ordinary code model, [the word
theorem](../formal/TraceCutWord.lean) decomposes the result into the
corresponding unary actions around a remainder with fixed outer head
at every level. The arguments of that head can still depend on
the actions. This follows by a logical relation with the list model.

Now stop on a set S of labels. At these marks discard the argument
and return the value supplied for the label. Elsewhere use the
identity. The [first label](../formal/TraceCutFirst.lean) of the word
in S gives the whole result. Conversely, if the result gives the
value for j for every supply of values to the marks, then j is that
first label. A fixed outer head cannot supply two different heads.

## Four equivalent conditions on a nonempty list

1. **First visits.** For every marked term there is one trial whose
   list of first visits is a prefix of every other trial's list.
   Here delete all but the first appearance of each label.
2. **No split.** Take a ground term with two extra ground variables
   of atom i. Call it a gate. If it selects one of those positions
   on each trial, then it selects the same position everywhere.
3. **One parameter at a time.** Condition 2 holds separately for
   gates allowed just one given variable of Γ, besides the two
   extra positions and constants.
4. **Mixing.** Interpret constants and external names as dark at every
   type in the bit model of [§25](../paper/paper.pdf#page=25).
   Take any ground bit test of result atom i. It can take any number
   of copies of the variables of Γ and any extra fixed realizable
   values at arbitrary types. If it returns true on all trials, it
   still returns true when each copy independently takes its bit
   interpretation from **any** of the trials.

For selection light up just the selected position, give the other
position the dark bit and test for true. [One success](../formal/TraceCutSites.lean)
forces actual selection at the trial in the ordinary code model.
Relate the bright bit to the desired result and the dark bit
to everything, then lift through arrows. This allows arbitrary terms
in both positions. The two opposite tests cannot both pass.

**1 and 2.** If a set S meets every word, [a gate](../formal/TraceCutGate.lean)
can report whether the first stop has label j. Thus in the absence
of a split every such S has a unanimous first stop. Take S to be
the labels missing on at least one trial. It cannot meet every word,
since its unanimous first label would be missing somewhere. So some
trial visits only labels visited by all. Every set meeting its word
has the same first stop on every trial. Excluding the labels already
seen gives the [prefix](../formal/TraceCutOrder.lean). Conversely
a dividing gate gives [two different singleton words](../formal/TraceCutBound.lean)
by supplying a different mark at each extra variable.

**2 to 3 to 4.** The restriction to one variable is immediate.
For mixing use the verified [cellular representation](../formal/Cellular.lean)
of the ground bit test, following [Padovani](https://arxiv.org/abs/1210.3599).
It is made from cells, each accessing a single variable and taking
ground bits in its holes. At a fixed value for the variable
the output is constant or selects one hole. At an ordinary
parameter on a successful trial the constant case is impossible.
Putting the first marker into all the holes would then pass both
opposite tests. If the selected hole varied, color one hole
with the first marker and all others with the second. The cell
would [divide the trials at just that parameter](../formal/TraceCutCell.lean).
Thus it always selects the same hole. At an extra fixed value a
constant success is harmless. Otherwise follow the one selected hole
and apply [induction](../formal/TraceCutMix.lean).

**4 to 2.** Take two independent copies of a gate. Test whether they
agree by using the first copy to choose between the two opposite
tests of the second. [On the diagonal](../formal/TraceCutFactor.lean)
this always succeeds. If the gate divides the trials, a mixture fails.

**Stronger prefix statement.** In 1 the same witnessing trial works
against every independent mixture. The gate testing each unanimous
first stop still passes its one-bit test on every mixture by 4. The
[scanning relation](../formal/TraceCutColours.lean) reads this bit
back as the first label in S on the mixed word. Separate occurrences
can use separate keys for their assignments. Copies produced later
by reentry share that assignment. The witness can depend on the
marked term. Repeated visits need not agree. Church numerals one and
two on a single marked unary function already illustrate this.

## The groups and the width

On the original list let two trials agree if they get the same
choice from every gate selecting a side on every trial. These are
[the groups](../formal/TraceCutGroup.lean). An unsplit sublist lies
inside one group. Conversely, to [isolate one group](../formal/TraceCutIsolate.lean)
choose a distinguishing gate against each outsider and conjoin the
choices by substituting gates into ground positions. If a gate divided
the group, use that gate inside it and a fixed choice on the other
trials. [The composite](../formal/TraceCutCompose.lean) would divide
the group while selecting on the whole original list. This contradicts
the definition. A group is unsplit, though a proper sublist can split.

Put h equal to the number of function variables in Γ, and use the
[capacity c](../formal/Mould.lean) from §24. The threshold is

    h + max({c(A) | A in Γ} ∪ {0}) + length Γ.

One gate can be made [long and narrow](../formal/TraceCutPick.lean)
at the first two summands by the cellular construction. Substituting
the two answers for its ground positions adds at most length Γ to
the width of subterms outside the insertions. Inside an insertion
weakening does not increase the width. The [pasting proof](../formal/TraceCutPaste.lean)
therefore pays the threshold only once. Recursively split into
strictly shorter lists while a gate can divide them. At any width n
at least this threshold, bounded representatives for all groups give
one bounded representative on the full list. The [equivalence](../formal/TraceCutGroup.lean)
allows any predicate of the result spine at each trial. It imposes
no fixed alphabet on the representatives.

For matching, [open the leading lambdas](../formal/TraceCutProbe.lean)
and apply this to the finite [positive suite](../formal/Probes.lean)
of each component. The [remaining hypothesis](../formal/TraceCutSuite.lean)
asks for one long representative of width at most n on each ordered
sample, preserving the exact successful outputs of a given long term.
The number of trials, external context lengths and output codes are
bounded by the target frame and component type. The supplied terms
can be arbitrarily complicated. With this hypothesis at every unknown
and the thresholds met, [the existing width search decides the
input](../formal/TraceCutDecision.lean). This allows arbitrary sharing
on the original left side and uses its existing alphabet reduction.
The groups are specified by a mathematical equivalence relation.
The proof uses no program enumerating the groups or successful samples.

## Three limits

**A rigid application.** Use two unary variables u,v with static trials
(F,I) and (I,F), where F is a rigid binder inaccessible to the answer
and I is identity. At each parameter separately the bit interpretation
of F is a least element of the two supplies. By monotonicity a choice
at F persists at I, so there is no single-parameter split.
[The list is ordered](../formal/TraceCutChange.lean). The answer
`u (v a)` gives F a on both trials. The mixture (I,I) gives a.
[No term](../formal/TraceCutDiagonal.lean) gives F a at this mixture.
It has no access to F. Thus closure of bit successes and first visits
cannot simply be imposed on successes at the first structured target.

**Reentry.** Put B = o → o → o with projections L and R. For one
unknown X of type B → o → o ask for

    X L (X R d) = d
    X R (X L d) = a

where d is a fresh binder and a a constant. Each test alone is easy,
by returning the last argument or returning a. For fixed markers x,y,
the gate `λb z. b x y` returns x in the first test and y in the second.
Yet [no shared answer exists](../formal/TraceCutReentry.lean).
To return d through the first test, X L and X R must both act as
identities. Reverse their order and d still survives. In a reentrant
test the inner occurrence can select a different side after pasting.
This explains the use of static probes before partitioning.

**A varying local choice inside an ordered pair.** This last argument
is on paper. Use the same B and L. Put K(s) = λu v.s, t = F a with
F inaccessible, and take d to be an ordinary spare. Supply y,w by
the two rows (Y(t),d) and (Z(d),t), where

    Y(s) = λk.k L K(s)
    Z(s) = λk.k (λu v.k L K(v)) K(s).

Again there is a least bit interpretation in each column. The ground
values are dark. For related callbacks k ≤ l in the bit relation,
suppose k L K(0) succeeds. Then l L K(v) succeeds for every bit v.
So the first argument given to l by Z dominates L. The second
argument K(0) is unchanged. Hence l also succeeds in Z. This gives
the required comparison on y.

The answer `y (λq r.q (r d d) w)` gives t on both trials. Mark the
callback body, its first child and its second child by α, β and γ
respectively. The two words are αβ and ααβγ. With the marks acting
as identities, the initial q acts as L on the first trial and as R
on the second. A uniform projection cannot replace it. In fact no
long answer ignoring q in every callback to y works. In that case
every y call reduces to using K(z) for the second input, with z
equal to t and d respectively. Eliminating such calls leaves a ground
body over z,w and constants. It can select z or w, or have a fixed
rigid head. None gives the inaccessible F at the root of both results.

Run `python3 -B research/trace_cuts.py` for independent finite checks
on 295,361 word lists and 129 lists of first-order selectors. The
latter check closes the observations under arbitrary terms built from
the supplied binary operations, darkness and the indicated bits.

**Question for restricted families.** Can one shorten a compulsory prefix using the
freedom to mix its parameter supplies while retaining the actual
outputs on the original trials? A solution must preserve the required
interactions below the first head. The order condition alone gives
no bound on how many distinct first visits there are.
