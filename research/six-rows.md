# How long six fixed observations can delay rejection

**Lean proof, 14 December 2026.** At the frame of F a, testing six
fixed ground demands can require arbitrarily large row budgets.
The [delay theorem](../formal/MaskWordReject.lean) and the
[uniform obstruction](../formal/MaskWordGrid.lean) concern row
derivations in a context. Every variable in every row is supplied by a closed term.
There are two variables, six rows, one frame and one alphabet. The
largest order in the context is four. The arity grows.

Write o for the atom, a for the ground symbol with serial 1 and F
for the unary symbol with serial 2. Allow also the usual spare
at every atom. Use the frame of F a. It has one
slot and four raw ground values, including the code for bare F.
The spare of serial 0 reads as failure. Put D = o → o and let
T(n) take n copies of D followed by one ground input and return o.
Take n ≥ 2 and use context

    H : T(n) → o
    G : T(n−1).

A forward word of length n applies x₁ to x₂ applied to … xₙ applied
to z. Write I for identity at o. A prefix mark applies F to the
whole word. A suffix mark replaces the terminal z by F z.

## The six rows

W is a proposed column of type T(n). In each row G has the same
instruction at length n−1. The blank ignores all inputs and returns
the spare. The two checks are given below.

| Row | Word instruction | H(w) | Required |
|---|---|---|---|
| Gate | Blank | a | a |
| Clean | Forward | F(w Iⁿ a) | F a |
| Start | Forward, prefix mark | w Iⁿ a | F a |
| End | Forward, suffix mark | w Iⁿ a | F a |
| Plus | Forward | w Iⁿ (Check₊(w)) | F a |
| Minus | Reverse | Check₋(w) | F a |

For a permutation L, check each i by using the operator

    Cᵢ(w)(f) = λz. w x₁ … xₙ z

with f in position i and I elsewhere. For each consecutive pair i,j
in L, add the same test with xⱼ set to λ_. z. Compose these 2n−1
operators on F and apply to a. Use the increasing permutation for
Plus and the decreasing permutation for Minus. All tests are closed
terms with the given alphabet. For a pure word, the operators send
f to f raised to the number of occurrences of i, respectively the
number before the first j. Their composition raises F to the product
of these natural numbers. It prints F a exactly when every factor is
one. Indeed F² sends every raw input to failure. Thus each letter
occurs once and the order is prescribed. Applying H to W meets every
requirement in the table.

## Derivability at a small budget

Fix k ≥ 6 and n ≥ 4^k. Open W's n function arguments and its final
ground argument by the lambda rule. Each selection can repeat or omit
rows. After the last binder there are at most k rows of **raw** inputs.
For every cut c from 0 to n, calculate one ground state on each row.

* In a forward row, apply the suffix after c to the endpoint. Include
  the suffix mark in that endpoint when present.
* In a reverse row, apply x_c down to x₁ to the endpoint.
* On Gate use the forward cut. Its value is ignored.

There are at most 4^k vectors. Pick two equal cuts, with the smaller
strictly before the larger. Delete the nonempty interval between
them, including the letter at the larger cut. In either orientation
the remaining prefix acts on the same state. A prefix mark still
applies to the whole result. Pad with identities to obtain n−1
arguments, then apply the one variable G to these and the given
endpoint. Its result agrees with W on the selected rows.
This is a term in the available context of that lambda premise.
Different premises can use different intervals. Hence W is
derivable at k, so H W is a derivable successful ground column.
The original givens are inside even at comparison budget 3.

## Rejection at a larger budget

At any budget b ≥ 16n−4, suppose a ground derivation succeeded.
The gate excludes G, F and the spare as heads. The Clean row excludes
the constant a. The head must be H with a derivable long argument Y.

Open Y on four guard calls with all x's identity. Clean starts with
z = a and must give a. Start and End start with a and must give
F a. The last guard is the outer call on Plus, starting with
z = Check₊(Y) and required to give F a. Also include in each of
the two permutation checks one call for each operator with the
actual incoming function and **every** one of the four raw endpoint
values. These 4 + 8(2n−1) calls fit. Within a pair test the reset
uses that same endpoint. Equality on the selected calls is enough
to recompute the checks, by induction from the innermost operator.

Trace the neutral derivation of the ground body. Strip leading x
heads, recording them in a common prefix. They are identity on all
guards. Clean excludes H, F and the spare. Plus excludes a, and Start
excludes z. Thus we reach G, with n−1 unary arguments and a terminal
argument.

On the forward guards, remove G's prefix mark if present. The
required values inside G are now a on Clean and Start and F a on
End. Consider each unary argument of G in forward order. Open its
lambda on the actual input to that argument at each selected row.
This includes its actual input in the **reverse** composition on
Minus. On the three indicated guards strip the leading x heads,
again identical words on all rows. Clean excludes H, F and the
spare. Start excludes G, since its outer F cannot print a. End
excludes a and the captured outer z, both valued a. Only the unary
argument's own binder can remain. It transmits that input, so the
remaining suffix inherits the same three guard conditions. The
argument therefore acts by one ordinary word block at the selected
inputs on all rows. This use of the guards requires no inspection
of how H or another G would have behaved inside its arguments.

The terminal argument of G must now give a on Clean and Start and
a before the End mark. On Plus, G's unary arguments act as identities
on the actual inputs by the block calculation, so this terminal must
give F a. Stripping its x heads excludes H, F and the spare by Clean,
G by Start and a by Plus. It ends at z.

Thus Y agrees on the selected rows with two pure words. They have
a common prefix and tail, with n−1 intervening blocks whose order
is reversed in Minus. The Plus guard now gives Check₊(Y) = F a.
On every operator call, replace the blocks at their actual inputs,
working outwards through the order of that row. Recomputing both
checks forces precisely the two opposite permutations of n letters.
Their first and last letters differ, so the common prefix and tail
are empty. Each block must equal its own reversal, by reversing one
whole permutation and comparing blocks of the same lengths. A
palindrome without repeated letters has length at most one. The
n−1 blocks cannot give n letters, a contradiction.

In particular no ordinary term over this alphabet and the ground
spares meets these six demands, since it would give a derivation at
every budget holding the rows.

## Scope

There can be no sufficient finite cutoff for recovering positive
ground observations on arbitrary such grids from just the frame,
alphabet, comparison budget, number of rows, number of variables
and maximum order. In this family the intermediate type changes.
Each fixed member is rejected eventually. This leaves open an
input-dependent bound, a bound using the whole type palette,
and termination for the matching problem. The givens are terms
separately at each row. They are supplied as semantic columns in
the grid.

Unlike the [opposite readings](word-blocks.md) used for the
substitution constraint, these six demands have no common term.
Unlike the [exponential example](branches.md), the number of
demands is fixed and no particular prefix is imposed. The
[leaf recovery result](group-loss.md) cannot be extended unchanged
even to this short structured code. In a matching instance the
unknown would need one consistent value on **all** its inputs.
The derivation here need only work in the given grid.

## Checks

* [The four cells](../formal/MaskWord.lean), [permutations](../formal/MaskWordCount.lean)
  and [composition test](../formal/MaskWordCheck.lean) justify the
  [six instructions](../formal/MaskWordRows.lean).
  [Explicit definability](../formal/MaskWordSupply.lean) gives exact
  equality on all raw values. Hence the givens are inside for every d ≥ 2.
* [Cuts](../formal/MaskWordCut.lean), [padding](../formal/MaskWordPad.lean)
  and [curried arguments](../formal/MaskWordOpen.lean) give
  [acceptance](../formal/MaskWordLower.lean).
* [Neutral spines](../formal/MaskWordSpine.lean), [stripping](../formal/MaskWordStrip.lean)
  and [the guards](../formal/MaskWordBody.lean) force
  [one block per input](../formal/MaskWordBlocks.lean) on the
  [chosen table](../formal/MaskWordTrace.lean).
  [Recomputing the checks](../formal/MaskWordGuard.lean) and
  [counting blocks](../formal/MaskWordLists.lean) prove rejection.
* Run `python3 -B research/six_rows.py` for a separate calculation.
  It checks both orientations on 21,032 short words, all splits of
  the forward permutation for 2 ≤ n ≤ 5 and mixed raw tables of
  length 4,096. A counter in base four can visit all 4,096 cut
  states before repeating. This tests the cut calculation alone.
  We have no claim that the rejection budget is minimal.
