# A stopping rule for graph tests of one edge

**Draft ordinary theorem for review.** Finite model existence for
[the graph specifications](graph.md#1-a-finite-specification) is
decidable when every G list is empty. Call these tests *flat*.
Keep arbitrary lists B, all instructions at the marked position,
all letter restrictions, existence tests and per-port nonemptiness
requirements. The number of letters and ports is input. There is
one shared visit order V, independent of allocation order.

Consequently the order-five problems **printed from such
specifications** at J have a decision procedure on that input
format. A positive answer can supply a pure witness. A negative
answer excludes even open solutions, subject to the ordinary
[extraction proof](graph.md#3-extract-the-common-sites). There
is no restriction on the size, duplication or slot use of a proposed
solution. This result does not recognize arbitrary equations as
instances of the format.

The proof uses [Higman's subsequence lemma](https://doi.org/10.1112/plms/s3-2.1.326)
and the backward search method for
[well-structured transition systems](https://www.sciencedirect.com/science/article/pii/S030439750000102X)
surveyed by Finkel and Schnoebelen. The part specific to these
graphs is the reduction to one outstanding position per letter
and port. The order and termination arguments follow below.

## 1. Which edges matter

Call d a sender to i on port a when `d ∈ P(i,a)`. Thus d is
strictly earlier in allocation order. Fix a sender d. For each
pair (l,a) of a receiver letter and a port, keep just the first
receiver of letter l on a in V, if there is one. Call that position
an anchor. Distinct pairs may share one anchor.

**Lemma.** All flat tests at d depend only on its letter, which
pairs have anchors and the order in V of d and the anchors,
including ties between anchors. In particular, for each anchored
pair (l,a), we can send also to **every** receiver of letter l at
or after that anchor in V that is later than d in allocation order.

Indeed, ordinary port visits have no effect. A sign at d either
comes from the body at d or from its occurrence in some list at
a receiver. Even when the distinguished instruction is to read
the ordinary body, it cannot produce another sign there. Its
references go strictly backwards and cannot return to d. At a
receiver of letter l the ordinary list B(l) fixes the order of
the ports. If an occurrence through port a can produce a sign,
the same sign already occurs at the anchor for (l,a). Thus the
first sign is the first among the body and the anchors with
ties resolved by B. The default applies if that collection gives
no sign. This also covers repeated ports and repeated senders.

The additions in the lemma preserve letter restrictions and can
only help nonemptiness. They do not change tests at other senders.
We may therefore use all the indicated suffixes simultaneously.
For each receiver fill its incoming list in any order without
repetitions. A list forced empty by a letter restriction stays
empty.

## 2. Generating the graph backwards

Insert one position at a time, **last allocation first**. The
already inserted positions are exactly the possible receivers for
the next sender. Maintain their word in V order. No future step
can add a new outgoing edge to an old sender, since the new
positions are earlier in allocation order. Their insertion in V
does not change the order among any old positions.

Call (l,a) required if each l position must have a nonempty
a-list. There are r required pairs out of k = m times the number
of letters. For each required pair put a flag on just the first
l position in V still needing an a-sender. Omit this flag if
there is none. Several flags can occur at one position. Keep a
finite record of which letter occurrence requirements have been
met, treating nonemptiness of the graph as an occurrence request
for the whole alphabet.

A step chooses the new letter, an insertion gap in V and, for
each pair, either no anchor or one old position of that letter.
Check the letter restrictions for the chosen edges. Check all
tests at the new sender by the lemma. Add the suffixes from
section 1. The following updates use no unrecorded information.

1. For a required pair with a current flag, remove it exactly if
   the new corresponding anchor is at or before that flag.
   In this case the entire outstanding set for that pair is
   covered. Otherwise its first position is unchanged, even
   if some later positions were covered.
2. The new position itself needs every required port of its
   letter. For each such pair keep the earlier of that position
   and any surviving flag in V.
3. Record each letter occurrence request fulfilled by the insertion.

For example, let three l positions occur in the order i,j,h.
If i and h still need a, only i carries the flag. A new a anchor
at j covers h but leaves i. Any future sender covering i covers
both. A new l position before i that needs a takes the flag,
and any future covering of this new first position covers i too.

Start empty with no requests met. Accept when all occurrence
requests have been met and no flag remains. The empty run is
included. Every graph gives such a run after adding the suffixes.
Conversely record the suffix edges of a run. Induction on its
steps proves the first-flag interpretation, so an accepting run
gives a graph satisfying every requirement. The lemma checks each
sender permanently at its insertion.

## 3. Effective backward search for an accepting run

This search runs **backwards through steps of section 2**, starting
at acceptance. Use the universe of all words with letters and sets
of flags, with each flag occurring at most once, on the right
letter. The finite control consists of the set of present flags
and the record of occurrence requests met. Require the set of
present flags in the control to agree with the word. The
occurrence record is allowed to be arbitrary. It is updated from
the empty record on actual runs. This choice allows deletion of
unmarked letters in the argument below.

Order two states by identical finite control and subsequence
inclusion of their words, matching letters and exact flag sets.
This is a well-quasi-order, meaning that in every infinite sequence
some earlier state is below some later state. Pass to an infinite
subsequence with one control and apply Higman's lemma for a finite
alphabet. For completeness, if a bad word sequence existed, choose
each next word of least length permitting an infinite bad
continuation. None is empty. Take infinitely many with the same
last symbol. Keep the prefix before the first of these, then
append just the selected words with their last symbol removed.
This sequence is still bad. Any comparison within the shortened
part could restore the common last symbol, and any comparison
from the prefix would also work before shortening. This
contradicts minimal length at the first shortened word.

A step on a smaller state lifts to any larger state. Use the same
anchors under the embedding and insert in any gap preserving the
old comparisons with the new position. The extra old positions are
all unflagged. The same checks therefore pass and all updates of
flags agree. The resulting states are still ordered. In particular,
the set of states with a step to an upward closed set is upward
closed. Here upward closed means that every larger state belongs
whenever a smaller one does.

Acceptance is the upward closure of the empty word with all
requests met and no flags. To find a finite generating set of
predecessors of the upward closure of one state t, it suffices to
try words of length at most

```text
length(t) + r + k.
```

Indeed suppose a step lands above t. Choose an embedding of t in
its result. Keep in the predecessor only

* old positions used by this embedding,
* all old flags' positions, and
* the positions chosen as anchors.

Keep its control. The step still works in the restricted order
and has the same flag updates. Its result still embeds t. All
retained positions together satisfy the displayed bound, and
this restricted predecessor embeds into the original one. The
converse follows from lifting. The bounded trials are finite,
including all possible controls, insertion gaps, anchor choices
and assignments of flags.

Start with acceptance. Repeatedly add the upward closures of
these predecessors for each current generator. Discard redundant
generators by subsequence comparisons. Stop when the upward closed
set does not change, decidable by testing the generators. This
terminates. Otherwise pick a newly added state in each strict
increase. No earlier choice could be below a later one, contrary
to the well-quasi-order. By induction the set after n rounds
means exactly the states that can reach acceptance within n
steps. At stabilization it includes all finite successful runs.

Check the actual initial state for membership. The stabilization
round is a computable sufficient **number of vertices** for a
positive instance. To extract witnesses, keep the successive sets
and at each stage choose any step into the previous set. There
are only finitely many steps from a given word. Section 2 and the
[printing argument](graph.md#6-converse) then supply the graph
and the long substitution.

## 4. Why a longer path changes the question

Take four positions d,j,h,w in this allocation order and also in V,
with j and h the only positions of their letter. Let the only
nonempty lists be `P(j,a) = [d]` and `P(w,b) = [h]`. Use a test
at d with B = [b] on the letter of w only, and G = [a] at port b
on the common letter of j,h. Give d and w the same other letter
and test both. At w no backwards path can return to w, and d has
no b edges to follow backwards. Make marked output a fail, use default
success and leave the remaining lists empty and instructions
ordinary. This forbids the path from d by a then b.

It passes. Adding d on port a at h leaves the first direct receiver
of its letter unchanged at j, but now the test fails. In this
example there is just one nonempty G entry of length one.

This refutes the first-anchor invariance lemma for that extension.
It does not refute all possible stopping rules. In particular the
counterexample distinguishes two graphs, without asserting that a
satisfiable specification must lose all models under that edit.

## 5. Small checks

From the repository root with Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/flat.py
```

[The test program](flat.py) implements the search and recovers
positive paths. It checks each printed graph against the requests,
permitted links, nonempty ports and the recursive graph evaluator.
It also tests the corresponding marked rows in two term evaluators.
The safety cap of 180,000 step trials per example would raise an
error. A negative verdict requires stabilization. The largest
example here took 3,914 step trials.

Here are separate reasons for all twelve expected outcomes.
Letters are 0 and 1. Unless a direction is specified, allowed
links are from 0 to 1. Set `Fₐ` and `Fᵦ` as in the
[worked comparisons](graph.md#7-what-can-be-compared).

| Cases | Reason |
|---|---|
| 1, 2 | The empty graph suffices without requests. Requiring letter 1 takes one position. |
| 3 | A required 1 needs an incoming link, but none is allowed. |
| 4, 5 | One 0 feeding a required 1 works in either V order separately. The two letters are necessary. |
| 6 | Every 0 would need some recipient earlier in V and all recipients later in V. A required 1 needs a 0. |
| 7 | A nonempty graph with every position needing an incoming link has no first allocation. |
| 8 | Every position needs an outgoing link, impossible at the last allocation of a nonempty graph. |
| 9, 10 | A required 0 needs both recipients. Weak precedence permits the same 1 for both, strict precedence needs two positions of letter 1. Both minima are attained. |
| 11 | The required 0 needs two recipients with strict precedence both ways. |
| 12 | Every 1 needs an incoming b. Choose the first 1 in V and one of its b senders. That sender requires `Fₐ < Fᵦ`, forcing a still earlier 1. |

The program also checks the two graphs from section 4 directly
in the graph interpreter and the two term evaluators. The flat
solver refuses that nonempty G. These are bounded regression
checks, separate from the termination proof. No Lean verification
or independent review is claimed.

The next question is what replaces the single order when edges
can feed further port lists.
