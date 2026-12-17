# Finite witnesses with local order constraints

**Tool for the [order-five investigation](argument.md).**
A test can need an earlier source for one argument and a
later witness to pay for another. It can also compare their
positions on several lines. Here is a finite test for these
requirements. It matters that each request names **one**
other event. It can constrain several coordinates at once.

The goal is a bound independent of the length of a given run.
We first forget the syntax and prove the finite model lemma.
The application must separately show how to extract the
constraints from a successful term and how to realize the
finite model by a term. No matching decision follows from
this lemma alone.

This is a special case of existing results on integers in
trees. Section 4 gives a reduction to Stéphane Demri and
Karin Quaas. Here is a short direct proof giving an explicit,
very coarse bound. Ordinary mathematics for review.
See also the [finite checks](ordered_events.py).

## 1. Input and result

Take finitely many event types and d ≥ 1 lines. For each
type give a finite ordered list of places on each line.
The list may be empty. A concrete event has that type and
puts the places in strictly increasing order on each line.
Use rational coordinates. There is no comparison between
different lines.

Each type has a list of requests. Each request has a finite
list of alternatives. An alternative specifies a target
type and finitely many strict inequalities between places
of this event and places of **one** event of the target type.
Each inequality compares two places on the same line.
Allow either direction. Drop an alternative if the two
local orders and these inequalities already give a cycle.
No condition relates the witnesses to two different
requests. If several inequalities need the same witness,
put them in one alternative.

The question is whether there is a **finite** family
containing an event of a designated start type and
satisfying every request of every event in the family.
One event may answer several requests and there may be
several events of the same type. An empty request list
is satisfied. A request without alternatives cannot be met.

**Lemma.** This question is decidable. In a positive case
one can also bound the number of events by the input.
One may insist that all places of different events on a
line be distinct. Perturb a finite solution slightly,
preserving all strict comparisons. This last observation
does not make two separate requests choose distinct witnesses.

## 2. A finite game

Unroll chosen witnesses into a tree, with a child per
request. At an event the first player chooses a request
and the second chooses an alternative. The descent
continues at its target type. With no requests the second player
wins. With no alternatives that player loses.

Consider one line in one direction. A trace along a
segment of a branch can advance within a node along its
local list, then cross to a child by a specified inequality
in this direction, and so on. It must cross every edge of
the segment. For the decreasing direction reverse the local
orders and inequalities. A finite model bounds the length
of all traces since each crossing is strict.

Monitor the 2d directions in a fixed cyclic order. Start
with the first and all its places available. At the next
edge use all crossings of the monitored direction from
currently available places. If any succeed, the new
available set is the final segment starting at the
earliest target in this direction. This includes staying
at the arrival place. Otherwise record a **break** and
start the next direction at the child, with all its
places available. The edge giving the break is past.
If the parent or child has no places on this line,
there is a break.

The second player must obtain infinitely many breaks on
every infinite play. This holds on a branch exactly when
no suffix admits an infinite trace in any direction.
Indeed a final stretch with no break has arbitrarily
long traces from its start, hence an infinite one by
finite branching. Conversely if there are infinitely
many breaks and some suffix has an infinite trace,
the monitor eventually starts that direction within
the suffix and can never leave it.

Here are details of the finite calculation. A state
consists of the type, monitored direction and available
final segment. Add a winning sink with a break loop for
a terminal type, or equivalently treat it as having
one automatic break loop. For a set Z of states put

```text
R(Z) = least X in which the following rule is closed
  add s if for every request at s there is an alternative
  giving either a break into Z or a non-break into X.
```

With the terminal convention one may simply include
terminal states at every calculation of R. Iterate R
from the full set down to a fixed point. At this point
use the first stage of entry into X to choose replies.
Every non-break decreases that stage, and breaks stay
in the fixed point. This gives a winning rule depending
only on state and request. Conversely all winning states
survive every descent. If Z contains them, a winning
strategy reaches a first break into Z or a terminal
within a bounded number of steps, since its tree before
the first break is finitely branching with no infinite
branch. Induction on that bound gives membership in
R(Z). A finite model therefore ensures acceptance, by
following its witnesses in the unrolling.

## 3. From a winning rule to a finite family

Unroll the finite winning rule. For a line form the graph
of all places at all tree nodes, with directed edges for
local strict order and for the chosen cross inequalities.
There is no directed cycle. In any finite subtree one can
assign coordinates starting at its top. Each chosen
parent-child order extends the fixed parent coordinates,
by the local cycle check and density. Different subtrees
are independent. This also shows that any directed path
between places at the same node respects their local
order.

Write N for the number of game states, P ≥ 1 for a bound
on places of one type on one line, and b for the largest
request count. Set

```text
L = N P + 1
H = P (b+2)^(2L+1) .
```

No downward trace in either direction can have L
crossings. Otherwise after crossings two arrivals have
the same game state and arrival place. All choices of
replies are fixed. Repeating the requests between them
gives an infinite branch with an infinite trace on a
suffix. This contradicts the winning rule.

A directed path in the graph need not stay on one
branch. For **any** two places along it, project the
intervening walk to the tree and remove all excursions
returning to a node. Each removed part can be replaced
by moving forward in that node's own list, by the order
observation above. The resulting walk on the simple
tree route goes up and then down. Reversing the part
going up gives a decreasing downward trace. The other
part gives an increasing downward trace. Thus the tree
distance between any two visited nodes is at most 2L.
The entire path lies in a ball of that radius about
its first node. Degree is at most b+1. There are at
most H places on this line in the ball and no place
can repeat.

Assign to every place the largest number of vertices
in a directed path ending there. This is an integer in
1,…,H and increases along every inequality. Identify
tree nodes with the same type and vector of assigned
integers on all lines. For each class use any one
representative and its children as witnesses. Every
comparison holds in the quotient. With c event types,
at most `c H^(d P)` events suffice. This argument also
allows a zero-length list on every line of a type.

## 4. Relation to tree constraint automata

Demri and Quaas,
[Constraint Automata on Infinite Data Trees, Theorem 4.16](https://lmcs.episciences.org/15908/pdf#page=23),
give a more general nonemptiness decision. One can apply
it directly here. Use a tree of degree at least two,
large enough for the requests. Pad missing children by
a dummy state. Use the event types as states and allow
all states to accept. A transition chooses one alternative
for each request. Use integer variables for every place
with padding to a common length. In addition carry two
integer bounds unchanged from parent to every child.
Require every used coordinate to be strictly between
these bounds, chosen at the root. Use the requested
comparisons between parent and child and impose local
orders at each node.

A finite family gives such a tree after replacing its
coordinates by integer ranks. In the other direction
the two propagated integers give a single finite range.
Taking the quotient by state and coordinates works
as above. The bounds are important. A sequence of
strictly increasing integers can otherwise satisfy
a request to keep going up forever.

## 5. Checks


Run `python3 -B ordered_events.py`. The
[program](ordered_events.py) compares the game with a
direct greatest fixed point over bounded integer assignments,
without using the game's local cycle check in that search.
It checks 1,035 systems on two lines with one place each
and 243 systems on one line with two places per event.
All 433 positive games had a witness in the tested range
of at most six ranks. No negative game had such a witness.
The finite searches alone could only give lower bounds
on the number of positive instances.

For example an event may require a second event either
strictly inside or strictly outside its own interval.
The game accepts. Two nested intervals suffice, using
four ranks. Three do not suffice. Requiring both a
smaller and a larger interval at every event fails.
Checking just increasing traces would also accept
the impossible request for a strictly earlier point
at every step on a one-place line.
