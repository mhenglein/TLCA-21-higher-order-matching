# A finite search when callbacks receive independent closed values

## Statement

Fix the pure simply typed calculus over one atom `o`. Types have
`ord(o) = 1` and `ord(D → E) = max(1 + ord(D), ord(E))`.
Let `C = (o → o) → o → o`. Use ordinary αβη equality. A problem here is
a term `L : C` with at most one free unknown `X : Y`, matched against
Church two. All occurrences get the same capture-avoiding substitution.

Given a finite subexpression-closed set of types F containing Y and
a natural number b, there is a terminating test with both properties.

1. A yes answer supplies a closed pure solving substitution using only
   types in F.
2. The test says yes if there is a closed pure solution W using only
   types in F that admits the marking below with bound b.

These implications are intentionally different. A returned term need
not admit the marking. The test gives no general negative verdict outside
the promise. A reduction cannot avoid the obstruction merely by allowing
solutions with constants, parameters or arbitrary higher-order subterms.
A pure witness on yes instances and exclusion of all pure witnesses on
no instances suffice.

### Marking and expansion

Give selected λ binders of W distinct natural numbers called sites.
A marked binder has an inhabited argument type of order at most three.
Inhabited here means having a closed pure term. At **every** subterm of W,
at most b distinct free variables of function type may come from
unmarked binders. Free is relative to that subterm. There is no bound on
the number of marked names, ground names, sites, or occurrences of a name.

Form `L[W/X]`. All copies of a site carry the same number, including
copies made during reduction. Require the existence of a finite expansion
with the following rules. Bound names are always chosen fresh.

* Ordinary β steps at unmarked lambdas are allowed anywhere. They can
  copy or discard marks.
* At a marked redex `(λᵏr. U) c`, require c to be closed and to contain
  neither marks nor earlier placeholders. Record a fresh variable
  `zⱼ : type(c)`, the term `cⱼ = c` and the site `kⱼ = k`. Replace the
  redex by `U[zⱼ/r]`. Each contraction has its own record, even at
  repeated visits to one site.
* Stop with a term K containing no marks. It is pure and open only in
  the recorded placeholders. It may duplicate, combine, ignore or
  partially apply them arbitrarily. There is no need to normalize K yet.

The condition is on one positive witness and one expansion. The decision
test never searches for an expansion. Substitution of all `cⱼ` in K
recovers the original answer by β conversion. Importantly, a later
record may not copy an earlier placeholder, even if it would become
closed after filling in that placeholder. The [forwarding example](controls.md#where-the-proof-stops)
shows why.

## 1. Read only the first visit to each argument

Every allowed register type has the form

```text
R = D₁ → ... → Dₘ → o,      Dᵢ = o^{aᵢ} → o.
```

The exponent means a list of curried arguments, possibly empty.
The body of a closed long normal value is a finite tree. A node
labelled i has exactly aᵢ ordered children and means application of
the ith argument. There is at least one nullary label, since a finite
tree needs a leaf. Conversely a nullary label supplies a default tree.

Along each path keep a partial assignment h of child indices to
labels. At the first visit to i, keep the node. When descending into
child j record `h(i) = j`. On a repeat, skip the node and continue in
child h(i). Write T° for the tree obtained from T with empty h. The
recursion descends in T, even on a repeat. On every path of T° each
label occurs at most once.

A test supplies each label with either a projection or a function
constant at an older endpoint. The projection selects a child. A
constant ends the walk. The original and shortened walks end at
the same endpoint. If the original visits i exactly mᵢ times, the
shortened walk visits it `min(1,mᵢ)` times. This includes the final
constant. Indeed a repeat always makes the same choice. Induction
with an initial h agreeing with the projections gives zero visits
for already recorded labels and the stated minimum for the rest.
See [prune_last and prune_count](Closed.lean#L62).

### How the candidate discovers T°

There are finitely many partial assignments h for each R. For each
one, supply argument i with projection h(i) if assigned. Otherwise
supply the constant function returning fresh ground variable yᵢ.
The resulting ground term is exactly one yᵢ by βη. Call the index q(h).
As a selector, the test can take **arbitrary ground terms** in place of
the yᵢ. Use the code itself as the head of this test.

Starting at empty h, build a node i = q(h). For each child j recurse
with h extended by `i ↦ j`. The answer is the first label not yet
assigned. Thus depth m suffices. The reconstructed tree equals T°.
More explicitly, when the current node is already assigned, all probes
extending h go into the same child. Otherwise the current probe gives
the root and the probes extending h by one choice determine each
subtree. See the [reconstruction induction](Closed.lean#L270).
Use a default leaf at depth m on impossible tables. Consequently a
finite decision tree of typed projections can choose a branch for the
closed **syntax** of T°. It need not recover T or its visit counts.

## 2. One site can preserve every repeat that matters

Normalize `K f x` to a long ground body, holding the placeholders free.
Here `f : o → o` and `x : o` are fresh. Despite any higher types in K,
the only heads left are ground variables, f and the placeholders. At
a placeholder the ith argument binds aᵢ fresh ground variables. Thus
[Body](Closed.lean#L195) gives exactly this grammar, up to names. The
normalization and this correspondence use the ordinary normal form
theorem for simple types.

Independently choose, per original **site**, whether to use the original
closed tree at all its records or its shortened form at all of them.
Different records at one site need not contain the same tree. For any
ground subbody, after substituting the chosen values the answer is
`f^n y` for a ground variable y in its context. By structural induction
the endpoint y is independent of all choices. Track n as follows.

* A ground variable has cost zero. The letter f adds one.
* At a placeholder call first compute each argument body with its
  formal ground variables still free. Its cost is nᵢ. If its endpoint
  is a formal variable, its index specifies a projection. Otherwise
  it ends the walk at an older variable. These decisions are fixed
  by induction, including when the argument ignores all its inputs.
* Follow that walk in the **original** tree. The total cost is
  `Σᵢ wᵢ nᵢ`, where wᵢ is mᵢ if the site is kept and `min(1,mᵢ)` if
  shortened. A call contributes the cost of its argument body before
  it continues into the selected child. A constant contributes its
  cost and stops. This proves the formula even under nested calls
  involving the same placeholder or older ground variables.

This is [Tree.apply and Body.run](Closed.lean#L203). It uses exact
natural counts, without saturation. The cases above give a sum of
products of nonnegative integers. Each variable factor is either
unchanged or changes from a number at least two to one. No zero
becomes positive or conversely.

Expand the sum conceptually and ignore zero products. If the full
answer is two, either two products have value one or one product
has value two. In the first case shortening everything preserves
the answer. In the second there is just one factor of value two.
Keep its site if it is a variable factor. All other factors in the
product equal one. Thus keeping this one site, possibly retaining
many records with different supplied values, suffices. If no site
matters we can keep none. The argument handles erasure and arbitrary
sharing because the sum concerns the **whole** score after all calls
of X. It does not pick one site separately for each row.

[Lean's one_site](Closed.lean#L247) proves the result by closure under
addition and multiplication without expanding the polynomial. The
chosen number may be unused. Costs zero and one already agree under
every choice. For a single record storing Church two, observed directly,
shortening gives one. So the one-site allowance in this lemma is sharp.

## 3. Compile once at the original binders

Keep the single chosen site intact. At all other marked sites of W
replace `λr:R. U` by a lambda that makes the finite choices of §1 on
r **at entry**. At each leaf use the compiled body with the selected
closed representative substituted for r. Use capture-avoiding
substitution. The compilation is recursive on the original syntax
and homomorphic at all remaining nodes.

Here is the typing detail. If U has type `B = B₁ → ... → Bₗ → o`,
bind fresh arguments `u₁ ... uₗ` under r. Build the decision tree at
ground type, with the body in each leaf applied to these u's. In an
internal test on r, an assigned input is a projection and an unassigned
input i is `λv₁ ... vₐᵢ. branchᵢ`, ignoring its fresh arguments.
Empty lists require no lambda. Only subtypes of existing types occur.
At a closed input c the compiled abstraction therefore gives the
compiled body at c° by βη. There are no added constants.

To justify moving each choice to its binder, replay the recorded
expansion. Compile residual marks by the same rule and fill each
placeholder already recorded with its chosen original or shortened
code. An unmarked β step remains a conversion because compilation
commutes with capture-avoiding substitution for an ordinary variable.
At a marked step c is closed, unmarked and independent of earlier
records. The computation just proved selects its required value.
Both arguments also hold under enclosing decisions, since each copy
uses only substitution of a closed representative for an enclosing
name. This is an induction on the expansion, with conversion closed
under contexts. The final term is K at the choices of §2. The initial
term is L with **one** compiled substitution for X. Hence that
substitution solves the equation.

### Count the free function names

At a compiled copy of an original body, its free function names
come from the original unmarked names and at most the one retained
site. Other old register references have been replaced by closed
terms. Many copies of the retained site may now exist in disjoint
branches. A single original site never lies strictly below itself
in W. Decisions on the path above a copy introduce no new free
references *inside* it. In particular the fresh u's are applied
outside the copied term.

For an explicit computable allowance c(F), form the finite templates
of this construction for each marked arrow type in F. Include all
projection and representative terms and the decision tree with
closed holes for the copied bodies. Take the maximum total number
of local binders in one such template, or zero if the list is empty.
A subterm in the template can see only its local binders and the
free names contributed by the holes. The union from those holes
is a subset of the free names of the same original body, with at
most the one exception above. In a hole the same argument starts
afresh. Thus `b + 1 + c(F)` bounds free function names at each
subterm. There is no normalization of the compiled witness in this
bound. For an original bound counting all names the same reasoning
already bounds all names, so §4's ground-name refinement can be skipped.

## 4. Decide a larger, bounded search

Interpret o by `{0,1,2,3}` and arrows by all functions of the finite
sets. Use `f(n) = min(3,n+1)` and `x = 0`. A closed pure term of type
C normalizes to a Church numeral. It gives 2 in this test exactly at
the target, by soundness and evaluation of the numeral. This test
would require further justification for syntax containing constants.
The search uses pure syntax only.

### Allowing arbitrarily many ground names

The following refinement needs no computable description of the
definable part of a finite model. Let w be the function-name bound
just obtained. Write M for the maximum cardinality of a type in F,
including o, and a for the maximum number of curried arguments of
a type in F. We can bound free ground names at every subterm by
`M^(w+a) + 1` without changing the answer.

Call a value definable if a term over just f and x denotes it in this
model. Every ground value is definable. Fix a subterm U. Assign
definable values to its at most w free function variables and to all
the arguments needed to take its result to ground. Choose terms for
these values. Keeping U's free ground names symbolic, normalize the
application. The result has head word `f^k` and ends at x or at **one**
of the ground names. So with these assignments the result depends on
at most one such name. The union over all assignments has size at
most `M^(w+a)`. This bounds the set without having to compute it.

For clarity, agreement on definable inputs suffices under binders.
On definable values relate ground elements by equality and functions
when they send related definable inputs to related outputs. All terms
preserve this relation by the variable, application and lambda rules.
In the lambda rule the result is definable by substituting terms for
the environment. In particular every definable value relates to
itself, including f and x. Induction on types gives symmetry and
transitivity on these values. It also shows that agreement at ground
after every **identical** list of definable arguments implies
relatedness. For the arrow step first compare the two applications
at the same input by induction, then change one input by reflexivity
of the function and transitivity. Thus local replacements valid for
identical definable environments also preserve related environments
and are valid in all surrounding terms over f and x.

At the current subterm identify all ground names outside the union
with a single one of them, if any. This preserves the result in all
definable environments by the preceding argument. Then recurse into
the children of the renamed term. Each change uses only names already
free there and leaves function names untouched. In particular it
cannot enlarge the free set of a parent. Use fresh bound names to
avoid capture. This top-down induction preserves the syntax tree
shape and types, and proves the stated bound.

### Finite saturation

Use a pool of one more name per type than the combined free-name
bound. A term within the bound can use this pool by α renaming with
shadowing. At a lambda avoid the names of variables free in that
abstraction. Names absent there need not be reserved for its body.

For each type in F store pairs consisting of the exact set of free
names and the term's full evaluation table on all valuations of the
pool. Start with projections for variables. Close under ordinary
typed application and lambda abstraction whenever the result type
is in F. Application takes the union of the free sets. Abstraction
removes the bound name and varies that coordinate of the valuation.
There are only finitely many pairs. Store a witness term when first
adding a pair. Induction on additions proves realizability and
induction on terms proves coverage, even for redexes and shadowing.

Check all closed entries at Y in L by the four-element test. This is
one finite computation. A success yields an actual substitution.
Sections 1-4 ensure success for every promised positive input. The
procedure can have very large finite tables. It uses no oracle for
expansions, definability, solution size or machine acceptance.

## 5. Consequence for queue compilers

Suppose an effective printer for finite binary queue controllers
provided L, Y, F and b. It may compute F and b separately from the
equation. Suppose acceptance gives a solution as in the statement,
and rejection excludes pure solutions. The search just proved
decides acceptance from the empty queue with an empty queue at stop.

Use the project's [controller code](../undecidability/AdvLoad.lean#L234)
and [Compiler.self](../undecidability/AdvTape.lean#L319) with the
identity build on controllers, the trivial promise and acceptance as
the yes predicate. The bit string is `frame (bits (controllerCode c))`.
Use [Builds.input](../undecidability/AdvCompute.lean#L42) followed by
[Builds.frame_bits](../undecidability/AdvCompute.lean#L734) for the
printer. The [escape and frame definitions](../undecidability/AdvRun.lean#L277)
are effective in reverse on valid inputs. Strip the outer frame.
An empty tree word means a leaf. Otherwise read its first frame as
the left subtree and unescape the remainder for the right one.
The self-application simulates the proposed decision procedure on
the controller's code. The preload step supplies that code.
The local simulation gives a controller that accepts exactly when the procedure says no on its code. The search is ordinary
finite syntax and table manipulation, so it implements a tape procedure
on this encoding. This contradicts the two possible verdicts on that
valid code. No undecidability theorem about another matching problem
is needed.

### Application and sharp boundary

In [program](../undecidability/AdvDirectWitness.lean#L275) mark only
the two new binders introduced recursively at each step. There are
at most six other free function names at any subterm. Choose F as the
subtypes of the unknown. Substitute the root operations, leaving
their answer results unevaluated. In
[actBody](../undecidability/AdvDirectOps.lean#L382) every child use
expands from `callTm` on a fixed pair of `tokenTm` terms. These are
[closed expressions](../undecidability/AdvCode.lean#L138) independent
of all registers. This includes the preliminary sample. Expand calls
inside the child before using its functional result. Each expansion
descends to a shorter plan. The finite [outer fold](../undecidability/AdvDirectWitness.lean#L34)
poses no extra requirement. This proves the expansion property
except for the order bound on the tokens.

Exactly the same argument applies to a finite family of typed moves
of any finite branching and any finite lists of closed pure supplies
of order at most three. It suffices that, after expanding templates,
each use of a recursive child has all its new register arguments
supplied in this way. Unbounded history is allowed in the original
plan. One may change the scoring expression, even pass callbacks'
answers into other computations. Any unbounded collection of
*other* live functional names still needs its own justification.

For direct parameters of a pure long normal witness at type of order
d, the head parameters have order at most d−1. Their arguments have
order at most d−2 and lambdas inside those arguments bind types of
order at most d−3. Further descent does not increase these bounds.
At six or five all such internal binders therefore fit the type
limit if independently supplied and inhabited. At seven the
[direct construction](../undecidability/AdvDirectWitness.lean#L371)
uses order four here. It gives both a pure positive family and
extraction from arbitrary solutions. Hence the threshold for this
independent-supply discipline is exact. For literal plans, [a separate argument](cuts.md)
also permits new registers computed from older ones. It needs a different use of the
counting lemma at each step.

### At five the projection case is simpler

When every marked argument type has order at most two, the
expansion condition can be weakened. Use ordinary β reduction also
at these marked redexes, recording no placeholders. Require only
that when each such redex is contracted its argument is closed, pure
and mark-free. It may have been computed using earlier actual values.
Require a finite such reduction removing every mark.

Every possible argument is then a projection, with T° equal to T.
Compile the finite choices at every marked binder with no exception.
Replaying the reduction works at each step by exact conversion,
independently of what earlier values helped to compute the argument.
The same bound and search apply. This includes closed results passed
from a previous call if the required reduction exists. Open unary
operations that still capture a surrounding answer need not be
projections.
