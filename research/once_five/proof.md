# Deciding one call

**Ordinary proof.** Use the [project conventions](../problem.md).
[The Lean theorem](OnceFive.lean#L92) covers the pure-input case.
The extension to rigid input constants below is an ordinary argument.
A [different formal proof](rigid/README.md) now covers that case too.
Atoms have order 1 and an arrow has order the larger of its domain
order plus one and its codomain order.

**Theorem.** Matching modulo αβη with one unknown of order at most five
and exactly one occurrence in the β-normal η-long left side is decidable.
Allow arbitrary typed rigid constants in solutions, with a spare at
each atom. The input signature, number of atoms and closed target can
vary. There is no bound on the order of the other input subterms.
In particular this decides the promise in issue 6, also with the
additional literal occurrence check, a single atom, pure inputs and
one fixed closed target.

## 1. Reduce to a single experiment

Normalize both sides with the unknown free. Check counts on syntax
trees, unfolding any sharing. A let binding whose value contains the
unknown and whose body copies it can fail the second count. No bound
on use of variables *inside a solution* enters the test.

Compare the long trees under corresponding lambdas until reaching the
ground spine headed by the unknown. Every other head above it is rigid
or bound by the problem. Substitution cannot change these heads, their
types or their other branches. Check them and all branches off the
path for equality, rejecting on mismatch. Open the binders on the path
as fresh names, unavailable in solutions. What remains is

```text
X A₁ ... Aᵣ = B
```

at an atom. Every Aᵢ is fixed, of order at most four. It can use the
fresh names, even at high types. B is the corresponding long ground
subtree with the same names. The number H of variable and constant heads
in B is finite. The count includes heads inside arguments under lambdas.
We could use the head count of the entire target instead.

A witness can be taken long, λy₁ ... yᵣ. M. Its body M has ground type.
No assumption is made about which parameters it uses or how it nests
them. We use names throughout with capture-free operations. Treat
additional free parameters of a proposed witness as constants, or close
them by spares using [open_iff](../../formal/Search.lean). They cannot
name any of the fresh variables on the path.

## 2. At most H sites have to remain external

Use a different tag for **each syntactic occurrence** of each yᵢ in M,
even two occurrences of the same parameter at different sites. At this site
insert a copy of Aᵢ with that tag on every external name. These names
include all free variables of Aᵢ and all its constants. Do not tag
variables bound inside the copy. Use fresh symbols of the same types
for the tagged names. Also tag each constant occurrence in M separately.

Normalize this closed ground experiment with the fresh symbols rigid.
Forgetting tags and restoring the fresh path names gives exactly B
up to α. Indeed a type-preserving change of rigid names to rigid names
or fresh free variables commutes with β reduction and long expansion
and leaves a long tree long. In particular, no test of whether two
names coincide is possible.

Keep the tags occurring in this normal form. There are at most H.
For each parameter site without a kept tag replace yᵢ in M by
Aᵢ⁰, the closed term obtained from Aᵢ by replacing **all** external
names by functions ignoring their inputs and returning a ground spare
of the appropriate result sort. This is generally very different from
replacing the whole argument by a spare. The internal callback structure
of Aᵢ can still be needed. A kept site stays yᵢ. At unkept witness
constant sites use the same constant-function replacement.

The result still solves the equation. To see this, make a single
simultaneous substitution of the tagged symbols in the conversion
from the coloured experiment to its normal form. Restore the original
names at kept tags and substitute the spare functions elsewhere.
Constant substitution respects conversion, as is also seen by treating
the tags as distinct free variables. The right side becomes B because
no discarded tag occurs there. The left side is exactly the modified
witness applied to the original arguments, after its initial β steps.
The argument includes erased calls, captured outer answers, repeated
uses of bound variables and arbitrary re-entry. A single site may have
many descendants after substitution. We keep it if *any* descendant
survives.

For clarity when the target has rigid symbols, also label certain
bound variable occurrences in M. A witness constant is rigid. In an
argument of a rigid head, mark the binders of its leading lambdas as
rigid too, recursively treating uses of such binders as rigid heads.
This classification is lexical. These binders are never instantiated
by a β step of the experiment while their enclosing rigid spine
survives. The next paragraph justifies erasing unused rigid
heads without substituting for a bound variable.

Replace every unkept witness constant spine by a ground spare,
β-equivalently to the replacement above. For each rigid bound head
site, wrap the whole ground spine in a distinct auxiliary unary
marker before normalizing. Use **rigid unary symbols** of type o → o
at the result atom o of the spine. Mark only original witness sites,
never the inserted arguments. After normalization these markers can be stripped by
substituting identities. Since each marker sits immediately over its
rigid head, every surviving marker pays for a distinct head occurrence
in B. More explicitly, an argument of a constant head is normalized
under its leading lambdas, with their binders neutral. The same holds
recursively for a head bound by one of these lambdas. If a surrounding
computation duplicates or erases that argument, it does so with the
enclosing rigid head. No β step can supply an argument for such a
binder. Thus stripping these unary wrappers in the long result removes
only marker nodes and exposes the corresponding neutral heads. Use
this marked experiment from the start when rigid symbols are present.
Restore identities for surviving markers and constant spare functions
for absent markers in the simultaneous substitution. Drop the latter
spines in M. Kept parameter tags, kept witness constants and kept rigid
bound sites together number at most H, since they pay for disjoint
heads. Every kept constant has a type and name in the target. In the
pure case no witness constant survives, so no bound-site markers are
needed.

For the pure-input proof in Lean, first close extra witness constants
by constant functions returning ground spares, then take long form.
This is safe by simultaneous substitution since neither side mentions
a constant. Group parameter sites by the number of argument edges
above them. Retain a depth whenever some tag at that depth survives.
At most H depths are retained. This may keep many sites at one depth,
but a path into successive arguments meets each depth at most once.
[The formal support proof](OnceSupport.lean#L161) tracks the same
information by evaluation on a family of simultaneous replacements.

## 3. What the finite search must cover

Let P be the subtypes of the unknown type and of all constant types
in the target. Let L be the largest arity of any type in P, meaning
the number of its leading arguments down to the result atom. Use
N = (H + 1)L. Search over the target constants and serial-zero spares
at atoms in P. These are *witness* symbols. The equation itself is
unchanged.

Call a term representable at Γ if it is convertible to a term built
using the following rules. All judgement types and context entries are
in P. Every judgement has at most N arrow entries in its context.

* Use a variable or an allowed constant.
* Apply two terms built at the same context, or abstract a term built
  in the context extended by the domain.
* Rename a built term into another allowed context, including by
  weakening. Its old derivation stays in its old context.
* Use conversion. Equivalently carry a concrete representative along
  the derivation, applying the first three rules to representatives.

There is no normal form condition on these representatives. The
renaming rule is important. Taking an already built term into a bigger
context need not add variables to the contexts of its internal proof.
It is enough to find one representable solution. Section 5 supplies a
finite search which contains a solution whenever there is such a proof.

## 4. Compile the specialized sites

Distinguish the original long syntax from the closed replacements Aᵢ⁰
at the unkept sites. Do not first normalize the entire modified
witness. A surviving parameter or rigid head costs one site on its
path. At such a head build the head itself, then each argument by
opening its leading lambdas and building its body. This uses at most
L more arrow variables along any branch. The initial abstraction over
the yᵢ also uses at most L. Variables introduced at rigid sites are
treated as in section 2. All other local variables introduced at a
parameter head have order at most two, since the head has order at
most four. A local head of order at most two takes only ground
arguments and introduces no further binders.

Here is the missing case, an unkept parameter site. Its expansion is
free of external symbols apart from ground spares. Normalize **only**
Aᵢ⁰. By the subformula property it uses types from P. Its long form
has the shape

```text
λc₁ ... cₛ. D
```

where each cⱼ has order at most three. Inside D a head cⱼ takes
arguments of order at most two. Their leading lambdas bind only
ground variables. Thus D contains only spares, ground locals, calls
to cⱼ and ground binders. This remains true if D has many nested
calls of the same cⱼ. The assertion follows by structural induction,
since no other function variable can be introduced in D.

Compile D with cⱼ standing for the j-th original argument
λb₁ ... bₖ. Mⱼ of this site. At a call cⱼ V₁ ... Vₖ, first compile the
V's by structural recursion in D, abstracting their ground binders
by the ordinary rule. The V's are now represented at the current
context and have order at most two. Build Mⱼ by the original witness
induction with these representatives substituted for its b's. There
is **no new arrow binder** for them. The result represents the call
by β conversion. No limit is imposed on how many times Mⱼ uses a b.

More formally the outer induction on an original ground subtree allows
a substitution for its ordinary local variables of order at most two
by arbitrary represented terms of the same types. Keep the original
yᵢ and the live rigid binders as variables. The context has at most
(1+d)L arrow entries, where d is the number of enclosing kept heads.
When entering a kept argument, weaken existing terms and add its
leading variables, increasing d by one. At an ordinary substituted
head use its representative and apply it to the built ground children.
At an unkept parameter use the inner induction on D just given with
this same d, also allowing any extra ground binders and weakening.
Each appeal to Mⱼ is to a proper original subtree. Dropped rigid
spines are just ground spares. These cases exhaust the long syntax.
All types needed at surviving rigid heads come from target constants
by taking subtypes, and those at parameter sites come from the type of
X. At the root abstract the yᵢ. This proves representability within N.

Do **not** contract applications of the constructed first-order terms
to ground arguments. Ground substitution could carry earlier free
functions beneath later binders. The bound is on derivations with
weakening and redexes. It does not assert the same width for long
normal witnesses.

## 5. The stopping argument for raw terms

Use the finite model F = frame(target) of the whole equation and the
subtype palette of the problem (which can enlarge P). We use these
existing results from the [fourth-order proof](../fourth.md).

* [Ground.fit](../../formal/Width.lean) applies to **any typed term** t
  at a palette type in a palette context Γ with at most N functions.
  It gives a context Δ of length at most W = widthCap(problem,N), a
  substitution σ sending variables to variables or ground spares and
  a renaming ρ back such that t agrees with (tσ)ρ.
* [Ground.Agree](../../formal/Observe.lean) compares evaluations on
  related environments. Terms agree with themselves. Agreement is
  transitive and preserved by renaming, abstraction and application.
  Equal full tables imply agreement. Conversion implies agreement by
  soundness of evaluation and self-agreement. Replacing a successful
  witness by an agreeing closed term preserves success.
* [Finite tables](../../formal/Tables.lean) effectively enumerate
  all functions from assignments in any fixed context to values at
  any fixed type. This does not treat arbitrary tables as terms.

Use ordinary syntax tree height, with leaves of height one and each
constructor adding one above the maximum child height. Let D be the
number of entries in the following finite list. For every palette
context of length at most W and every palette result type list every
full semantic table at that judgement. Repeated entries are harmless.

A row is seen by j if realized by a raw term of height at most j,
using palette types throughout and only the allowed symbols. Restrict
only the **root** judgement by W. The sets grow, so for some j ≤ D
the sets at j and j+1 coincide. No test for representability, or
for the logical relation, is needed to find this j.

Suppose a raw term of height at most j+1 has at most N functions in
its root context. Apply fit. The simple substitution preserves height,
types and the alphabet. The resulting row in Δ therefore has a
realizer of height at most j with the very same full table. Rename this
term back. This preserves height and yields agreement with the original
term by the properties just listed.

Induct on a representability derivation. At leaves, applications and
lambdas the representatives obtained from the children give height at
most j+1. Use the preceding paragraph to recover height at most j.
Renaming preserves height and agreement, and conversion needs only
transitivity. Thus some closed solution has raw height at most D.
Its normal form need not have this height or context bound.

The Lean generator allows a harmless enlargement. It offers serial
zero at the requested type, even at arrows, and restricts application
domains to the palette. Some function prefixes can then have types
outside that palette. This does not affect finiteness. At fixed height
and result type only finitely many domains are tried at each step.
Every hit is still checked against the literal equation. The abstract
saturation argument only needs the palette types at its root rows.

The algorithm enumerates **all** raw terms at the unknown type through
height D, using only palette types, the allowed constants and variables
in scope. Application tries every palette domain, and abstraction
extends the context. Check each candidate by βη normalization of the
actual equation. Accept a hit and reject on exhaustion. The list is
finite by recursion on height. Each hit is a legal witness and the
proof above gives coverage. The bound is intended for decidability,
not practical enumeration.

## 6. Boundaries

* One occurrence in the long left side supplies one actual tuple of
  arguments. With two calls the same syntactic y site could need two
  different closed A⁰ terms. Choosing either one no longer proves
  preservation. In particular this proof does not decide Tsukada's
  simultaneous rows.
* At order six a supplied fourth-order callback can receive an
  argument with a function binder. Section 4 then has no uniform
  budget for local variables. For example, with U = o → o, a
  fourth-order callback can take a term of type U → o.
  Its leading binder has type U. The [minimum argument](six/argument.md)
  resolves this case without relying on the compilation in section 4.
* Even for pure inputs the search can use ground spares in solutions.
  The theorem addresses unrestricted substitutions. It makes no
  assertion that all positive instances have pure witnesses.
* In [C208](../fixed_target/FixedOnce.lean) a parameter y of order five
  is bound in the argument λy. Q[y] I (Q[y] f x). Its type has order
  six. Receiving this function raises Z to seven. The β-redex which
  shares Q does not bind Z. [FixedAll](../fixed_target/FixedAll.lean)
  likewise gives sufficient orders for the unknown. The result here
  changes neither construction. It is a decision argument and uses
  no PCP theorem.
