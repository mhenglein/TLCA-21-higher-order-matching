# One closed child

Let I be `λx. x` and J be `λh. h I`, with h of type `(o → o) → o`.
For example, `λh. h (λx. h I)` fails the test for J. Both terms start
with h. Only J returns x inside the first h.

Two transformations for J are proved in Lean. Both allow any types
and additional constants in solutions. Both preserve purity for
pure input terms and pure positive witnesses.

## Many tests, one equation

For two terms t and u of the type of J, use

```text
λh. t (λf. u (λg. h (λx. f (g x)))).
```

The [product](FixedWordChild.lean#L152) equals J exactly when both
factors equal J. The two factors use the same substitution.

Here is a small model that explains the converse. Give each rigid
head a failure value, ignoring its arguments. Choose two distinct
ground values, pin and green, both different from failure. Interpret
h as the observer that returns green if its argument sends pin to
pin, and failure otherwise.

A [closed term returns green](FixedWordChild.lean#L92) at this
observer exactly when it equals J. Its outer head can only be h.
Inside the argument to h, a rigid symbol fails and a further h cannot
return pin. The only remaining head is the ground variable itself.

More generally, this [argument](FixedWordChild.lean#L81) works in
the reverse direction whenever the observer cannot return pin and
a green response requires its argument to return pin on some input.
The observer given to t in the product meets those conditions. The
closed u either fails or calls its observer, and the latter can only
return green if f returns pin. Hence t must equal J. Substituting J
for t now reduces the test to u.

A row can have two temporary variables b of type o and h as above.
After substitution require the row body to equal `h I` in that open
context. Abstract both variables, then replace b by `h (λx. h I)`.
This term gives failure at the observer. The [row test](FixedWordChild.lean#L217)
proves that this transformation loses no information. Fold the
product over the rows, starting with J. The [list theorem](FixedWordChild.lean#L243)
includes the empty list.

## One occurrence

For an arbitrary expression p with one unknown of type T, use

```text
p[y] = J    becomes    λh. Z (λy. p[y] h) = J
```

The type of Z is `(T → o) → o`. Its order is two higher. The
[one-call theorem](FixedWordCall.lean#L181) preserves solvability
and the [occurrence count](FixedWordCall.lean#L195) is one both
before and after normalization. Given a solution t use `λk. k t`.

The converse must handle a proposed solution that invokes k again
inside its own argument. Call a value safe at ground type if it is
not green. At a function type, require it to send safe arguments to
safe results, restricting the arguments to values of terms in the
one-variable context h. All terms preserve safety in environments
of safe values denoted by such terms.

Suppose there is no solution. We show that the supplied callback
`λy. p[y] h` is safe when h is the observer. Take a safe argument
denoted by a term u in the context h. If `p[u] h` returns green,
[consider three evaluations](FixedWordCall.lean#L66). In the first
both copies of h are live. In the second disable the last h, and in
the third disable the h captured by u. Disabling means returning
failure on every input.

A green result in the first evaluation must stay green in at least
one of the other two. A pin result must stay pin in both. These
two conditions lift to functions by requiring preservation on
related triples of arguments. Each observer satisfies them, since
acceptance requires its argument to return pin. Induction on terms
therefore proves the two conditions, including under lambdas.

The second evaluation is safe by the hypothesis on u, so the third
must return green. Closing u with a rigid constant for h now gives
a closed solution, a contradiction. Thus the supplied callback is
safe. Any closed Z preserves that safety and cannot give green.

## From J to any target with closed arguments

Fix a pure closed target R over one atom. Suppose its long form
contains an application and every argument is closed. For example,
take [`λk. k J`](FixedWordTarget.lean#L426). The order of R is
unrestricted. Inspect the last application of the ground body,
written `F X`. Let X have type `A₁ → … → Aₖ → o`. To test an
expression t against J, replace this body by

```text
t (λf. F (λz₁ … zₖ. f (X z₁ … zₖ))).
```

When t equals J the expression reduces to the original body.
For the converse, give each z the constant value that returns
pin when fully applied. The result of X on these inputs
[must be pin](FixedWordTarget.lean#L92), since X is pure and closed.
Make the head of F ignore the earlier arguments and test the last
argument on these inputs. It returns green if the result is pin,
and a third color otherwise. Thus the function supplied to t
[recognizes exactly J](FixedWordTarget.lean#L150).

The [case split](FixedWordTarget.lean#L303) now covers all pure,
closed, one-atom targets. A variable body is decidable. An open
argument at any depth gives the [hardness result](functional.md#a-test-that-works-at-every-order).
For all remaining targets, matching J reduces to matching that
target. The [source proof for J](branch.md) therefore completes
the [classification](FixedAll.lean#L47).

[The transfer theorem](FixedWordTarget.lean#L401) takes an explicit
reduction from binary PCP to J, including the two printing programs,
solution equivalence and pure witnesses. It preserves the unknown
order n and gives a second version at n+2 with exactly one occurrence
[before and after normalization](FixedWordTarget.lean#L227). These
are bounds on the unknown. The fixed context is pure and does not
depend on the PCP input.

The [unary state reduction](branch.md) supplies the typed source
for J in a separate proof. It takes the state type from the
[closed-children draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/8d365e98958b74a19e72a31e0de7ae7885a2bed7)
and uses Tsukada's work. See
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
for its separate review.
