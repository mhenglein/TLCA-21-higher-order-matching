# Matching a fixed pure target

**Through order three, look at the body after normalization.** A single variable gives a
[decision procedure](../../formal/CellDecision.lean#L58) at every
order. An application gives
[undecidability](FixedWordClass.lean#L115) with one order-five
unknown, or with one order-seven unknown occurring only once.
The occurrence count holds before and after normalization.

Fix a closed constant-free right side R over one ground atom o.
Assume its type has order at most three, counting o as one.
Vary the left side and the type of its unknown. Matching is modulo
βη. In the main statement, a witness may use additional atoms,
constants and arbitrary types. In the hard families, both sides are
pure and use only o. Every solvable generated instance also has a
pure solution. The order bounds are for the unknown.

## Examples

| Fixed target | Body in long normal form | Matching |
| --- | --- | --- |
| `λf x. x` | `x` | Decidable |
| `λf x. (λy. x) (f x)` | `x` | Decidable |
| `λf. f`, with f unary | `f x` | Undecidable |
| `λf g x. f (g x)` | `f (g x)` | Undecidable |
| `λf g x. f (f x)` | `f (f x)` | Undecidable |
| `λb x y. b x y`, with b binary | `b x y` | Undecidable |

The [Church family](FixedWordClass.lean#L128) splits at zero.
For [words in two bound letters](FixedWordClass.lean#L155), only
the empty word gives a decision procedure. The order and repetition
of the letters make no difference. The theorem concerns matching
one target. [Equivalence under observation](observation.md) is a
different question.

## How one application suffices

Consider `λf g x. f (g x)`. For a Church-typed test t use

```text
λf g x. t f (g x) = λf g x. f (g x).
```

If t is Church one, the equation holds. Conversely, interpret f and
g as successor and x as zero. The equation requires t to turn one
into two when given successor. Rigid heads return failure. The
[counter lemma](../undecidability/AdvProduct.lean#L376) says a closed
term of Church type either fails on successor at every starting value
or is convertible to a genuine numeral. Thus t must be one. Merely
checking its value at one point without this lemma would leave a gap.

More generally, remove the leading lambdas from the long normal form.
All bound parameters have order at most two. If the body contains an
application, its [last application](FixedWord.lean#L268) has the form
`F X` with X ground and F unary. The other inputs to F can form a
large tree. For `b x y`, take `F = b x` and `X = y`.

Give every bound ground variable zero. Give a bound function the
operation that ignores all arguments except the last and increments
that argument. Then [F is successor and X has a finite value](FixedWord.lean#L241),
say i. The variables in F and X may overlap. Replacing `F X` by
`t F X` asks for the move from i to i+1. The
[equivalence](FixedWord.lean#L84) again forces t to be Church one.
The proof also [checks purity after normalization](FixedWord.lean#L340)
and keeps the original right side, including any redexes, in the input.

## A test that works at every order

In the long normal form of a pure, closed, one-atom target, check
each application. **If even one argument uses a variable bound
outside that argument, matching is undecidable.** The
[Lean theorem](FixedWordEdge.lean#L235) gives the same two bounds
on the unknown. The target can have arbitrarily high order.

Consider the following two [order-four targets](FixedWordEdge.lean#L242).
Both bind h of type `(o → o) → o`.

| Target | First argument of h | Test |
| --- | --- | --- |
| `λh. h (λx. x)` | Closed | Inconclusive |
| `λh. h (λx. h (λy. y))` | Uses the outer h | Hard |

In the second row set `X = h (λy. y)` and `F = λv. h (λx. v)`.
In the interpretation `h g = successor (g 0)`, X denotes one and F
is successor. The replacement `t F X` therefore tests for Church
one, even though the same variable h occurs in both pieces.

Here is why this always works.

1. [Visit every argument](FixedWordScope.lean#L25), including those
   under lambdas. Choose a deepest occurrence of an argument that is
   open. Write its long form as `λa₁ … aₖ. X`, allowing k to be zero.
   All arguments supplied to the head of X are closed. Thus only
   that head can be free in the chosen argument. It must refer to an
   older binder. [Lift X out of all k lambdas](FixedWordScope.lean#L103).
2. In the immediately enclosing ground application, replace X by a
   fresh ground v and abstract v to form F. Then `F X` reduces to the
   original ground application. Interpret its head to
   [ignore all earlier inputs](FixedWordScope.lean#L190), apply the
   chosen argument to fixed finite values, increment, and
   [ignore all later inputs](FixedWordScope.lean#L245). All variables
   send finite inputs to finite outputs. Thus [X is finite and F is
   successor](FixedWordScope.lean#L219), including when they share a head.
3. Put `t F X` at that ground position. Surrounding heads are bound
   variables. They keep the changed subtree visible. The
   [proof](FixedWordEdge.lean#L158) rebuilds the whole term through
   each lambda and each side of an application. It checks equality
   of long forms and tracks exactly one occurrence in the order-seven
   version. [An example](FixedWordEdge.lean#L262) puts the test inside
   a closed argument with another argument to its right.

The remaining targets have only closed arguments at every depth.
The variable case is decidable. The example `λh. h (λx. x)` shows
why other cases remain. An observer that recognizes the identity
does not directly fit the [cellular proof](../../formal/Stretch.lean).
For instance let H return red on the identity and failure otherwise.
Then H applied to the identity is red. H applied to the constant
function returning red is failure. This violates the stretching
equation used there.

## Sources and restrictions

For order five, use the [product test](FixedIdentity.lean#L51)
obtained from Takeshi Tsukada's binary PCP reduction. For one occurrence
use the [order-seven test](FixedOnce.lean#L25) built with the
[one-call lemma](../undecidability/AdvAvoid.lean#L202). The fixed
context [keeps both occurrence counts](FixedWord.lean#L145). Its
[printer](FixedWordClass.lean#L71) puts a fixed context around
the original expression, so it needs no normalization oracle.

[Both hardness results](FixedWordClass.lean#L82) give effective
reductions on the actual printed bits. They rule out a tape decider
even with a promise of valid input, a tape decider for the full
encoded language, and a program recognizing just negative cases.
They also [rule out a decider restricted to pure solutions](FixedWordClass.lean#L40).
On the easy side, the existing solver allows any number of unknowns.

Run the [fixed-target checker](README.md#reproduction-and-scope).
The [independent queue proof](../undecidability/direct.md) is separate.
The hardness results on this page use Tsukada's reduction. The
order-five bound with a single occurrence remains open.
