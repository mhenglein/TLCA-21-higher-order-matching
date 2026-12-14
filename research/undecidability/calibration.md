# Two tests can certify a whole chain of choices

Take a body D with two inputs. Feed the same number to both. Suppose
D(1,1) = 1 and D(2,2) = 2. On (3,7), D must give 3 or 7. If it gives 3,
it selects the first input for **every** pair of positive numbers.

Now put any finite number of such bodies in a chain. The number of
inputs can vary. At each step feed the previous result to all its inputs.
Test only the **end** of the chain, once starting at 1 and once at 2.
Getting 1 and 2 back certifies a fixed input position at **each** step.
The positions can differ between steps. They also work on unequal inputs
that the chain never tried.

All equalities here are βη conversion. Use one atom o and the type
C = (o → o) → o → o. The number n means the Church numeral λf x. fⁿ x.
A body can use auxiliary types, other atoms and arbitrary rigid constants.
Its only free variables are its inputs at C.

## Why this works

1. Interpret a ground value as a counter or failure. All constants
   return failure. Give a closed C term the successor function, which
   preserves failure, and the starting value 0. A result n is equivalent
   to the original term being exactly the numeral n.
   [AdvCounter.recognize](AdvCounter.lean) compares the count with
   evaluation in the repository's tree model.

2. On positive inputs either every test of a body fails to give a
   numeral, or the counts form a polynomial with nonnegative integer
   coefficients. To see this, carry a list of independent ground
   inputs, with room for one more at every function call. Any ground
   result is uniformly failure or one of those inputs plus a polynomial.
   Apply a unary function to a fresh coordinate. It must either ignore
   that coordinate or shift it by a polynomial. Repeating it a positive
   number of times keeps the constant case fixed and multiplies the
   shift in the other case. [AdvWorld](AdvWorld.lean) checks the
   argument for all types using an infinite supply of coordinates.

3. At all ones, the value of a polynomial is the sum of its
   coefficients. A value of 1 leaves just one product of variables.
   A value of 2 at all twos forces that product to have length one.
   [AdvPolynomial](AdvPolynomial.lean) and
   [AdvCalibration.calibrated](AdvCalibration.lean) prove this
   for every finite arity, including the impossible zero-input case.

4. Consider two consecutive functions S and E at C → C. Suppose
   E(S 1) = 1 and E(S 2) = 2. If S always gives non-numerals on
   positive inputs, both results would survive replacing S's output
   by the same numeral 1. That would give two answers to E 1.
   [AdvErasure.erase](AdvErasure.lean) proves the replacement fact.
   In the counter model, recovering a count from a failed subterm
   requires a function that ignores its argument in the tree model.

5. Thus S gives a polynomial. If it gives zero at 1, it gives zero at 2
   too, again impossible. Write a = S 1 and b = S 2, both positive.
   E's polynomial takes 1 at a and 2 at b. It must be a nonconstant
   monomial with coefficient one. Hence a = 1 and b = 2.
   [AdvFactor.factors_fix](AdvFactor.lean) proves the equivalence
   for any two closed functions. Induction and step 3 give
   [AdvChain.single_equation](AdvChain.lean) with a fixed packed target.

A separate way to combine demands is Church multiplication
M s t = λf. s (t f). For arbitrary closed s and t, M s t = 1 if and
only if s = 1 and t = 1. [AdvProduct.join_one](AdvProduct.lean) includes
the case where one term contains a constant that the other could erase.

The polynomial part is related to Schwichtenberg's characterization
of simply typed numerical functions by extended polynomials, as stated
by [Blum and Ong, Theorem 1](https://www.cs.ox.ac.uk/files/156/safelambda-tlca2007.pdf#page=9).
The proof here handles bodies that might return no numeral at all
and uses the repository's unrestricted constant signature.

## What an undecidability reduction still needs

The chain is a specified part of a candidate. The two tests do not
force a candidate to have that form, to use any slot, or to implement
a particular sequence of rewrite rules. Even a correctly calibrated
body can behave differently on other arguments. For example,
`λp q f. p (N q f)` from [the hidden bits](hidden.md) acts like the
first projection on positive pairs. At p = 1 and q = 0 it gives 0.
This distinction matters if a later test sends any nonpositive code.

The [replay command](README.md#reproduce-the-checks) checks all files here.
