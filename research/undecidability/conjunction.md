# The exact Boolean fragment of one bank of switches

Let C = (o → o) → o → o and A = C → C. Encode off by N and on by E.

```text
N p f x = p (λ_. f (p id x)) x
E p f x = p (λy. f (p id y)) x
```

Give any term v at C a list of variables at A. Other than these
variables v is closed. Rigid constants are allowed. Suppose v gives
Church 1 with all the switches off and Church 2 with all of them on.

**There is a nonempty list of positions such that v gives 2 exactly
when all those switches are on. It gives 1 everywhere else.**
Every such list works by applying the listed variables successively
to Church 2. [Trace.single_bank](AdvTraceExact.lean#L221) and
[Trace.classification](AdvTraceExact.lean#L267) check both directions.
In particular even binary OR is impossible.

This is a single bank of switches. The [two-bank encoding](switches.md)
uses one switch and its complement per position. Its switches therefore
do not vary independently. It can still implement arbitrary Boolean
tables. There is no contradiction.

## The stronger count theorem

On *every* setting v fails to be a Church numeral, or on *every*
setting v gives a numeral. In the latter case the number of iterations
is a sum of products of the input bits, with nonnegative integer
coefficients. This holds without either endpoint assumption.
[Trace.polynomial](AdvTraceExact.lean#L135) represents the sum by a list
of lists. A sublist contributes one when all its bits are set, so the
empty sublist always contributes one.

At all on, every sublist contributes. At all off only empty ones do.
The two observations therefore force exactly two sublists, one empty
and one nonempty. This gives the conjunction.

## Why there are no negative coefficients

Counting only total lengths would lose information. Open a unary
expression on a fresh argument and record a word of unary letters and
an endpoint. Each letter is a function applied to the rest of the word.
For example, ab with endpoint x means a(b(x)). The letters may be
instantiated by arbitrary functions, including constant functions.

[Admissible words](AdvTraceWord.lean#L5) include fixed letters and
concatenations. A switch can add a suffix, provided that every letter
it adds was already in the preceding word. The suffix may itself
contain any arrangement of switched subwords. Turning switches off
cannot remove the first occurrence of a letter. It follows that we can
[split the word](AdvTraceWord.lean#L98) just before the first occurrence
of any given letter, independently of the setting. The prefix remains
admissible.

Here is the important step. In p applied to a fresh letter g and
endpoint x, suppose the word is L g R, with no g in L. Let V be that
word with every g deleted. Write F for the word of f. First suppose
both p id and f pass their endpoints through. Then N and E have words

```text
N    L F V
E    L F V R[g := F V]
```

N replaces g by a constant function returning F V at the original x.
E continues at the current endpoint. Every letter in the extra suffix
already occurs in F V. If g never occurs, or either function discards
its endpoint, the two switches agree. [Trace.splice](AdvTraceWord.lean#L191)
and [Trace.switched](AdvTraceExact.lean#L47) make this step precise.

The [semantics](AdvTraceWord.lean#L239) retains independent tapes of
letters and endpoints. This lets us [open both arguments](AdvTraceWord.lean#L324)
even inside a larger term. An arbitrary typed term preserves the word
property. Finally set every letter to the successor function and use
the [exact numeral counter](AdvCounter.lean#L41). A gated suffix adds the
product of its bit and its length. Concatenation adds lengths.

[Reproduce the checks](README.md#reproduce-the-checks).
