# Three ordered requests with a growing number of binary slots

22 December 2026 · [Question and evidence](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · [Proof](ordered.md) · [Definitions of the profiles](../profiles/README.md)

A list of three requests can require arbitrarily many written calls.
At five binary slots the example already needs four calls on one branch.
Each row supplies the same single global name, using different values.
Its type varies with the number of slots. The target stays
$J=\lambda g.g(\lambda v.v)$.

## Result and assumptions

Take $m\ge4$ and a single productive global of type
$((o\to o\to o)^m\to o)\to o$, with the power denoting
$m$ curried arguments. Use the spare ground variable.
All three requests are before requests. The shifts are jointly ordered
inside. One version has strictly increasing shifts, another has just two
distinct shifts. The erasures fail the stronger before-order test.
Use the observations, types and long solutions of the
[draft](../order-five-j.tex).

For the family in §10 the exact minima are as follows.

| Problem | Branch height | Total written calls |
| --- | ---: | ---: |
| Realize the three least callbacks with the two specified before selections | $m-2$ | $m-2$ |
| Solve the whole list, allowing arbitrary profiles and interleaving | $m-1$ | $m-1$ |

The first row excludes the outer call. The second includes it. Each
column minimizes its own measure. The branch minimum also holds in the
corresponding pure three-factor matching equation with one declared
order-five unknown. These are minima for the constructed lists.
The maximum at a given width remains a separate question.

## Why changing the answer cannot save a call

The first two trials force the successful part of a proposed expression
to have a common written source. The third trial reads a word. Colour
the letters according to which earlier trial can transmit them. After
omitting neutral letters, cover the word by alternating blocks starting
with an X block, which may be empty. A term of height $h$ can supply
at most $h+2$ such blocks. The required word in the sharper family
starts with Y. Its first empty block matters.

The simultaneous induction in [§6](ordered.md#6-the-lower-bound-for-arbitrary-long-bodies)
also bounds the before value on the last row. Applying it with no old
letters forces a miss at every smaller height, even for an answer
choosing different profiles. Replacing the order test by an unconditional
hit would lose this argument. Sections 7 and 9 give the control and the
stronger counting invariant. Section 10 changes the parity assignments.
This explains why the whole-list lower bound requires a separate proof.

## Review and verification

An independent reviewer checked the lower-bound induction for arbitrary
long bodies, both parity assignments, both ordered versions and the
upper witnesses. The proof records the orders of the abstracted variables,
the use of erasure at the marked source, the induction on arguments of
one field, and the substitution of the two consecutive side words in
the fourth case of the replay table. The first step obstruction in §4
also follows directly by inspecting the constant fields of a probe.
The proof is ordinary mathematics. No inference depends on the finite
upper-bound tables at two binary slots.

The following runs used Python 3.12.5 without third-party packages.
Run them here. The last two commands increase the independent checks.

```sh
python3.12 -I -B typed_check.py
python3.12 -I -B word_check.py
python3.12 -I -B independent.py
python3.12 -I -B independent.py T5 big
python3.12 -I -B independent.py T6 2
```

- [Typed normalization](typed_check.py) passed 24 cases at widths four
  through nine, with 144 open comparisons, 72 root tests and 204
  quiet or stopping tests. The first version reached a recursion limit.
  The final evaluator uses an iterative application stack.
- [Local word tests](word_check.py) included 193,904 substitutions.
- [Independent tests](independent.py) used a separate implementation.
  They checked 814 order words, 4,220 inside comparisons, 4,566
  substitutions at A, 1,071,338 substitutions at V across two runs,
  and 12,384 excluded crossed pairs in the larger test. They found
  no counterexample. These are bounded checks.
- [The local Lean test](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7938282484)
  verifies eleven results about unary actions without axioms.
  It does not formalize the induction over arbitrary solutions.

The next decision question concerns how many earlier choices an
answer needs to keep available when more than three rows share
a shifted subtree. This result concerns a restricted fixed target.
Takeshi Tsukada has priority for general order-five undecidability.
